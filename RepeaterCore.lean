/- What pairwise link tests certify in quantum repeater chains
   Sathvik Gajula. Finite counting arguments, using the default Lean imports.
   Compile this file separately from the author's archived input. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace RepeaterChain

/-! ### 1. Bell-label group F_2^2 and Lemma 1 parity characterization -/

inductive BellLabel where
  | I | X | Y | Z
  deriving DecidableEq, Repr

def BellLabel.xor : BellLabel → BellLabel → BellLabel
  | .I, b  => b
  | a,  .I => a
  | .X, .X => .I
  | .Y, .Y => .I
  | .Z, .Z => .I
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .X, .Z => .Y
  | .Z, .X => .Y
  | .Y, .Z => .X
  | .Z, .Y => .X

theorem xor_comm (a b : BellLabel) : a.xor b = b.xor a := by cases a <;> cases b <;> rfl
theorem xor_assoc (a b c : BellLabel) : (a.xor b).xor c = a.xor (b.xor c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem xor_I_left (a : BellLabel) : BellLabel.I.xor a = a := by cases a <;> rfl
theorem xor_self (a : BellLabel) : a.xor a = BellLabel.I := by cases a <;> rfl

def wordSum : List BellLabel → BellLabel
  | [] => .I
  | a :: xs => a.xor (wordSum xs)

structure ErrorProfile where
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving DecidableEq, Repr

def choose2 : Nat → Nat
  | 0 => 0
  | n + 1 => choose2 n + n
def ErrorProfile.K (p : ErrorProfile) : Nat := p.c1 + p.c2 + p.c3
def ErrorProfile.T (p : ErrorProfile) : Nat := choose2 p.c1 + choose2 p.c2 + choose2 p.c3
def ErrorProfile.succeeds (p : ErrorProfile) : Bool :=
  (p.c1 % 2 == p.c2 % 2) && (p.c2 % 2 == p.c3 % 2)
def ErrorProfile.S (p : ErrorProfile) : Nat := if p.succeeds then 1 else 0

def countProfile : List BellLabel → ErrorProfile
  | [] => ⟨0, 0, 0⟩
  | .I :: xs => countProfile xs
  | .X :: xs => let p := countProfile xs; ⟨p.c1 + 1, p.c2, p.c3⟩
  | .Y :: xs => let p := countProfile xs; ⟨p.c1, p.c2 + 1, p.c3⟩
  | .Z :: xs => let p := countProfile xs; ⟨p.c1, p.c2, p.c3 + 1⟩

def parityToLabel (b1 b2 b3 : Nat) : BellLabel :=
  match b1 % 2, b2 % 2, b3 % 2 with
  | 0, 0, 0 => .I | 1, 1, 1 => .I
  | 1, 0, 0 => .X | 0, 1, 1 => .X
  | 0, 1, 0 => .Y | 1, 0, 1 => .Y
  | 0, 0, 1 => .Z | 1, 1, 0 => .Z
  | _, _, _ => .I

private theorem mod2_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega

private theorem parityToLabel_X (a b c : Nat) :
    BellLabel.X.xor (parityToLabel a b c) = parityToLabel (a + 1) b c := by
  have h : (a + 1) % 2 = 1 - a % 2 := by omega
  cases mod2_cases a <;> cases mod2_cases b <;> cases mod2_cases c <;>
    simp only [parityToLabel, *] <;> rfl

private theorem parityToLabel_Y (a b c : Nat) :
    BellLabel.Y.xor (parityToLabel a b c) = parityToLabel a (b + 1) c := by
  have h : (b + 1) % 2 = 1 - b % 2 := by omega
  cases mod2_cases a <;> cases mod2_cases b <;> cases mod2_cases c <;>
    simp only [parityToLabel, *] <;> rfl

private theorem parityToLabel_Z (a b c : Nat) :
    BellLabel.Z.xor (parityToLabel a b c) = parityToLabel a b (c + 1) := by
  have h : (c + 1) % 2 = 1 - c % 2 := by omega
  cases mod2_cases a <;> cases mod2_cases b <;> cases mod2_cases c <;>
    simp only [parityToLabel, *] <;> rfl

private theorem wordSum_eq_parityToLabel (w : List BellLabel) :
    wordSum w = parityToLabel (countProfile w).c1 (countProfile w).c2 (countProfile w).c3 := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | I => simp only [wordSum, countProfile, xor_I_left, ih]
    | X => simp only [wordSum, countProfile, ih]; exact parityToLabel_X _ _ _
    | Y => simp only [wordSum, countProfile, ih]; exact parityToLabel_Y _ _ _
    | Z => simp only [wordSum, countProfile, ih]; exact parityToLabel_Z _ _ _

/-- Lemma 1 core equivalence: a Bell-label word sums to I in F_2^2 iff its error profile succeeds. -/
theorem wordSum_eq_I_iff_succeeds (w : List BellLabel) :
    wordSum w = BellLabel.I ↔ (countProfile w).succeeds = true := by
  rw [wordSum_eq_parityToLabel]
  unfold ErrorProfile.succeeds
  cases mod2_cases (countProfile w).c1 <;>
  cases mod2_cases (countProfile w).c2 <;>
  cases mod2_cases (countProfile w).c3 <;>
  simp only [parityToLabel, *] <;> decide


theorem errors_le_length (w : List BellLabel) : (countProfile w).K ≤ w.length := by
  induction w with
  | nil => decide
  | cons a xs ih =>
    unfold ErrorProfile.K at ih
    cases a <;> simp only [countProfile, ErrorProfile.K, List.length_cons] <;> omega

/- The recursion avoids a separate divisibility proof. -/
theorem choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := rfl

theorem two_mul_choose2 (m : Nat) : 2 * choose2 m = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have step : m * (m - 1) + m = m * m := by
      cases m with
      | zero => rfl
      | succ k => exact (Nat.mul_succ (k+1) k).symm
    change 2 * (choose2 m + m) = (m + 1) * m
    rw [Nat.mul_add, ih, Nat.succ_mul m m]
    omega

theorem choose2_formula (m : Nat) : choose2 m = m * (m - 1) / 2 := by
  have := two_mul_choose2 m
  omega

private theorem choose2_add2 (m : Nat) : choose2 (m + 2) = choose2 m + 2 * m + 1 := by
  rw [show m + 2 = (m + 1) + 1 by omega, choose2_succ, choose2_succ]; omega

private theorem choose2_add3 (m : Nat) : choose2 (m + 3) = choose2 m + 3 * m + 3 := by
  rw [show m + 3 = (m + 2) + 1 by omega, choose2_succ, choose2_add2]; omega

/-! ### 3. Theorem 2: Pointwise, mixture, and arbitrary-(n, e) pairwise bounds -/

theorem lower_pointwise (n : Nat) (p : ErrorProfile) (hK : p.K ≤ n) :
    n + 2 * choose2 p.K ≤ n * p.K + n * p.S := by
  rw [two_mul_choose2]
  cases hk0 : p.K with
  | zero =>
    have hc : p.c1 = 0 ∧ p.c2 = 0 ∧ p.c3 = 0 := by unfold ErrorProfile.K at hk0; omega
    have hS : p.S = 1 := by
      unfold ErrorProfile.S ErrorProfile.succeeds; rw [hc.1, hc.2.1, hc.2.2]; rfl
    rw [hS]; omega
  | succ k =>
    have hmul : (k + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    have hstep : n * (k + 1) = n * k + n := Nat.mul_succ n k
    simp only [Nat.add_sub_cancel]; omega


theorem upper_pointwise (p : ErrorProfile) :
    p.S + p.K ≤ 1 + choose2 p.K + p.T := by
  by_cases h3 : 3 ≤ p.K
  · have hs : p.S ≤ 1 := by unfold ErrorProfile.S; split <;> omega
    have hc := two_mul_choose2 p.K
    have hm : 2 * p.K ≤ p.K * (p.K - 1) := by
      rw [Nat.mul_comm 2 p.K]
      exact Nat.mul_le_mul_left p.K (by omega)
    omega
  by_cases hs : p.succeeds = true
  · have he : p.c1 % 2 = p.c2 % 2 ∧ p.c2 % 2 = p.c3 % 2 := by
      simpa [ErrorProfile.succeeds] using hs
    have hk : p.K = p.c1 + p.c2 + p.c3 := rfl
    have hev : p.c1 % 2 = 0 ∧ p.c2 % 2 = 0 ∧ p.c3 % 2 = 0 := by
      rcases mod2_cases p.c1 with h | h <;> omega
    have hsmall : p.K = 0 ∨
        (p.K = 2 ∧ (p.c1 = 2 ∨ p.c2 = 2 ∨ p.c3 = 2)) := by omega
    rw [ErrorProfile.S, ite_eq_left hs]
    rcases hsmall with hz | ⟨h2,hc⟩
    · rw [hz]
      omega
    · rw [h2, show choose2 2 = 1 by rfl]
      unfold ErrorProfile.T
      rcases hc with hx | hy | hz
      · rw [hx, show choose2 2 = 1 by rfl]
        omega
      · rw [hy, show choose2 2 = 1 by rfl]
        omega
      · rw [hz, show choose2 2 = 1 by rfl]
        omega
  · rw [ErrorProfile.S, ite_eq_right hs]
    by_cases h : p.K = 2
    · rw [h, show choose2 2 = 1 by rfl]
      omega
    · omega

theorem word_bounds (w : List BellLabel) :
    let p := countProfile w
    w.length + 2 * choose2 p.K ≤ w.length * p.K + w.length * p.S ∧
    p.S + p.K ≤ 1 + choose2 p.K + p.T :=
  ⟨lower_pointwise _ _ (errors_le_length w), upper_pointwise _⟩

abbrev Mixture := List (Nat × ErrorProfile)

def totalWeight : Mixture → Nat | [] => 0 | (w, _) :: tl => w + totalWeight tl
def sumK  : Mixture → Nat | [] => 0 | (w, p) :: tl => w * p.K + sumK tl
def sumK2 : Mixture → Nat | [] => 0 | (w, p) :: tl => w * choose2 p.K + sumK2 tl
def sumT  : Mixture → Nat | [] => 0 | (w, p) :: tl => w * p.T + sumT tl
def sumS  : Mixture → Nat | [] => 0 | (w, p) :: tl => w * p.S + sumS tl
def allBounded (n : Nat) : Mixture → Prop | [] => True | (_, p) :: tl => p.K ≤ n ∧ allBounded n tl
def allSameK   (k : Nat) : Mixture → Prop | [] => True | (_, p) :: tl => p.K = k ∧ allSameK k tl

theorem lower_mixture (n : Nat) (m : Mixture) (hb : allBounded n m) :
    n * totalWeight m + 2 * sumK2 m ≤ n * sumK m + n * sumS m := by
  induction m with
  | nil => simp [totalWeight, sumK, sumK2, sumS]
  | cons hd tl ih =>
    cases hd with | mk w p =>
    cases hb with | intro hKn htl =>
    have hw := Nat.mul_le_mul_left w (lower_pointwise n p hKn)
    have hrec := ih htl
    simp only [totalWeight, sumK, sumK2, sumS]
    have hL : w * (n + 2 * choose2 p.K) = n * w + 2 * (w * choose2 p.K) := by
      rw [Nat.mul_add, Nat.mul_comm w n, Nat.mul_left_comm w 2 (choose2 p.K)]
    have hR : w * (n * p.K + n * p.S) = n * (w * p.K) + n * (w * p.S) := by
      rw [Nat.mul_add, Nat.mul_left_comm w n p.K, Nat.mul_left_comm w n p.S]
    rw [hL, hR] at hw
    rw [Nat.mul_add n w (totalWeight tl), Nat.mul_add 2 (w * choose2 p.K) (sumK2 tl),
        Nat.mul_add n (w * p.K) (sumK tl), Nat.mul_add n (w * p.S) (sumS tl)]
    omega

theorem upper_mixture (m : Mixture) :
    sumS m + sumK m ≤ totalWeight m + sumK2 m + sumT m := by
  induction m with
  | nil => simp [totalWeight, sumK, sumK2, sumT, sumS]
  | cons hd tl ih =>
    cases hd with | mk w p =>
    have hw := Nat.mul_le_mul_left w (upper_pointwise p)
    simp only [totalWeight, sumK, sumK2, sumT, sumS]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hw
    omega


theorem success_le_mass (m : Mixture) : sumS m ≤ totalWeight m := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons a tail ih =>
    rcases a with ⟨w,p⟩
    have h : w * p.S ≤ w := by
      unfold ErrorProfile.S
      split <;> simp
    exact Nat.add_le_add h ih

/- These are cleared polynomial inequalities. To interpret them as
   probabilities one additionally needs positive denominators and mass. -/
theorem pair_lower_general (n eNum eDen : Nat) (m : Mixture)
    (hn : 0 < n) (hb : allBounded n m)
    (hK : eDen * sumK m = n * eNum * totalWeight m)
    (hK2 : eDen * eDen * sumK2 m = choose2 n * eNum * eNum * totalWeight m) :
    (eDen * eDen + (n - 1) * eNum * eNum) * totalWeight m ≤
      eDen * eDen * sumS m + n * eNum * eDen * totalWeight m := by
  have h1 := Nat.mul_le_mul_left (eDen * eDen) (lower_mixture n m hb)
  have hL : eDen * eDen * (n * totalWeight m + 2 * sumK2 m) =
      n * (eDen * eDen * totalWeight m) + 2 * (eDen * eDen * sumK2 m) := by
    rw [Nat.mul_add, Nat.mul_left_comm (eDen * eDen) n, Nat.mul_left_comm (eDen * eDen) 2]
  have hR : eDen * eDen * (n * sumK m + n * sumS m) =
      n * (eDen * (eDen * sumK m)) + n * (eDen * eDen * sumS m) := by
    rw [Nat.mul_add, Nat.mul_left_comm (eDen * eDen) n (sumK m),
        Nat.mul_assoc eDen eDen (sumK m), Nat.mul_left_comm (eDen * eDen) n (sumS m)]
  rw [hL, hR, hK, hK2] at h1
  have h2C : 2 * (choose2 n * eNum * eNum * totalWeight m) =
      n * ((n - 1) * eNum * eNum * totalWeight m) := by
    calc 2 * (choose2 n * eNum * eNum * totalWeight m)
        = (2 * choose2 n) * (eNum * eNum * totalWeight m) := by simp only [Nat.mul_assoc]
      _ = (n * (n - 1)) * (eNum * eNum * totalWeight m) := by rw [two_mul_choose2]
      _ = n * ((n - 1) * eNum * eNum * totalWeight m) := by simp only [Nat.mul_assoc]
  have hKt : eDen * (n * eNum * totalWeight m) = n * eNum * eDen * totalWeight m := by
    rw [Nat.mul_left_comm eDen (n * eNum)]; simp only [Nat.mul_assoc]
  rw [h2C, hKt] at h1
  have hL2 : n * (eDen * eDen * totalWeight m) + n * ((n - 1) * eNum * eNum * totalWeight m) =
      n * ((eDen * eDen + (n - 1) * eNum * eNum) * totalWeight m) := by
    rw [← Nat.mul_add, ← Nat.add_mul]
  have hR2 : n * (n * eNum * eDen * totalWeight m) + n * (eDen * eDen * sumS m) =
      n * (eDen * eDen * sumS m + n * eNum * eDen * totalWeight m) := by
    rw [← Nat.mul_add, Nat.add_comm]
  rw [hL2, hR2] at h1
  exact Nat.le_of_mul_le_mul_left h1 hn

/-- Upper bound in integer units, before clipping. -/
theorem pair_upper_general (n eNum eDen : Nat) (m : Mixture)
    (hK : eDen * sumK m = n * eNum * totalWeight m)
    (hK2 : eDen * eDen * sumK2 m = choose2 n * eNum * eNum * totalWeight m)
    (hT : 3 * (eDen * eDen * sumT m) = choose2 n * eNum * eNum * totalWeight m) :
    3 * (eDen * eDen * sumS m) + 3 * (n * eNum * eDen * totalWeight m) ≤
      (3 * (eDen * eDen) + 4 * (choose2 n * eNum * eNum)) * totalWeight m := by
  have h1 := Nat.mul_le_mul_left (3 * (eDen * eDen)) (upper_mixture m)
  have hL : 3 * (eDen * eDen) * (sumS m + sumK m) =
      3 * (eDen * eDen * sumS m) + 3 * (eDen * (eDen * sumK m)) := by
    rw [Nat.mul_add, Nat.mul_assoc 3 (eDen * eDen) (sumS m),
        Nat.mul_assoc 3 (eDen * eDen) (sumK m), Nat.mul_assoc eDen eDen (sumK m)]
  have hR : 3 * (eDen * eDen) * (totalWeight m + sumK2 m + sumT m) =
      3 * (eDen * eDen) * totalWeight m +
      3 * (eDen * eDen * sumK2 m) + 3 * (eDen * eDen * sumT m) := by
    rw [Nat.mul_add, Nat.mul_add,
        Nat.mul_assoc 3 (eDen * eDen) (sumK2 m), Nat.mul_assoc 3 (eDen * eDen) (sumT m)]
  rw [hL, hR, hK, hK2, hT] at h1
  have hKt : eDen * (n * eNum * totalWeight m) = n * eNum * eDen * totalWeight m := by
    rw [Nat.mul_left_comm eDen (n * eNum)]; simp only [Nat.mul_assoc]
  rw [hKt] at h1
  rw [Nat.add_mul (3 * (eDen * eDen)) (4 * (choose2 n * eNum * eNum)),
      Nat.mul_assoc 4 (choose2 n * eNum * eNum) (totalWeight m)]
  omega

/-! ### 4. Lemma 3 (Assigning error labels) unified via spread_bound -/

private theorem mix_exact_nat (a b c : Nat) (h1 : 3 * a < c) (h2 : c ≤ 3 * b) :
    3 * ((3 * b - c) * a + (c - 3 * a) * b) = c * ((3 * b - c) + (c - 3 * a)) := by
  let d := b - a; let r := c - 3 * a; let s := 3 * b - c
  have hb : b = a + d := by omega
  have hc : c = 3 * a + r := by omega
  have hsr : s + r = 3 * d := by omega
  change 3 * (s * a + r * b) = c * (s + r)
  calc 3 * (s * a + r * b)
      = 3 * (s * a + r * (a + d)) := by rw [hb]
    _ = 3 * (s * a + (r * a + r * d)) := by rw [Nat.mul_add r a d]
    _ = 3 * ((s * a + r * a) + r * d) := by rw [Nat.add_assoc]
    _ = 3 * ((s + r) * a + r * d) := by rw [← Nat.add_mul]
    _ = 3 * ((3 * d) * a + r * d) := by rw [hsr]
    _ = 3 * ((3 * a) * d + r * d) := by rw [Nat.mul_right_comm 3 d a]
    _ = 3 * ((3 * a + r) * d) := by rw [← Nat.add_mul]
    _ = 3 * (c * d) := by rw [← hc]
    _ = c * (3 * d) := by rw [Nat.mul_left_comm 3 c d]
    _ = c * (s + r) := by rw [← hsr]

private theorem mix_two_profiles (k : Nat) (pLo pHi : ErrorProfile)
    (hKLo : pLo.K = k) (hKHi : pHi.K = k)
    (hTLo : 3 * pLo.T ≤ choose2 k) (hTHi : choose2 k ≤ 3 * pHi.T)
    (sVal : Nat) (hSLo : pLo.S = sVal) (hSHi : pHi.S = sVal) :
    ∃ m : Mixture, 0 < totalWeight m ∧ allSameK k m ∧
      sumS m = sVal * totalWeight m ∧ 3 * sumT m = choose2 k * totalWeight m := by
  by_cases heq : 3 * pLo.T = choose2 k
  · refine ⟨[(1, pLo)], by simp [totalWeight], by simp [allSameK, hKLo],
            by simp [sumS, totalWeight, hSLo], ?_⟩
    simp only [sumT, totalWeight, Nat.one_mul, Nat.add_zero, Nat.mul_one]; exact heq
  · have hlt : 3 * pLo.T < choose2 k := by omega
    let wLo := 3 * pHi.T - choose2 k
    let wHi := choose2 k - 3 * pLo.T
    refine ⟨[(wLo, pLo), (wHi, pHi)], by simp only [totalWeight]; omega,
            by simp [allSameK, hKLo, hKHi], ?_, ?_⟩
    · simp only [sumS, totalWeight, hSLo, hSHi, Nat.add_zero]
      rw [Nat.mul_add, Nat.mul_comm sVal wLo, Nat.mul_comm sVal wHi]
    · simp only [sumT, totalWeight, Nat.add_zero]
      exact mix_exact_nat pLo.T pHi.T (choose2 k) hlt hTHi

/-- Unified spread lemma: shifting any balanced triple (a0+d1, a0+d2, a0) upward by a
    preserves 3*T <= C(K,2) because C(K,2) grows by 3 more than 3*T at every step. -/
private theorem spread_bound (d1 d2 a0 a : Nat)
    (h0 : 3 * (choose2 (a0 + d1) + choose2 (a0 + d2) + choose2 a0) ≤ choose2 (3 * a0 + d1 + d2)) :
    3 * (choose2 (a0 + a + d1) + choose2 (a0 + a + d2) + choose2 (a0 + a)) ≤
      choose2 (3 * (a0 + a) + d1 + d2) := by
  induction a with
  | zero => simp only [Nat.add_zero]; exact h0
  | succ a ih =>
    have h1 : choose2 (a0 + (a + 1) + d1) = choose2 (a0 + a + d1) + (a0 + a + d1) := by
      rw [show a0 + (a + 1) + d1 = (a0 + a + d1) + 1 by omega, choose2_succ]
    have h2 : choose2 (a0 + (a + 1) + d2) = choose2 (a0 + a + d2) + (a0 + a + d2) := by
      rw [show a0 + (a + 1) + d2 = (a0 + a + d2) + 1 by omega, choose2_succ]
    have h3 : choose2 (a0 + (a + 1)) = choose2 (a0 + a) + (a0 + a) := by
      rw [show a0 + (a + 1) = (a0 + a) + 1 by omega, choose2_succ]
    have h4 : choose2 (3 * (a0 + (a + 1)) + d1 + d2) =
        choose2 (3 * (a0 + a) + d1 + d2) + 3 * (3 * (a0 + a) + d1 + d2) + 3 := by
      rw [show 3 * (a0 + (a + 1)) + d1 + d2 = (3 * (a0 + a) + d1 + d2) + 3 by omega, choose2_add3]
    omega

private theorem failHigh_T (k : Nat) (hk : 3 ≤ k) : choose2 k ≤ 3 * choose2 (k - 1) := by
  have h1 := two_mul_choose2 k
  have h2 := two_mul_choose2 (k - 1)
  have hmul : k * (k - 1) ≤ (3 * (k - 2)) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
  have hre : (3 * (k - 2)) * (k - 1) = 3 * ((k - 1) * (k - 2)) := by
    rw [Nat.mul_assoc, Nat.mul_comm (k - 2) (k - 1)]
  rw [hre] at hmul; rw [show k - 1 - 1 = k - 2 by omega] at h2; omega

private theorem succHigh_odd_T (j : Nat) : choose2 (2 * j + 7) ≤ 3 * choose2 (2 * j + 5) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h1 : choose2 (2 * (j + 1) + 7) = choose2 (2 * j + 7) + 4 * j + 15 := by
      rw [show 2 * (j + 1) + 7 = (2 * j + 7) + 2 by omega, choose2_add2]; omega
    have h2 : choose2 (2 * (j + 1) + 5) = choose2 (2 * j + 5) + 4 * j + 11 := by
      rw [show 2 * (j + 1) + 5 = (2 * j + 5) + 2 by omega, choose2_add2]; omega
    omega


private theorem fails_12 (p : ErrorProfile) (h : p.c1 % 2 ≠ p.c2 % 2) : p.S = 0 := by
  simp [ErrorProfile.S, ErrorProfile.succeeds, h]

private theorem fails_23 (p : ErrorProfile) (h : p.c2 % 2 ≠ p.c3 % 2) : p.S = 0 := by
  simp [ErrorProfile.S, ErrorProfile.succeeds, h]

private theorem same_parity (p : ErrorProfile) (h : p.c1 % 2 = p.c2 % 2)
    (g : p.c2 % 2 = p.c3 % 2) : p.S = 1 := by
  simp [ErrorProfile.S, ErrorProfile.succeeds, h, g]

/-- Lemma 3 (failure half): For EVERY k >= 3, there exists a positive-weight mixture at
    fixed K = k with S = 0 everywhere and exact conditional mean T = C(k,2)/3. -/
theorem lemma3_fail_exact (k : Nat) (hk : 3 ≤ k) :
    ∃ m : Mixture, 0 < totalWeight m ∧ allSameK k m ∧
      sumS m = 0 ∧ 3 * sumT m = choose2 k * totalWeight m := by
  let pHi : ErrorProfile := ⟨k - 1, 1, 0⟩
  have hKHi : pHi.K = k := by simp only [pHi, ErrorProfile.K]; omega
  have hSHi : pHi.S = 0 := fails_23 pHi (by simp only [pHi]; omega)
  have hTHi : choose2 k ≤ 3 * pHi.T := by
    simp only [pHi, ErrorProfile.T, show choose2 1 = 0 by decide,
               show choose2 0 = 0 by decide, Nat.add_zero]
    exact failHigh_T k hk
  have hLo : ∃ pLo : ErrorProfile, pLo.K = k ∧ pLo.S = 0 ∧ 3 * pLo.T ≤ choose2 k := by
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    cases hrem with
    | inl _ =>
      let j := k / 3 - 1
      refine ⟨⟨0 + j + 2, 0 + j + 1, 0 + j⟩, by simp only [ErrorProfile.K]; omega,
              fails_12 _ (by dsimp; omega), ?_⟩
      rw [show k = 3 * (0 + j) + 2 + 1 by omega]; exact spread_bound 2 1 0 j (by decide)
    | inr h12 =>
      cases h12 with
      | inl _ =>
        let j := k / 3 - 1
        refine ⟨⟨1 + j + 1, 1 + j + 0, 1 + j⟩, by simp only [ErrorProfile.K]; omega,
                fails_12 _ (by dsimp; omega), ?_⟩
        rw [show k = 3 * (1 + j) + 1 + 0 by omega]; exact spread_bound 1 0 1 j (by decide)
      | inr _ =>
        let j := k / 3 - 1
        refine ⟨⟨1 + j + 1, 1 + j + 1, 1 + j⟩, by simp only [ErrorProfile.K]; omega,
                fails_23 _ (by dsimp; omega), ?_⟩
        rw [show k = 3 * (1 + j) + 1 + 1 by omega]; exact spread_bound 1 1 1 j (by decide)
  rcases hLo with ⟨lo, kl, sl, tl⟩
  simpa only [Nat.zero_mul] using mix_two_profiles k lo pHi kl hKHi tl hTHi 0 sl hSHi

/-- Lemma 3 (success half): For k = 4 and EVERY k >= 6, there exists a positive-weight
    mixture at fixed K = k with S = 1 everywhere and exact conditional mean T = C(k,2)/3. -/
theorem lemma3_succ_exact (k : Nat) (hk : k = 4 ∨ 6 ≤ k) :
    ∃ m : Mixture, 0 < totalWeight m ∧ allSameK k m ∧
      sumS m = totalWeight m ∧ 3 * sumT m = choose2 k * totalWeight m := by
  have hHi : ∃ pHi : ErrorProfile, pHi.K = k ∧ pHi.S = 1 ∧ choose2 k ≤ 3 * pHi.T := by
    cases mod2_cases k with
    | inl hev =>
      refine ⟨⟨k, 0, 0⟩, by simp only [ErrorProfile.K]; omega, same_parity _ hev rfl, ?_⟩
      simp only [ErrorProfile.T, show choose2 0 = 0 by decide, Nat.add_zero]; omega
    | inr hodd =>
      let j := (k - 7) / 2
      refine ⟨⟨2 * j + 5, 1, 1⟩, by simp only [ErrorProfile.K]; omega,
              same_parity _ (by dsimp; omega) rfl, ?_⟩
      simp only [ErrorProfile.T, show choose2 1 = 0 by decide, Nat.add_zero]
      rw [show k = 2 * j + 7 by omega]; exact succHigh_odd_T j
  -- Only three cases. Adding two errors to any color preserves its parity.
  have hLo : ∃ p : ErrorProfile, p.K = k ∧ p.S = 1 ∧ 3 * p.T ≤ choose2 k := by
    have cases3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases cases3 with h | h | h
    · let j := k / 3
      refine ⟨⟨0+j,0+j,0+j⟩, by simp only [ErrorProfile.K]; omega,
              same_parity _ rfl rfl, ?_⟩
      rw [show k = 3*(0+j)+0+0 by omega]
      exact spread_bound 0 0 0 j (by decide)
    · let j := (k-4)/3
      refine ⟨⟨0+j+2,0+j+2,0+j⟩, by simp only [ErrorProfile.K]; omega,
              same_parity _ rfl (by dsimp; omega), ?_⟩
      rw [show k = 3*(0+j)+2+2 by omega]
      exact spread_bound 2 2 0 j (by decide)
    · let j := (k-5)/3
      refine ⟨⟨1+j+2,1+j,1+j⟩, by simp only [ErrorProfile.K]; omega,
              same_parity _ (by dsimp; omega) rfl, ?_⟩
      rw [show k = 3*(1+j)+2+0 by omega]
      exact spread_bound 2 0 1 j (by decide)
  rcases hLo with ⟨lo, kl, sl, tl⟩
  rcases hHi with ⟨hi, kh, sh, th⟩
  simpa only [Nat.one_mul] using mix_two_profiles k lo hi kl kh tl th 1 sl sh

/-! ### 5. Certified concrete witnesses and bounds (n = 3, f = 4/5 and n = 16, f = 9/10) -/

def w_n3_lower : Mixture := [(12, ⟨0, 0, 0⟩), (12, ⟨1, 0, 0⟩), (1, ⟨2, 1, 0⟩)]
def w_n3_upper : Mixture := [(13, ⟨0, 0, 0⟩), (9, ⟨1, 0, 0⟩), (1, ⟨2, 0, 0⟩), (2, ⟨1, 1, 0⟩)]
def w_n16_zero : Mixture := [(8, ⟨1, 0, 0⟩), (1, ⟨2, 1, 1⟩), (1, ⟨3, 1, 0⟩)]
def w_n16_one  : Mixture := [(5, ⟨0, 0, 0⟩), (6, ⟨2, 0, 0⟩), (4, ⟨1, 1, 1⟩)]

theorem witness_n3_f45_lower :
    allBounded 3 w_n3_lower ∧ totalWeight w_n3_lower = 25 ∧ sumK w_n3_lower = 15 ∧
    sumK2 w_n3_lower = 3 ∧ sumT w_n3_lower = 1 ∧ sumS w_n3_lower = 12 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp [allBounded, w_n3_lower, ErrorProfile.K]

theorem witness_n3_f45_upper :
    allBounded 3 w_n3_upper ∧ totalWeight w_n3_upper = 25 ∧ sumK w_n3_upper = 15 ∧
    sumK2 w_n3_upper = 3 ∧ sumT w_n3_upper = 1 ∧ sumS w_n3_upper = 14 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp [allBounded, w_n3_upper, ErrorProfile.K]

theorem witness_n16_f910_zero :
    allBounded 16 w_n16_zero ∧ totalWeight w_n16_zero = 10 ∧ sumK w_n16_zero = 16 ∧
    sumK2 w_n16_zero = 12 ∧ sumT w_n16_zero = 4 ∧ sumS w_n16_zero = 0 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp [allBounded, w_n16_zero, ErrorProfile.K]

theorem witness_n16_f910_one :
    allBounded 16 w_n16_one ∧ totalWeight w_n16_one = 15 ∧ sumK w_n16_one = 24 ∧
    sumK2 w_n16_one = 18 ∧ sumT w_n16_one = 6 ∧ sumS w_n16_one = 15 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp [allBounded, w_n16_one, ErrorProfile.K]

/- Ordered pair masses after averaging the six color permutations.
   No integer division enters any of these sixteen probability equalities. -/
def draws (n i j : Nat) (p : ErrorProfile) : Nat :=
  let z := n - p.K
  let a := p.c1
  let b := p.c2
  let c := p.c3
  let rows := [[z,a,b,c],[z,a,c,b],[z,b,a,c],[z,b,c,a],[z,c,a,b],[z,c,b,a]]
  (rows.map fun r => r.getD i 0 * (r.getD j 0 - (if i = j then 1 else 0))).sum

def productPairs (n u : Nat) (m : Mixture) : Bool :=
  let prob := fun i : Nat => if i = 0 then u else 1
  decide (2 ≤ n) && decide (0 < totalWeight m) &&
  m.all (fun row => decide (row.2.K ≤ n)) &&
  (List.range 4).all (fun i => (List.range 4).all (fun j =>
    (m.map fun row => row.1 * draws n i j row.2).sum * ((u+3)*(u+3)) ==
      6 * n * (n-1) * totalWeight m * prob i * prob j))

theorem lower3_pairs : productPairs 3 12 w_n3_lower = true := by decide +kernel
theorem upper3_pairs : productPairs 3 12 w_n3_upper = true := by decide +kernel
theorem lower16_pairs : productPairs 16 27 w_n16_zero = true := by decide +kernel
theorem upper16_pairs : productPairs 16 27 w_n16_one = true := by decide +kernel

theorem lower_bound_n3_f45 (m : Mixture) (hb : allBounded 3 m)
    (hK : 5 * sumK m = 3 * totalWeight m) (hK2 : 25 * sumK2 m = 3 * totalWeight m) :
    12 * totalWeight m ≤ 25 * sumS m := by
  have h := pair_lower_general 3 1 5 m (by decide) hb (by omega) (by rw [show choose2 3 = 3 by rfl]; omega)
  omega

theorem upper_bound_n3_f45 (m : Mixture)
    (hK : 5 * sumK m = 3 * totalWeight m) (hK2 : 25 * sumK2 m = 3 * totalWeight m)
    (hT : 25 * sumT m = totalWeight m) :
    25 * sumS m ≤ 14 * totalWeight m := by
  have h := pair_upper_general 3 1 5 m
    (by omega) (by rw [show choose2 3 = 3 by rfl]; omega) (by rw [show choose2 3 = 3 by rfl]; omega)
  rw [show choose2 3 = 3 by rfl] at h; omega

/-! ### 6. Theorem 6 (Proper-subset independence): Discrete Abel summation over Int -/

def intSum (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | m + 1 => intSum f m + f (m + 1)

def abelTail (w f : Nat → Int) : Nat → Int
  | 0 => 0
  | j + 1 => abelTail w f j + (w j - w (j+1)) * intSum f j

theorem abel_summation_identity (w f : Nat → Int) (m : Nat) :
    intSum (fun k => w k * f k) m = w m * intSum f m + abelTail w f m := by
  induction m with
  | zero => simp [intSum, abelTail]
  | succ k ih =>
    simp only [intSum, abelTail, ih, Int.mul_add, Int.sub_mul]
    omega

private theorem int_mul_nonpos {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h1 : 0 ≤ a * (-b) := Int.mul_nonneg ha (by omega)
  rw [Int.mul_neg] at h1; omega


/-- Read the minority counts from the middle back to the end of the cube.
    The manuscript's suffix conditions then become prefix conditions. -/
theorem abel_suffix_nonpos (w f : Nat → Int) (m : Nat)
    (hn : 0 ≤ w m) (hd : ∀ j, j < m → w (j+1) ≤ w j)
    (hp : ∀ j, j ≤ m → intSum f j ≤ 0) :
    intSum (fun k => w k * f k) m ≤ 0 := by
  rw [abel_summation_identity]
  have h := int_mul_nonpos hn (hp m (Nat.le_refl _))
  have tail : ∀ k, k ≤ m → abelTail w f k ≤ 0 := by
    intro k
    induction k with
    | zero => intro _; exact Int.le_refl 0
    | succ k ih =>
      intro hk
      have ht := ih (by omega)
      have hw := hd k hk
      have step : (w k - w (k+1)) * intSum f k ≤ 0 :=
        int_mul_nonpos (by omega) (hp k (by omega))
      rw [abelTail]
      omega
  have := tail m (Nat.le_refl _)
  omega

/-- The adjacent inequalities actually imply every required prefix bound. -/
theorem alternating_prefix (f : Nat → Int) (m : Nat)
    (hf : f 0 ≤ 0) (ha : ∀ i, i < m → f i + f (i+1) ≤ 0) :
    ∀ j, j ≤ m → intSum f j ≤ 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    match j with
    | 0 => exact hf
    | 1 => exact ha 0 (by omega)
    | i + 2 =>
      have h := ih i (by omega) (by omega)
      have ht := ha (i+1) (by omega)
      change intSum f i + f (i+1) + f (i+1+1) ≤ 0
      omega

theorem odd_weighted_bound (w f : Nat → Int) (m : Nat) (base : Int)
    (hw : 0 ≤ w m) (hd : ∀ j, j < m → w (j+1) ≤ w j)
    (hf : f 0 ≤ 0) (ha : ∀ i, i < m → f i + f (i+1) ≤ 0)
    (hc : base + 2 * f m ≤ 0) :
    base + 2 * f m + intSum (fun k => w k * f k) m ≤ 0 := by
  have h := abel_suffix_nonpos w f m hw hd (alternating_prefix f m hf ha)
  omega

/-! ### 7. Section 7 (Theorem 7): Selection by the Bell record -/

theorem acceptance_bounds (a b accS accF totS totF l u : Nat)
    (haS : a * totS ≤ accS) (hbS : accS ≤ b * totS)
    (haF : a * totF ≤ accF) (hbF : accF ≤ b * totF)
    (hl : l ≤ totS) (hu : totS ≤ u) :
    a * l ≤ accS ∧
    (accS + accF) + b * l ≤ accS + b * (totS + totF) ∧
    accS ≤ b * u ∧
    accS + a * (totS + totF) ≤ (accS + accF) + a * u := by
  have h1 := Nat.mul_le_mul_left a hl
  have h2 := Nat.mul_le_mul_left b hl
  have h3 := Nat.mul_le_mul_left b hu
  have h4 := Nat.mul_le_mul_left a hu
  rw [Nat.mul_add b totS totF, Nat.mul_add a totS totF]; omega

theorem selection_split_around_half (p delta : Int) (hdelta : delta ≠ 0) :
    (p + 2 * delta) + (p - 2 * delta) = 2 * p ∧
    ((p < p + 2 * delta ∧ p - 2 * delta < p) ∨
     (p + 2 * delta < p ∧ p < p - 2 * delta)) := by
  omega

/-- All fractions are cross-multiplied. These equalities concern the
    reported table, with no density-matrix construction assumed verified. -/
theorem example_13_16_split :
    2 * 65 > 128 ∧ 2 * 31 < 64 ∧ 2 * 451 > 832 ∧
    2 * 467 > 704 ∧ 2 * 419 > 704 ∧
    13 + 11 = 24 ∧ 65 * 2 ≤ 145 ∧ 145 ≤ 37 * 4 ∧
    (13 * 31 * 704 + 11 * 467 * 64) * 256 = 145 * 24 * 64 * 704 ∧
    (13 * 451 * 704 + 11 * 419 * 832) * 256 = 145 * 24 * 832 * 704 := by
  decide

end RepeaterChain

#print axioms RepeaterChain.xor_comm
#print axioms RepeaterChain.xor_assoc
#print axioms RepeaterChain.xor_I_left
#print axioms RepeaterChain.xor_self
#print axioms RepeaterChain.wordSum_eq_I_iff_succeeds
#print axioms RepeaterChain.errors_le_length
#print axioms RepeaterChain.choose2_succ
#print axioms RepeaterChain.two_mul_choose2
#print axioms RepeaterChain.choose2_formula
#print axioms RepeaterChain.lower_pointwise
#print axioms RepeaterChain.upper_pointwise
#print axioms RepeaterChain.word_bounds
#print axioms RepeaterChain.lower_mixture
#print axioms RepeaterChain.upper_mixture
#print axioms RepeaterChain.success_le_mass
#print axioms RepeaterChain.pair_lower_general
#print axioms RepeaterChain.pair_upper_general
#print axioms RepeaterChain.lemma3_fail_exact
#print axioms RepeaterChain.lemma3_succ_exact
#print axioms RepeaterChain.witness_n3_f45_lower
#print axioms RepeaterChain.witness_n3_f45_upper
#print axioms RepeaterChain.witness_n16_f910_zero
#print axioms RepeaterChain.witness_n16_f910_one
#print axioms RepeaterChain.lower3_pairs
#print axioms RepeaterChain.upper3_pairs
#print axioms RepeaterChain.lower16_pairs
#print axioms RepeaterChain.upper16_pairs
#print axioms RepeaterChain.lower_bound_n3_f45
#print axioms RepeaterChain.upper_bound_n3_f45
#print axioms RepeaterChain.abel_summation_identity
#print axioms RepeaterChain.abel_suffix_nonpos
#print axioms RepeaterChain.alternating_prefix
#print axioms RepeaterChain.odd_weighted_bound
#print axioms RepeaterChain.acceptance_bounds
#print axioms RepeaterChain.selection_split_around_half
#print axioms RepeaterChain.example_13_16_split
