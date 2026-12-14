import Mathlib
import RepeaterCore

/- Real bounds from finite Bell-label laws. The category TV condition here is
   classical. Reducing quantum states to those laws is a separate argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open RepeaterChain
namespace Network
noncomputable section

def pairs (n : ℝ) := n * (n-1) / 2
def lo (n e q : ℝ) := 1 - n*e + (n-1)*q
def hi (n e q c : ℝ) := 1 - n*e + pairs n * (q+c)

/-- A real distribution on finitely many profiles. The equalities identify
    the averaged single error, double error, equal error and success rates. -/
theorem moment_bounds {ι : Type} (s : Finset ι) (w : ι → ℝ) (p : ι → ErrorProfile)
    (n : ℕ) (e q c F : ℝ) (hn : 0 < n)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (hk : ∀ i ∈ s, (p i).K ≤ n)
    (h1 : ∑ i ∈ s, w i * ((p i).K : ℝ) = n * e)
    (h2 : ∑ i ∈ s, w i * (choose2 (p i).K : ℝ) = pairs n * q)
    (ht : ∑ i ∈ s, w i * ((p i).T : ℝ) = pairs n * c)
    (hs : ∑ i ∈ s, w i * ((p i).S : ℝ) = F) :
    (0 ≤ F ∧ F ≤ 1) ∧ lo n e q ≤ F ∧ F ≤ hi n e q c := by
  have a : ∑ i ∈ s, ((n:ℝ)*w i + 2*(w i*(choose2 (p i).K : ℝ))) ≤
      ∑ i ∈ s, ((n:ℝ)*(w i*(p i).K) + (n:ℝ)*(w i*(p i).S)) := by
    apply Finset.sum_le_sum
    intro i hi'
    have h : (n:ℝ) + 2*(choose2 (p i).K : ℝ) ≤
        (n:ℝ)*(p i).K + (n:ℝ)*(p i).S := by
      exact_mod_cast lower_pointwise n (p i) (hk i hi')
    linarith only [mul_le_mul_of_nonneg_left h (hw i hi')]
  have b : ∑ i ∈ s, (w i*((p i).S : ℝ) + w i*((p i).K : ℝ)) ≤
      ∑ i ∈ s, (w i + w i*(choose2 (p i).K : ℝ) + w i*((p i).T : ℝ)) := by
    apply Finset.sum_le_sum
    intro i hi'
    have h : ((p i).S : ℝ) + (p i).K ≤ 1 + (choose2 (p i).K : ℝ) + (p i).T := by
      exact_mod_cast upper_pointwise (p i)
    linarith only [mul_le_mul_of_nonneg_left h (hw i hi')]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hm, h1, h2, ht, hs] at a b
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hs]
    exact Finset.sum_nonneg fun i h => mul_nonneg (hw i h) (Nat.cast_nonneg _)
  · rw [← hs, ← hm]
    apply Finset.sum_le_sum
    intro i h
    have hS : (p i).S ≤ 1 := by unfold ErrorProfile.S; split <;> omega
    exact mul_le_of_le_one_right (hw i h) (by exact_mod_cast hS)
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
    unfold lo
    unfold pairs at a
    linarith only [a]
  · unfold hi
    linarith only [b]

theorem exact_pair_interval (n e F : ℝ) (hp : 0 ≤ F ∧ F ≤ 1)
    (h : lo n e (e^2) ≤ F ∧ F ≤ hi n e (e^2) (e^2/3)) :
    max 0 (1-n*e+(n-1)*e^2) ≤ F ∧
    F ≤ min 1 (1-n*e+2*n*(n-1)*e^2/3) := by
  refine ⟨max_le hp.1 h.1, le_min hp.2 ?_⟩
  unfold hi pairs at h
  linarith [h.2]

theorem complete_ambiguity (n e : ℝ) (he : 0 < e) (hu : e ≤ 1/2) (hn : 3 ≤ n) :
    (max 0 (lo n e (e^2)) = 0 ∧ min 1 (hi n e (e^2) (e^2/3)) = 1)
      ↔ 3/2 ≤ (n-1)*e := by
  unfold lo hi pairs
  constructor
  · rintro ⟨_, h⟩
    have hb := min_le_right (1:ℝ) (1-n*e+n*(n-1)/2*(e^2+e^2/3))
    rw [h] at hb
    by_contra! hlt
    linarith only [hb, mul_pos (mul_pos (show 0 < n by linarith) he) (sub_pos.mpr hlt)]
  · intro h
    constructor
    · apply max_eq_left
      linarith only [mul_nonneg (show 0 ≤ 1-e by linarith) (show 0 ≤ (n-1)*e-1 by linarith)]
    · apply min_eq_left
      linarith only [mul_nonneg (mul_nonneg (show 0 ≤ n by linarith) he.le) (sub_nonneg.mpr h)]

/-- Half the L1 distance on the four events II, exactly one error, two
    equal errors, two different errors. Here q=c+d and e+x is observed. -/
def tv (e x q c : ℝ) : ℝ :=
  (|q-e^2-2*x| + |2*(x-q+e^2)| + |c-e^2/3| + |q-c-2*e^2/3|) / 2

theorem category_bounds (e x q c ε : ℝ) (h : tv e x q c ≤ ε) :
    e^2+x-ε/2 ≤ q ∧ e^2+2*x-ε ≤ q ∧
    q+c ≤ 4*e^2/3+2*x+ε ∧ q+c ≤ 4*e^2/3+2*ε := by
  unfold tv at h
  have a := neg_le_abs (q-e^2-2*x)
  have a' := le_abs_self (q-e^2-2*x)
  have b := le_abs_self (2*(x-q+e^2))
  have b' := neg_le_abs (2*(x-q+e^2))
  have g := le_abs_self (c-e^2/3)
  have g' := neg_le_abs (c-e^2/3)
  have d := le_abs_self (q-c-2*e^2/3)
  have d' := neg_le_abs (q-c-2*e^2/3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h,a,b,g',d']
  · linarith only [h,a,b,g,d]
  · linarith only [h,a',b',g,d']
  · have hc : c ≤ e^2/3+ε := by linarith only [h,a,b',g,d']
    have hq : q ≤ e^2+ε := by linarith only [h,a,b',g,d]
    linarith only [hc,hq]

/-- No assumption q ≥ max(0,e²+h−ε/2) is needed. -/
theorem noisy_lower_general (n e x q ε η : ℝ)
    (hn : 2 ≤ n) (hx : x ≤ η) (hq : 0 ≤ q)
    (hb : e^2+x-ε/2 ≤ q) (ha : e^2+2*x-ε ≤ q) :
    lo n (e+min η (ε/2)) (max 0 (e^2+min η (ε/2)-ε/2)) ≤ lo n (e+x) q := by
  unfold lo
  have hn1 : 0 ≤ n-1 := by linarith
  by_cases ht : x ≤ min η (ε/2)
  · rcases le_total 0 (e^2+min η (ε/2)-ε/2) with hz | hz
    · rw [max_eq_right hz]
      linarith only [ht,mul_le_mul_of_nonneg_left hb hn1]
    · rw [max_eq_left hz]
      linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ n by linarith),mul_nonneg hn1 hq]
  · have hlt : ε/2 < x := by
      by_contra! h
      exact ht (le_min hx h)
    rw [min_eq_right (le_trans hlt.le hx), add_sub_cancel_right, max_eq_right (sq_nonneg e)]
    linarith only [mul_le_mul_of_nonneg_left ha hn1, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hlt.le)]

theorem noisy_upper_general (n e x q c ε η : ℝ)
    (hn : 2 ≤ n) (hx : x ≤ η) (hb : q+c ≤ 4*e^2/3+2*x+ε)
    (ha : q+c ≤ 4*e^2/3+2*ε) :
    hi n (e+x) q c ≤ hi n e (e^2) (e^2/3)+pairs n*ε+n*(n-2)*min η (ε/2) := by
  have hp : 0 ≤ n := by linarith
  have hc : 0 ≤ pairs n := by
    unfold pairs
    exact div_nonneg (mul_nonneg hp (by linarith)) (by norm_num)
  unfold hi
  by_cases ht : x ≤ min η (ε/2)
  · have h := mul_le_mul_of_nonneg_left hb hc
    have g := mul_le_mul_of_nonneg_left ht (mul_nonneg hp (sub_nonneg.mpr hn))
    unfold pairs at h ⊢
    linarith only [h,g]
  · have hlt : ε/2 < x := by
      by_contra! h
      exact ht (le_min hx h)
    rw [min_eq_right (le_trans hlt.le hx)]
    have h := mul_le_mul_of_nonneg_left ha hc
    unfold pairs at h ⊢
    linarith only [h, mul_le_mul_of_nonneg_left hlt.le hp]

theorem calibrated_interval (n e x q c F ε η : ℝ)
    (hn : 3 ≤ n) (hx : |x| ≤ η) (hq : 0 ≤ q) (ht : tv e x q c ≤ ε)
    (hp : 0 ≤ F ∧ F ≤ 1) (hl : lo n (e+x) q ≤ F) (hu : F ≤ hi n (e+x) q c) :
    let h := min η (ε/2)
    max 0 (lo n (e+h) (max 0 (e^2+h-ε/2))) ≤ F ∧
    F ≤ min 1 (hi n e (e^2) (e^2/3)+pairs n*ε+n*(n-2)*h) := by
  rcases category_bounds e x q c ε ht with ⟨b,a,u,v⟩
  have hm : 2 ≤ n := by linarith
  have hg := (abs_le.mp hx).2
  exact ⟨max_le hp.1 ((noisy_lower_general n e x q ε η hm hg hq b a).trans hl),
    le_min hp.2 (hu.trans (noisy_upper_general n e x q c ε η hm hg u v))⟩

theorem noisy_pair_only_lower (n e x q c ε : ℝ) (hn : 2 ≤ n) (ht : tv e x q c ≤ ε) :
    lo n e (e^2) - n*ε/2 ≤ lo n (e+x) q := by
  rcases category_bounds e x q c ε ht with ⟨b,a,_,_⟩
  unfold lo at *
  rcases le_total x (ε/2) with hx | hx
  · linarith only [hx,mul_le_mul_of_nonneg_left b (show 0 ≤ n-1 by linarith)]
  · linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ n-1 by linarith),
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hx)]

theorem calibration_counterexamples :
    tv (1/10) 0 (1/200) (1/600) = 1/100 ∧
    (1:ℝ)/200 < max 0 ((1/10)^2+1/200-1/100/2) ∧
    tv (1/10) (1/100) (1/50) (1/75) = 1/100 ∧ (1:ℝ)/100 > 1/100/2 := by
  norm_num [tv,abs_of_nonneg,abs_of_nonpos]

theorem lower_masses (n e z : ℝ) (hn : 0 ≤ n) (hz : 0 ≤ z) (he : z ≤ e)
    (hl : 0 ≤ lo n e z) :
    let p₁ := n*(e-z)
    0 ≤ p₁ ∧ lo n e z + p₁ + z = 1 ∧ p₁ + n*z = n*e ∧
    0 ≤ z ∧ 0 ≤ lo n e z := by
  dsimp
  exact ⟨mul_nonneg hn (sub_nonneg.mpr he),by unfold lo; ring,by ring,hz,hl⟩

theorem upper_moments (μ v : ℝ) :
    let p₀ := 1-μ+7*v/9
    let p₁ := μ-4*v/3
    let p₂ := v/3
    let p₃ := 2*v/9
    p₀+p₁+p₂+p₃=1 ∧ p₁+2*p₂+3*p₃=μ ∧ p₂+3*p₃=v ∧
      3*p₂=v ∧ p₀+p₂+p₃=1-μ+4*v/3 := by
  dsimp
  constructor
  · ring
  · exact ⟨by ring, by ring, by ring, by ring⟩

theorem upper_perturbation (n h ε : ℝ) :
    let δ := ε/2+h
    let d₂ := pairs n*δ
    let d₁ := n*h-2*d₂
    let d₀ := d₂-n*h
    d₀+d₁+d₂=0 ∧ d₁+2*d₂=n*h ∧ d₀+d₂=pairs n*ε+n*(n-2)*h := by
  dsimp
  unfold pairs
  exact ⟨by ring, by ring, by ring⟩

theorem interpolation_slack (t k : ℝ) (hk : 1 ≤ k) :
    (t+1/2)*(2*k-t) ≤ (k+1/4)^2 ∧ (k+1/4)^2 < k*(k+1) ∧
    (t+1/2)*(7/12-t/9) ≤ 529/576 ∧ (t+1/2)*((9-t)/24) ≤ 361/384 := by
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg (t-k+1/4)]
  · nlinarith
  · nlinarith [sq_nonneg (t-19/8)]
  · nlinarith [sq_nonneg (t-17/4)]

theorem scores (n b c d : ℝ) :
    1-3*n/8*(4/3*(b+2*c+2*d))+9*(n-1)/16*(16/9*(c+d)) =
      lo n ((b+2*c+2*d)/2) (c+d) ∧
    1-3*n/8*(4/3*(b+2*c+2*d))+3/4*pairs n*(4/3*(2*c+d)) =
      hi n ((b+2*c+2*d)/2) (c+d) c := by
  unfold lo hi
  constructor <;> ring

theorem three_score (s z : ℝ) (hs : s=1 ∨ s= -1) (hz : z=1 ∨ z= -1) :
    1-9/8*(2-s-z)+18/16*((1-s)*(1-z)) = if s=z then 1 else -5/4 := by
  rcases hs with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

theorem chsh_average (x y z F : ℝ) (hs : x+y+z=4*F-1) :
    2*(4*F-1)/3 ≤ max (x+y) (max (x+z) (y+z)) := by
  have a := le_max_left (x+y) (max (x+z) (y+z))
  have b := (le_max_left (x+z) (y+z)).trans (le_max_right (x+y) _)
  have c := (le_max_right (x+z) (y+z)).trans (le_max_right (x+y) _)
  linarith

theorem chsh_threshold (F : ℝ) :
    2 < 2*Real.sqrt 2*max 0 ((4*F-1)/3) ↔ (1+3/Real.sqrt 2)/4 < F := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have h : 0 < 1/Real.sqrt 2 := by positivity
  have eq : 2*Real.sqrt 2*(1/Real.sqrt 2) = 2 := by field_simp
  rw [show (3:ℝ)/Real.sqrt 2 = 3*(1/Real.sqrt 2) by ring]
  conv_lhs => lhs; rw [← eq]
  rw [mul_lt_mul_iff_right₀ (by positivity : 0 < 2*Real.sqrt 2), lt_max_iff]
  constructor
  · rintro (a | a)
    · linarith
    · linarith
  · intro a
    right
    linarith

theorem selection_interval (l u F p A B a b : ℝ)
    (hl : l ≤ F) (hu : F ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a*F ≤ A ∧ A ≤ b*F) (hB : a*(1-F) ≤ B ∧ B ≤ b*(1-F))
    (hp : p=A+B) :
    max (a*l) (p-b*(1-l)) ≤ A ∧ A ≤ min (b*u) (p-a*(1-u)) := by
  refine ⟨max_le ((mul_le_mul_of_nonneg_left hl ha).trans hA.1) ?_,
    le_min (hA.2.trans (mul_le_mul_of_nonneg_left hu hb)) ?_⟩
  · linarith only [hp,hB.2,mul_le_mul_of_nonneg_left hl hb]
  · linarith only [hp,hB.1,mul_le_mul_of_nonneg_left hu ha]

theorem retained_entangled (p l Fq : ℝ) (hp : 0 < p)
    (h : p-1+l ≤ p*Fq) (hkeep : 2*(1-l) < p) : 1/2 < Fq := by
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith

/-- Finite, arbitrarily correlated multi-delivery MGF comparison.
    Set a j = 2^(s j) - 1 for a nonnegative tilt, X j i the j-th
    success indicator on outcome i, B=1 and μ the reference law.
    Induction also works for the unnormalized restricted measures. -/
theorem subset_tilt {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (μ : ι → ℝ) (X : κ → ι → ℝ) (a : κ → ℝ) (B : ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (h : ∀ u ⊆ t, (∑ i ∈ s, μ i * ∏ j ∈ u, X j i) ≤ B * ∏ _j ∈ u, (1/2:ℝ)) :
    (∑ i ∈ s, μ i * ∏ j ∈ t, (1+a j*X j i)) ≤ B * ∏ j ∈ t, (1+a j/2) := by
  classical
  induction t using Finset.induction_on generalizing μ B with
  | empty => simpa using h ∅ (by simp)
  | @insert j t hj ih =>
    have full := ih μ B (fun u hu => h u (hu.trans (Finset.subset_insert j t)))
    have restricted := ih (fun i => μ i*X j i) (B*(1/2)) (by
      intro u hu
      have hju : j ∉ u := fun hj' => hj (hu hj')
      have m := h (insert j u) (Finset.insert_subset_insert j hu)
      simpa only [Finset.prod_insert hju, mul_assoc] using m)
    have eq : (∑ i ∈ s, μ i * ∏ l ∈ insert j t, (1+a l*X l i)) =
        (∑ i ∈ s, μ i * ∏ l ∈ t, (1+a l*X l i)) +
        a j * ∑ i ∈ s, μ i*X j i * ∏ l ∈ t, (1+a l*X l i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.prod_insert hj]
      ring
    rw [eq,Finset.prod_insert hj]
    linarith only [full,mul_le_mul_of_nonneg_left restricted (ha j)]

/-- Realize the two calibration counterexamples with explicit profiles
    at n=3. The failure mixture has masses 142,57,1 out of 200.
    The second has masses 71,27,1,1 out of 100. -/
theorem noisy_profiles :
    let m : Mixture := [(142,⟨0,0,0⟩),(57,⟨1,0,0⟩),(1,⟨2,1,0⟩)]
    let v : Mixture := [(71,⟨0,0,0⟩),(27,⟨1,0,0⟩),(1,⟨3,0,0⟩),(1,⟨2,1,0⟩)]
    totalWeight m=200 ∧ sumK m=60 ∧ sumK2 m=3 ∧ sumT m=1 ∧ sumS m=142 ∧
    totalWeight v=100 ∧ sumK v=33 ∧ sumK2 v=6 ∧ sumT v=4 ∧ sumS v=71 := by
  decide +kernel

theorem zero16_negative_score :
    2*16*totalWeight w_n16_zero + 4*sumK2 w_n16_zero < 2*16*sumK w_n16_zero := by
  decide +kernel

/-- The all-acceptance relation collapses the interval when the filter
    is constant and positive. -/
theorem constant_selection (F p q A B : ℝ) (hq : 0 < q)
    (hA : A=q*F) (hB : B=q*(1-F)) (hp : p=A+B) : p=q ∧ A/p=F := by
  have h : p=q := by linarith
  refine ⟨h, ?_⟩
  rw [h,div_eq_iff hq.ne',hA,mul_comm]

end
end Network

#print axioms Network.moment_bounds
#print axioms Network.exact_pair_interval
#print axioms Network.complete_ambiguity
#print axioms Network.category_bounds
#print axioms Network.noisy_lower_general
#print axioms Network.noisy_upper_general
#print axioms Network.calibrated_interval
#print axioms Network.noisy_pair_only_lower
#print axioms Network.calibration_counterexamples
#print axioms Network.lower_masses
#print axioms Network.upper_moments
#print axioms Network.upper_perturbation
#print axioms Network.interpolation_slack
#print axioms Network.scores
#print axioms Network.three_score
#print axioms Network.chsh_average
#print axioms Network.chsh_threshold
#print axioms Network.selection_interval
#print axioms Network.retained_entangled
#print axioms Network.subset_tilt
#print axioms Network.noisy_profiles
#print axioms Network.zero16_negative_score
#print axioms Network.constant_selection
