import Std

/- Exact finite certificates for the repeater-chain research draft.
   Each orbit has an integer mass, three nonzero color counts and n-k zeros.
   Positions and the three nonzero color names are randomized uniformly.
   No floating point evaluation or external solver is used. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Repeater

def pairs (k : Nat) := k * (k - 1) / 2

def success (x y z : Nat) : Nat :=
  if x % 2 = y % 2 ∧ y % 2 = z % 2 then 1 else 0

/-- Lower counting inequality with n cleared. -/
theorem lower (n x y z : Nat) (h : x+y+z ≤ n) :
    n + (x+y+z) * (x+y+z-1) ≤ n * (x+y+z) + n * success x y z := by
  by_cases hz : x+y+z = 0
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hw : z = 0 := by omega
    simp [hx, hy, hw, success]
  · have hm := Nat.mul_le_mul_right (x+y+z-1) h
    rw [Nat.mul_sub_left_distrib n, Nat.mul_one] at hm
    have hn := Nat.mul_le_mul_left n (show 1 ≤ x+y+z by omega)
    rw [Nat.mul_one] at hn
    omega

/-- Only matching errors at weight two can give zero syndrome. -/
theorem two (x y z : Nat) (h : x+y+z = 2) :
    success x y z ≤ pairs x + pairs y + pairs z := by
  unfold success
  split
  · have hc : x = 2 ∨ y = 2 ∨ z = 2 := by omega
    have hp : pairs 2 = 1 := by decide
    rcases hc with hx | hy | hz
    · rw [hx, hp]
      omega
    · rw [hy, hp]
      omega
    · rw [hz, hp]
      omega
  · omega

/-- Upper counting inequality, including all word lengths. -/
theorem upper (x y z : Nat) :
    success x y z + (x+y+z) ≤
    1 + pairs (x+y+z) + (pairs x + pairs y + pairs z) := by
  have hs : success x y z ≤ 1 := by
    unfold success
    split <;> omega
  by_cases h : x+y+z ≥ 3
  · have hm := Nat.mul_le_mul_right (x+y+z-1) h
    have hp : x+y+z ≤ pairs (x+y+z) := by
      unfold pairs
      omega
    omega
  · by_cases h2 : x+y+z = 2
    · have ht := two x y z h2
      have hp : pairs (x+y+z) = 1 := by rw [h2]; decide
      omega
    · have small : (x = 0 ∧ y = 0 ∧ z = 0) ∨
          (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 0) ∨
          (x = 0 ∧ y = 0 ∧ z = 1) := by omega
      rcases small with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

structure Orbit where
  mass : Nat
  x : Nat
  y : Nat
  z : Nat

def weight (o : Orbit) := o.x + o.y + o.z
def total (xs : List Orbit) (f : Orbit → Nat) : Nat :=
  (xs.map fun o => o.mass * f o).sum

/-- Transfer a pointwise bound to any finite, unnormalized integer mixture. -/
theorem aggregate (xs : List Orbit) (f g : Orbit → Nat)
    (h : ∀ o ∈ xs, f o ≤ g o) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ha := Nat.mul_le_mul_left a.mass (h a (by simp))
    have hl := ih (fun o ho => h o (by simp [ho]))
    simpa [total] using Nat.add_le_add ha hl

theorem mixtureLower (n : Nat) (xs : List Orbit)
    (h : ∀ o ∈ xs, weight o ≤ n) :
    total xs (fun o => n + weight o * (weight o - 1)) ≤
    total xs (fun o => n * weight o + n * success o.x o.y o.z) := by
  apply aggregate
  intro o ho
  exact lower n o.x o.y o.z (h o ho)

theorem mixtureUpper (xs : List Orbit) :
    total xs (fun o => success o.x o.y o.z + weight o) ≤
    total xs (fun o => 1 + pairs (weight o) + (pairs o.x + pairs o.y + pairs o.z)) := by
  apply aggregate
  intro o _
  exact upper o.x o.y o.z

/- Count ordered draws without replacement after each of the six relabelings.
   A row lists the multiplicities of I,X,Z,Y in the relabeled word.
   Each ordered label probability has denominator 6*n*(n-1)*totalMass. -/
def rows (n : Nat) (o : Orbit) : List (List Nat) :=
  let i := n - weight o
  let x := o.x
  let y := o.y
  let z := o.z
  [[i,x,y,z],[i,x,z,y],[i,y,x,z],[i,y,z,x],[i,z,x,y],[i,z,y,x]]

def draws (n a b : Nat) (o : Orbit) : Nat :=
  ((rows n o).map fun r =>
    r.getD a 0 * (r.getD b 0 - (if a = b then 1 else 0))).sum

/-- Target link distribution (u,1,1,1)/(u+3). Output overlap num/den. -/
def check (n u num den : Nat) (xs : List Orbit) : Bool :=
  let m := total xs (fun _ => 1)
  let p := fun j : Nat => if j = 0 then u else 1
  decide (2 ≤ n) && decide (0 < m) && decide (0 < den) &&
  xs.all (fun o => decide (weight o ≤ n)) &&
  (List.range 4).all (fun a => (List.range 4).all (fun b =>
    total xs (draws n a b) * ((u+3)*(u+3)) == 6*n*(n-1)*m*p a*p b)) &&
  (total xs (fun o => success o.x o.y o.z) * den == m * num)

def low16 : List Orbit :=
  [⟨3276,1,0,0⟩, ⟨1260,2,1,0⟩, ⟨13,6,5,5⟩, ⟨1,15,1,0⟩]
def high16 : List Orbit := [⟨6,2,0,0⟩, ⟨4,1,1,1⟩, ⟨5,0,0,0⟩]
def low3 : List Orbit := [⟨12,1,0,0⟩, ⟨1,2,1,0⟩, ⟨12,0,0,0⟩]
def high3 : List Orbit := [⟨33,1,0,0⟩, ⟨3,2,0,0⟩, ⟨2,1,1,1⟩, ⟨37,0,0,0⟩]

theorem zero16 : check 16 27 0 1 low16 = true := by decide +kernel
theorem perfect16 : check 16 27 1 1 high16 = true := by decide +kernel
theorem lower3 : check 3 12 12 25 low3 = true := by decide +kernel
theorem upper3 : check 3 12 14 25 high3 = true := by decide +kernel

end Repeater

#print axioms Repeater.lower
#print axioms Repeater.two
#print axioms Repeater.upper
#print axioms Repeater.aggregate
#print axioms Repeater.mixtureLower
#print axioms Repeater.mixtureUpper
#print axioms Repeater.zero16
#print axioms Repeater.perfect16
#print axioms Repeater.lower3
#print axioms Repeater.upper3
