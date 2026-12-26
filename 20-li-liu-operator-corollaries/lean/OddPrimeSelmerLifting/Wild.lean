import OddPrimeSelmerLifting.Local

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

namespace Wild

/-- The unit is reduced modulo nine, the valuation modulo six.
Codes: zero, vertical, slopes zero/one/two, full, in that order.
In dimension one the vertical code denotes the entire space. -/
def phiCode (v u : ℕ) : ℕ :=
  if v = 0 then
    if u = 7 then 5 else if u = 2 ∨ u = 8 then 0 else 1
  else if v = 1 then
    if u = 2 then 2 else if u = 5 then 3 else if u = 8 then 4 else 0
  else if v = 2 then 0
  else if v = 3 then
    if u = 2 ∨ u = 4 then 0 else 1
  else if v = 4 then
    if u = 1 then 3 else if u = 4 then 4 else if u = 7 then 2 else 1
  else if u % 3 = 1 then 1 else 5

def big (v u : ℕ) : Prop := u % 3 = v % 2 + 1

def planeCode (c : ℕ) (x : Plane) : Prop :=
  if c = 0 then x = 0 else if c = 1 then x.1 = 0 else
    if c = 5 then True else ray ((c - 2 : ℕ) : F) x

def planeDual (c : ℕ) (y : Plane) : Prop :=
  if c = 0 then True else if c = 1 then y.1 = 0 else
    if c = 5 then y = 0 else ray (-((c - 2 : ℕ) : F)) y

theorem mixed_perp (c : ℕ) (y : Plane) :
    (∀ x : Plane, planeCode c x → tate 1 x y = 0) ↔ planeDual c y := by
  by_cases h : c = 0
  · simp [planeCode,planeDual,h,tate]
  by_cases v : c = 1
  · simpa [planeCode,planeDual,v] using vertical_perp 1 one_ne_zero y
  by_cases w : c = 5
  · have e : ∀ x, tate 1 x y = tate 1 y x := by intro x; unfold tate; ring
    simpa [planeCode,planeDual,w,e] using tate_perfect 1 one_ne_zero y
  simpa [planeCode,planeDual,h,v,w] using perpendicular 1 ((c-2:ℕ) : F) y

theorem small_perp (c : ℕ) (y : F) :
    (∀ x : F, (c = 0 → x = 0) → x*y = 0) ↔ (c ≠ 0 → y = 0) := by
  by_cases h : c = 0
  · simp [h]
  · constructor
    · intro z _
      simpa using z 1 (fun hn => (h hn).elim)
    · intro z x _
      rw [z h,mul_zero]

/-- A pair of point-span lower bounds certifies the exact local images.
The reverse containment uses the local Tate theorem. -/
theorem point_certificate {X Y : Type} (pair : X → Y → F)
    (A U : X → Prop) (B V : Y → Prop)
    (a : ∀ x, A x → U x) (b : ∀ y, B y → V y)
    (hab : ∀ x, (∀ y, B y → pair x y = 0) → A x)
    (hba : ∀ y, (∀ x, A x → pair x y = 0) → B y)
    (orth : ∀ x, U x → ∀ y, V y → pair x y = 0) :
    U = A ∧ V = B := by
  exact ⟨funext fun x => propext ⟨fun hx => hab x fun y hy =>
      orth x hx y (b y hy), a x⟩,
    funext fun y => propext ⟨fun hy => hba y fun x hx =>
      orth x (a x hx) y hy, b y⟩⟩

/-- Changing the unit can move the line even with the same Kodaira type,
component orders, and local image dimensions. -/
theorem type_two_moves :
    phiCode 1 2 = 2 ∧ phiCode 1 5 = 3 ∧ phiCode 1 8 = 4 ∧
    planeCode (phiCode 1 2) (1,0) ∧ ¬planeCode (phiCode 1 5) (1,0) := by
  simp [phiCode, planeCode, ray]

end Wild

end OddPrimeSelmerLifting
