import NonSplitAllGenusTwist.DyadicResidues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Lifting all four samples in every plane of a nested dyadic model. -/
namespace NonSplitAllGenusTwist.Sample
open Family
variable {g : ℕ}

def level (i : Fin g) := g - (i.val+1)
def abscissa (i : Fin g) (j : Fin 4) : ℤ := 2^(8*level i)*test j
def left (i : Fin g) := 2*i.val+1
def right (i : Fin g) := 2*i.val+2

def pattern (g : ℕ) (f : ℕ → ℕ) : Prop :=
  (∃ z : ℤ, (f 0:ℤ) = 2^(8*g)*z) ∧
    ∀ i : Fin g, ∃ a b : ℤ,
      (f (left i) : ℤ) = 2^(8*level i)*(1+512*a) ∧
      (f (right i) : ℤ) = 2^(8*level i)*(4+512*b)

theorem shape {l : ℕ} (hl : 2 ≠ l) (f : ℕ → ℕ)
    (ht : ∀ i < 2*g+1, f i ≡ template g l i 2 [MOD 2 ^ depth g 2]) :
    pattern g f := by
  have near (i : ℕ) (hi : i < 2*g+1) (k : ℕ) (hk : k ≤ 8*g+8) :
      ∃ c : ℤ, (f i:ℤ) = (template g l i 2:ℤ) + 2^k*c := by
    have h := (ht i hi).symm.of_dvd (pow_dvd_pow 2
      (show k ≤ depth g 2 by simpa [depth] using hk))
    rw [Nat.modEq_iff_dvd] at h
    obtain ⟨c,hc⟩ := h
    push_cast at hc
    exact ⟨c,by linear_combination hc⟩
  constructor
  · obtain ⟨z,h⟩ := near 0 (by omega) (8*g) (by omega)
    exact ⟨z,by simpa [template,hl] using h⟩
  intro i
  have k : 8*level i+9 ≤ 8*g+8 := by unfold level; omega
  obtain ⟨a,ha⟩ := near (left i) (by unfold left; omega) _ k
  obtain ⟨b,hb⟩ := near (right i) (by unfold right; omega) _ k
  have lo : Odd (left i) := ⟨i.val,rfl⟩
  have ro : ¬ Odd (right i) := by rw [Nat.odd_iff]; unfold right; omega
  have dn : (left i+1)/2 = i.val+1 := by unfold left; omega
  have en : (right i+1)/2 = i.val+1 := by unfold right; omega
  have ln : left i ≠ 0 := by unfold left; omega
  have rn : right i ≠ 0 := by unfold right; omega
  simp only [template,hl,ite_false,ln,rn,ite_true,lo,ro,dn,en,show g-(i.val+1) = level i by rfl] at ha hb
  push_cast at ha hb
  exact ⟨a,b,by rw [ha,pow_add]; ring,by rw [hb,pow_add]; ring⟩

theorem gap {a b : ℕ} (h : a < b) (x : ℤ) : ∃ z : ℤ, 2^(8*b)*x = 2^(8*a)*(256*z) := by
  refine ⟨2^(8*b-(8*a+8))*x,?_⟩
  conv => lhs; rw [show 8*b = 8*a+8 + (8*b-(8*a+8)) by omega, pow_add,pow_add]
  ring

def formL (i k : Fin g) (j : Fin 4) : ℤ :=
  if k < i then u j else if k = i then v j else 5

def formR (i k : Fin g) (j : Fin 4) : ℤ :=
  if k < i then u j else if k = i then w j else 5

def factor (f : ℕ → ℕ) (i : Fin g) (j : Fin 4) (s : ℕ) : ℤ :=
  3*(abscissa i j-f s)

theorem base (f : ℕ → ℕ) (h : pattern g f) (i : Fin g) (j : Fin 4) :
    represents (factor f i j 0) (u j) := by
  obtain ⟨z,hz⟩ := h.1
  obtain ⟨r,hr⟩ := gap (show level i < g by unfold level; omega) z
  rw [factor,abscissa,hz,hr]
  convert scale (inner j (-r)) (level i) using 1
  ring

theorem columns (f : ℕ → ℕ) (h : pattern g f) (i k : Fin g) (j : Fin 4) :
    represents (factor f i j (left k)) (formL i k j) ∧
    represents (factor f i j (right k)) (formR i k j) := by
  obtain ⟨a,b,ha,hb⟩ := h.2 k
  simp only [factor,abscissa,ha,hb,formL,formR]
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hh : level i < level k := by unfold level; omega
    obtain ⟨r,hr⟩ := gap hh (1+512*a)
    obtain ⟨s,hs⟩ := gap hh (4+512*b)
    simp only [hki,ite_true,hr,hs]
    constructor
    · convert scale (inner j (-r)) (level i) using 1
      ring
    convert scale (inner j (-s)) (level i) using 1
    ring
  · simp only [lt_self_iff_false,ite_false,ite_true]
    constructor
    · convert scale (first j (-a)) (level k) using 1
      ring
    convert scale (second j (-b)) (level k) using 1
    ring
  obtain ⟨s,hs⟩ := gap (show level k < level i by unfold level; omega) (test j)
  simp only [not_lt.mpr hik.le,Ne.symm hik.ne,ite_false,hs]
  constructor
  · convert scale (outer (s-2*a)).1 (level k) using 1
    ring
  convert scale (outer (s-2*b)).2 (level k) using 1
  ring

end NonSplitAllGenusTwist.Sample
