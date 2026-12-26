import TwistCompatibility.Genus2.PadicGeneral.DivClass

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Tree
open PadicGeneral PadicGeneral.Mumford Elliptic.Odd Module
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x : ℚ_[p]}

def far (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) (j : Fin 5) := cl d + cl (r 0 - r j)
def back (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) := far r d 2 + far r d 3 + far r d 4

/-- Below the first split, the three exterior coordinates are constant. -/
theorem disk_factors (hp : p ≠ 2)
    (h : ∀ j : Fin 5, 2 ≤ j.val → ‖x-r 0‖ < ‖r 0-r j‖)
    (a b : Elliptic.Odd.Class) (ht : a+b = back r d)
    (ha : x ≠ r 0 → a = cl d + cl (x-r 0)) (hb : x ≠ r 1 → b = cl d + cl (x-r 1)) :
    Factors r d x ![a,b,far r d 2,far r d 3,far r d 4] := by
  constructor
  · simp [Fin.sum_univ_succ,← add_assoc,ht]
    unfold back
    ext <;> simp <;> grind
  have hg (j : Fin 5) (hj : 2 ≤ j.val) : far r d j = cl d + cl (x-r j) := by
    have he := dominates hp (x := r 0-r j) (y := r 0-x) (by rw [norm_sub_rev (r 0) x]; exact h j hj)
    rw [show r 0-r j-(r 0-x) = x-r j by ring] at he
    rw [far,he]
  intro i hi
  fin_cases i
  · exact ha hi
  · exact hb hi
  · exact hg 2 (by decide)
  · exact hg 3 (by decide)
  exact hg 4 (by decide)

theorem pair_right (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : ∀ j : Fin 5, 2 ≤ j.val → ‖r 0-r 1‖ < ‖r 0-r j‖) :
    let a := cl d + cl (r 1-r 0)
    ![a,a+back r d,far r d 2,far r d 3,far r d 4] ∈ image r d := by
  let a := cl d + cl (r 1-r 0)
  have ht := disk_factors hp (x := r 1) (r := r) (d := d)
    (fun j hj => by rw [norm_sub_rev]; exact h j hj)
    a (a+back r d) (by rw [← add_assoc,twice,zero_add]) (fun _ => rfl) (fun he => (he rfl).elim)
  have hv := root_mem hr hd 1
  rw [← unique hr ht] at hv
  exact hv

theorem pair_root (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : ∀ j : Fin 5, 2 ≤ j.val → ‖r 0-r 1‖ < ‖r 0-r j‖) :
    ∃ a b : Elliptic.Odd.Class, a+b = back r d ∧
      ![a,b,far r d 2,far r d 3,far r d 4] ∈ image r d :=
  ⟨_,_,by rw [← add_assoc,twice,zero_add],pair_right hp hr hd h⟩

end TwistCompatibility.Genus2.MumfordV6.Tree
