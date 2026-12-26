import TwistCompatibility.Genus2.PadicGeneral.DivOrthogonal
import TwistCompatibility.Genus2.PadicGeneral.RamifiedH

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial Elliptic.Odd
open scoped Classical
local notation "SC" => Elliptic.Odd.Class
local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {d x y : ℚ_[p]}
variable {u v w : ℚ_[p][X]}

open Module

def form (e : 𝔽) : LinearMap.BilinForm 𝔽 Five where
  toFun a :=
    { toFun := pairing e a
      map_add' := by intros; rw [symm,add_pair,symm _ _ a,symm _ _ a]
      map_smul' := by
        intro c b
        rcases (show ∀ t : 𝔽, t = 0 ∨ t = 1 by decide +kernel) c with rfl|rfl
        · simp [pairing,symbol]
        rw [one_smul,RingHom.id_apply,one_smul] }
  map_add' a b := by
    apply LinearMap.ext
    intro w
    exact add_pair e a b w
  map_smul' c a := by
    apply LinearMap.ext
    intro w
    change pairing e (c • a) w = c • pairing e a w
    rcases (show ∀ t : 𝔽, t = 0 ∨ t = 1 by decide +kernel) c with rfl|rfl
    · simp [pairing,symbol]
    rw [one_smul,one_smul]

theorem perfect (e : 𝔽) : LinearMap.ker (form e) = ⊥ := by
  apply le_bot_iff.mp
  intro a ha
  rw [LinearMap.mem_ker] at ha
  change a = 0
  funext i
  have hb (b : SC) : symbol e (a i) b = 0 := by
    have he := DFunLike.congr_fun ha (fun j => if i = j then b else 0)
    change pairing e a (fun j => if i = j then b else 0) = 0 at he
    have hz (z : SC) : symbol e z 0 = 0 := by simp [symbol]
    simpa [pairing,apply_ite (symbol e _),hz] using he
  have hu := hb (1,0)
  have hv := hb (0,1)
  simp [symbol] at hu hv
  exact Prod.ext hv (by simp [hv] at hu; exact hu)

def constants : Submodule 𝔽 Five := LinearMap.range (LinearMap.const (R := 𝔽))

theorem constants_rank : finrank 𝔽 constants = 2 := by
  have hi : Function.Injective (LinearMap.const : SC →ₗ[𝔽] Five) := fun _ _ h => congrFun h 0
  rw [constants,LinearMap.finrank_range_of_inj hi]
  simp [Module.finrank_prod]

theorem disjoint_constants (r : Fin 5 → ℚ_[p]) (d : ℚ_[p]) :
    (image r d ⊓ constants) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨hx,a,rfl⟩
  have hz : ∑ _ : Fin 5, a = 0 := sum_image hx
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,twice] at hz
  rw [hz,map_zero]
  exact Submodule.zero_mem _

theorem annihilator (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    divisorSpan r d ≤ (form (bit (-1 : ZMod p))).orthogonal (image r d ⊔ constants) := by
  intro z hz
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro w hw
  obtain ⟨u,hu,_,⟨a,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
  change pairing _ (u + (fun _ => a)) z = 0
  rw [add_pair,symm,divisor_pair hp hr hd hz hu,zero_add]
  exact (sym_zero _ a (span_trace hr hd hz)).2

theorem dimension_bound (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0) :
    finrank 𝔽 (image r d) + finrank 𝔽 (divisorSpan r d) ≤ 8 := by
  have he := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := form (bit (-1 : ZMod p))) (image r d ⊔ constants)
  have hg := Submodule.finrank_sup_add_finrank_inf_eq (image r d) constants
  rw [disjoint_constants,constants_rank,finrank_bot,add_zero] at hg
  have hf : finrank 𝔽 Five = 10 := by simp [Five,Module.finrank_pi_fintype,Module.finrank_prod]
  rw [perfect,inf_bot_eq,finrank_bot,hf,hg] at he
  have hl := Submodule.finrank_mono (annihilator hp hr hd)
  have aux (x y z : ℕ) (a : x+2+z = 10+0) (b : y ≤ z) : x+y ≤ 8 := by omega
  exact aux _ _ _ he hl

/-- Four independent rational point classes suffice even for nonsplit divisors. -/
theorem full_image (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (h : 4 ≤ finrank 𝔽 (space r d)) : divisorSpan r d = image r d := by
  have hl := h.trans (Submodule.finrank_map_le project (image r d))
  have he := dimension_bound hp hr hd
  have ht := image_le hr hd
  have hm := Submodule.finrank_mono ht
  have aux (m n : ℕ) (a : 4 ≤ m) (b : m+n ≤ 8) (c : m ≤ n) : m = n := by omega
  exact (Submodule.eq_of_le_of_finrank_eq ht (aux _ _ hl he hm)).symm

theorem graph_image (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    {Δ : Local.Orbit.Mat} (he : transfer (cl d).1 (depths r) * Δ = 1) :
    divisorSpan r d = image r d :=
  full_image hp hr hd (graph_dimension hp hr hd he).ge

variable {h : ℚ_[p]}

theorem centered_split (H : Separated h) (hd : d ≠ 0) :
    (splitSpan (centered h) d).map project = Family.PadicH.image h d := by
  rw [split_image H.inj hd]
  exact centered_space _ _

theorem centered_ramified (hp : p ≠ 2) (H : Separated h) (hu : (cl h).1 = 0)
    (hd : d ≠ 0) (hv : (cl d).1 = 1) :
    (divisorSpan (centered h) d).map project = Family.PadicH.image h d := by
  rw [graph_image hp H.inj hd (inverseH hp H hu hv)]
  exact centered_space _ _

theorem centered_collision (H : Separated h) (B : Family.PadicH.Collision h d) :
    (divisorSpan (centered h) d).map project = Family.PadicH.image h d := by
  have ht : ∃ i, Family.PadicH.t d i = 0 := by
    by_cases he : Family.PadicH.t d true = 0
    · exact ⟨true,he⟩
    exact ⟨false,(Family.PadicH.opposite B true).trans (by
      rw [odd_bit he,CharTwo.add_self_eq_zero])⟩
  obtain ⟨i,hi⟩ := ht
  have he : finrank 𝔽 (space (centered h) d) = 4 := by
    rw [centered_space,Family.PadicH.exact_image B i hi]
    exact (Family.doublePair_admissible _ _).1
  rw [full_image B.odd H.inj (nonzero_norm B.unit) he.ge]
  exact centered_space _ _

end TwistCompatibility.Genus2.PadicGeneral.Mumford
