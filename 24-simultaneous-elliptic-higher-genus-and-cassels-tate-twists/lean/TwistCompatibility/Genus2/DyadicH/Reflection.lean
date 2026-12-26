import TwistCompatibility.Genus2.DyadicH.EvenClassification
import TwistCompatibility.Genus2.DyadicH.OddClassification

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH
open Elliptic.DyadicPadic
open PadicGeneral (Separated centered)
open Family (Admissible)
open Module
local notation "𝔽" => ZMod 2
local notation "R" => ZMod 8
variable {h d x : ℚ_[2]} {z : Five}

def reflect : Five ≃ₗ[𝔽] Five where
  toFun v := ![v 4,v 1,v 2,v 3,v 0]
  invFun v := ![v 4,v 1,v 2,v 3,v 0]
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl
  left_inv _ := by funext i; fin_cases i <;> rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem reflect_twice (v : Five) : reflect (reflect v) = v := reflect.left_inv v

theorem reflect_factors (hz : Factors (centered h) d x z) :
    Factors (centered (-h)) d x (reflect z) := by
  constructor
  · have ht := hz.1
    rw [← OddDisk.trace_eq] at ht ⊢
    simp [reflect,OddDisk.trace] at ht ⊢
    exact Eq.trans (by abel) ht
  have he := hz.2
  intro i
  simp [centered,Fin.forall_fin_succ] at he
  fin_cases i <;> simp [reflect,centered] <;> exact (by tauto)

theorem reflect_image (h d : ℚ_[2]) :
    image (centered (-h)) d = (image (centered h) d).map reflect.toLinearMap := by
  rw [image,image,Submodule.map_span]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha⟩ := rows_iff.mp hv
    have ht := reflect_factors ha
    rw [neg_neg] at ht
    exact ⟨_,rows_iff.mpr ⟨_,ht⟩,reflect_twice _⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨a,ha⟩ := rows_iff.mp hw
  exact rows_iff.mpr ⟨_,reflect_factors ha⟩

theorem reflect_dimension (h d : ℚ_[2]) :
    finrank 𝔽 (image (centered (-h)) d) = finrank 𝔽 (image (centered h) d) := by
  rw [reflect_image,LinearEquiv.finrank_map_eq]

theorem reflect_separated (s : Separated h) : Separated (-h) :=
  ⟨neg_ne_zero.mpr s.nz,fun e => s.right (neg_injective e),
    fun e => s.left (by rw [← e,neg_neg])⟩

theorem obstruction_low (D A B H : Cl2) :
    let v := OddDisk.torsion D A B H
    pairing (mirror (v 0)) (v 2) + pairing (mirror (v 1)) (v 2) = H.2.1 := by
  simp [pairing,mirror,OddDisk.torsion,Fin.sum_univ_succ,hilbert2,negClass,twoClass]
  grind

theorem low_zero (s : Separated h) (hd : d ≠ 0) (ha : Admissible (space (centered h) d)) :
    (cl2 h).2.1 = 0 := by
  let v := OddDisk.torsion (cl2 d) (cl2 (h-1)) (cl2 (1+h)) (cl2 h)
  have hm (i : Fin 4) : v i ∈ image (centered h) d :=
    Submodule.subset_span (rows_iff.mpr ⟨_,OddDisk.torsion_factors s d i⟩)
  exact (obstruction_low _ _ _ _).symm.trans (by
    rw [stable_pair s hd ha (hm 0) (hm 2),stable_pair s hd ha (hm 1) (hm 2),zero_add])

theorem four_of_red {u : ℤ_[2]} (hu : red u = 0 ∨ red u = 4) :
    FourDivides (u : ℚ_[2]) := by
  have h0 (v : ℤ_[2]) (hv : red v = 0) : (4 : ℤ_[2]) ∣ v := by
    rw [red,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at hv
    exact dvd_trans (show (4 : ℤ_[2]) ∣ (↑(2:ℕ):ℤ_[2])^3 from ⟨2,by norm_num⟩) hv
  obtain ⟨v,hv⟩ : (4 : ℤ_[2]) ∣ u := by
    rcases hu with hu|hu
    · exact h0 _ hu
    have hd := h0 (u-4) (by rw [map_sub,map_ofNat,hu,sub_self])
    exact (dvd_sub_left (dvd_refl _)).mp hd
  exact ⟨v,by rw [hv,PadicInt.coe_mul]; rfl⟩

end TwistCompatibility.Genus2.DyadicH
