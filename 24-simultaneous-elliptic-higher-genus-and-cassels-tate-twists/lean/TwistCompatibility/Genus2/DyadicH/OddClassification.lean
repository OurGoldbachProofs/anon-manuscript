import TwistCompatibility.Genus2.DyadicH.OddRank
import TwistCompatibility.Genus2.DyadicH.OddLift

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.OddDisk
open Elliptic.DyadicPadic
open PadicGeneral (Separated centered)
open Family (Admissible)
open Module
local notation "𝔽" => ZMod 2
local notation "R" => ZMod 8
variable {h d : ℚ_[2]} {n : ℕ} {k : Fin 7} {u : ℤ_[2]}

theorem shift_four {l : ℕ} (hl : 2 ≤ l) (v : ℤ_[2]) :
    FourDivides (shift l v - 1) := by
  refine ⟨2^(l-2)*v,?_⟩
  rw [shift,add_sub_cancel_left,PadicInt.coe_mul,PadicInt.coe_pow,
    show ((2:ℤ_[2]):ℚ_[2]) = 2 from rfl,← mul_assoc,show (4:ℚ_[2]) = 2^2 by ring,
    ← pow_add,Nat.add_sub_of_le hl]

theorem table_le (hn : Fits (k.val+2) n) (hu : (red u).val%2 = 1)
    (s : Separated (shift (k.val+2+2*n) u)) (d : ℚ_[2]) :
    table k (red u) (cl2 d) ≤ image (centered (shift (k.val+2+2*n) u)) d := by
  let D := cl2 d
  let t := k.val+2
  have ht : 2 ≤ t := Nat.le_add_left _ _
  let I := image (centered (shift (t+2*n) u)) d
  have hr (i : Fin 4) : roots t (red u) D i ∈ I := roots_mem ht hn hu s d i
  have hf : distant D ∈ I := Submodule.subset_span (rows_iff.mpr
    ⟨_,distant_factors (shift_four (by omega : 2 ≤ t+2*n) u) d⟩)
  obtain ⟨hw,hm,hne,hb,hz,hy⟩ := sample_spec k (red u) D hu
  have hp : primary t (red u) D ∈ I := local_member ht hm hn hb hu hw hne _ hz
  have hs (h' : special t D) : secondary t (red u) D ∈ I := by
    obtain ⟨ha,he⟩ := hy h'
    exact local_member ht (by omega : 2 ≤ t+2) hn (by omega) hu ha (by omega) false he
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change basis t (red u) D i ∈ I
  fin_cases i
  · exact hr 0
  · simp [basis]
    split
    · exact hf
    exact hr 1
  · simp [basis]
    split
    · exact hf
    exact hr 2
  · exact hr 3
  · simp [basis]
    split
    · exact hs ‹_›
    exact hf
  exact hp

/-- Seven depths (including the two tail parities), four odd digits and all
eight leading square classes. -/
theorem exact_image (hn : Fits (k.val+2) n) (hu : (red u).val%2 = 1)
    (s : Separated (shift (k.val+2+2*n) u)) (hd : d ≠ 0) :
    image (centered (shift (k.val+2+2*n) u)) d = table k (red u) (cl2 d) := by
  have ht := table_le hn hu s d
  refine (Submodule.eq_of_le_of_finrank_eq ht (le_antisymm (Submodule.finrank_mono ht) ?_)).symm
  rw [table_dimension _ _ _ hu]
  exact rank_at_most_six s.inj hd

theorem classification (s : Separated h) (hv : FourDivides (h-1)) (hd : d ≠ 0) :
    ∃ (k : Fin 7) (n : ℕ) (u : ℤ_[2]), Fits (k.val+2) n ∧ (red u).val%2 = 1 ∧
      h = shift (k.val+2+2*n) u ∧ image (centered h) d = table k (red u) (cl2 d) := by
  obtain ⟨l,v,hl,hu,rfl⟩ := split_depth s hv
  obtain ⟨k,n,rfl,hn⟩ := compress hl
  exact ⟨k,n,v,hn,hu,rfl,exact_image hn hu s hd⟩

theorem dimension (s : Separated h) (hv : FourDivides (h-1)) (hd : d ≠ 0) :
    finrank 𝔽 (image (centered h) d) = 6 := by
  obtain ⟨k,n,v,_,hu,_,he⟩ := classification s hv hd
  rw [he,table_dimension _ _ _ hu]

theorem lagrangian (s : Separated h) (hv : FourDivides (h-1)) (hd : d ≠ 0) :
    image (centered h) d = polar (image (centered h) d) :=
  (lagrangian_iff s.inj hd).mpr (dimension s hv hd)

theorem obstruction (D : Cl2) (v : R) (hv : v.val%2 = 1) :
    pairing (mirror (roots 2 v D 0)) (roots 2 v D 3) = 1 := by
  simp only [pairing,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  revert D v
  decide +kernel

theorem fails_at_five (s : Separated (shift 2 u)) (hu : (red u).val%2 = 1) (hd : d ≠ 0) :
    ¬Admissible (space (centered (shift 2 u)) d) := by
  intro ha
  have hr (i : Fin 4) : roots 2 (red u) (cl2 d) i ∈ image (centered (shift 2 u)) d :=
    roots_mem (k := 2) (n := 0) le_rfl (Or.inl rfl) hu s d i
  obtain ⟨v,hv,he⟩ := ha.stable _ ⟨_,hr 0,rfl⟩
  rw [← mirror_project (trace_zero (hr 0))] at he
  have hz := project_injective (trace_zero hv) (mirror_trace (trace_zero (hr 0))) he
  have hp := image_orthogonal s.inj hd hv (hr 3)
  rw [hz,obstruction _ _ hu] at hp
  exact one_ne_zero hp

theorem admissible_iff (s : Separated h) (hv : FourDivides (h-1)) (hd : d ≠ 0) :
    Admissible (space (centered h) d) ↔ IsSquare h := by
  constructor
  · intro ha
    obtain ⟨l,v,hl,hu,rfl⟩ := split_depth s hv
    rcases hl.eq_or_lt with rfl|h'
    · exact False.elim (fails_at_five s hu hd ha)
    rw [square_iff s.nz,shifted (by omega : 0 < l)]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ l by omega)
    rw [pow_add,show (2:R)^3 = 0 by decide,zero_mul,zero_mul,add_zero]
    rfl
  intro hs
  exact ⟨by rw [projection_dimension,dimension s hv hd],stable s hs d⟩

end TwistCompatibility.Genus2.DyadicH.OddDisk
