import TwistCompatibility.Genus2.Local.StarUnit

noncomputable section
namespace TwistCompatibility.Genus2.Local.Star

open Module LinearMap Family
local notation "𝔹" => ZMod 2

/-- The pair equations before quotienting the coefficients. -/
def conditions (I : Pairs) (d δ : Bits) (z : 𝔹) (x : Bits) (u : V) : Prop :=
  ∀ i ∈ I, (δ i + z = 0 → weil (b i) u = 0) ∧
    (δ i + z = 1 → x i = d i * weil (b i) u)

theorem nonsplit_iff (a z : 𝔹) : a + z = 1 ↔ a ≠ z := by
  rcases binary_cases a with rfl|rfl <;> rcases binary_cases z with rfl|rfl <;> decide

theorem unit_equations (I : Pairs) (d δ : Bits) (z : 𝔹) (hd : d ∈ supported I)
    (v u : V) : (v,u) ∈ unitL d I δ z ↔
      ∃ x ∈ supported I, combine x = v ∧ conditions I d δ z x u := by
  simp only [unitL,mem_unitSpace,perp_iff,conditions,CharTwo.add_eq_zero,nonsplit_iff]
  constructor
  · rintro ⟨⟨s,hs,he⟩,hy⟩
    refine ⟨s + (fun i => d i * weil (b i) u),?_,?_,?_⟩
    · intro i hi
      rw [Pi.add_apply,hs i (fun h => hi (Finset.mem_filter.mp h).1)]
      simp [hd i hi]
    · rw [map_add,← N_combine,he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · intro i hi
      refine ⟨fun hz => hy i (Finset.mem_filter.mpr ⟨hi,hz⟩),fun hz => ?_⟩
      rw [Pi.add_apply,hs i (fun h => hz (Finset.mem_filter.mp h).2),zero_add]
  · rintro ⟨x,hx,rfl,h⟩
    constructor
    · refine ⟨x + (fun i => d i * weil (b i) u),?_,?_⟩
      · intro i hi
        rw [Pi.add_apply]
        by_cases hi' : i ∈ I
        · exact CharTwo.add_eq_zero.mpr ((h i hi').2
            (fun he => hi (Finset.mem_filter.mpr ⟨hi',he⟩)))
        · simp [hx i hi',hd i hi']
      · rw [map_add,← N_combine]
    · exact fun i hi => (h i (Finset.mem_filter.mp hi).1).1 (Finset.mem_filter.mp hi).2

theorem few_pairs (I : Pairs) (d δ : Bits) (z : 𝔹) (hd : d ∈ supported I)
    (hc : I.card ≤ 2) (x : Bits) (hx : x ∈ supported I) (u : V) :
    (combine x,u) ∈ unitL d I δ z ↔ conditions I d δ z x u := by
  rw [unit_equations I d δ z hd]
  constructor
  · rintro ⟨s,hs,he,h⟩
    rwa [unique_coeffs (by omega) hs hx he] at h
  · exact fun h => ⟨x,hx,rfl,h⟩

theorem no_pair (d δ : Bits) (z : 𝔹) (hd : d ∈ supported ∅) :
    unitL d ∅ δ z = (⊥ : Submodule 𝔹 V).prod ⊤ := by
  ext x
  have hn := N_vanishes hd (u := x.2) (by simp [empty_span])
  simp [unitL,mem_unitSpace,hn,splitSet,empty_span]

theorem three_split (d δ : Bits) (z : 𝔹) (h : ∀ i, δ i = δ 0)
    (hz : δ 0 + z = 0) (v u : V) :
    (v,u) ∈ unitL d Finset.univ δ z ↔
      v ∈ pairSpan Finset.univ ∧ ∀ i, weil (b i) u = 0 := by
  have hd : d ∈ supported Finset.univ := fun i hi => (hi (Finset.mem_univ i)).elim
  rw [unitL,uniform_split _ _ h,ite_eq_left (CharTwo.add_eq_zero.mp hz),mem_unitSpace]
  simp only [perp_iff,Finset.mem_univ,forall_true_left]
  constructor <;> rintro ⟨hv,hu⟩ <;>
    have hn := N_vanishes hd ((perp_iff _ _).mpr (fun i _ => hu i)) <;>
    exact ⟨by simpa [hn] using hv,hu⟩

theorem three_nonsplit (d δ : Bits) (z : 𝔹) (h : ∀ i, δ i = δ 0)
    (hz : δ 0 + z = 1) (v u : V) :
    (v,u) ∈ unitL d Finset.univ δ z ↔ v = ∑ i, (d i * weil (b i) u) • b i := by
  rw [unitL,uniform_split _ _ h,ite_eq_right ((nonsplit_iff _ _).mp hz),mem_unitSpace]
  simp [empty_span,CharTwo.add_eq_zero,N_apply]

theorem three_quotient (x y : Bits) :
    combine x = combine y ↔ ∃ t : 𝔹, ∀ i, x i = y i + t := by
  rw [← sub_eq_zero,← map_sub,combine_kernel]
  constructor
  · exact fun h => ⟨(x-y) 2,fun i => by rw [add_comm]; exact sub_eq_iff_eq_add.mp (h i)⟩
  · rintro ⟨t,ht⟩ i
    simp [ht]

/-- The parity vector attached to a list of positive pair depths. -/
def depthBits (I : Pairs) (n : Fin 3 → ℕ) : Bits :=
  fun i => if i ∈ I then (n i : 𝔹) else 0

theorem supported_depth (I : Pairs) (n : Fin 3 → ℕ) : depthBits I n ∈ supported I :=
  fun _ hi => ite_eq_right hi

theorem depth_formula (I : Pairs) (n : Fin 3 → ℕ) (x : V) :
    N (depthBits I n) x = ∑ i ∈ I, ((n i : 𝔹) * weil (b i) x) • b i := by
  rw [N_apply,← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ I)
    (by intro i _ hi; by_contra h; simp [depthBits,h] at hi)]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_congr rfl (fun i hi => by simp [depthBits,hi])

end TwistCompatibility.Genus2.Local.Star
