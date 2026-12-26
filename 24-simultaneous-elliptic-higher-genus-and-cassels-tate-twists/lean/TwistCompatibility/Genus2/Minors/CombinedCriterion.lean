import TwistCompatibility.Genus2.Minors.CombinedProjection
import TwistCompatibility.Genus2.Local.StarUnit

noncomputable section
namespace TwistCompatibility.Genus2.Minors.Combined
open Module Submodule LinearMap Greedy TwistCompatibility.Genus2.Dyadic Dyadic.Factors
open scoped Matrix
local notation "𝔹" => ZMod 2
variable {V ι : Type} [AddCommGroup V] [Module 𝔹 V] [FiniteDimensional 𝔹 V] [Fintype ι]

namespace Input
variable (D : Input V ι)

def m₀ := finrank 𝔹 (domain D.W)

def horizontal : Matrix (Sites D.r) (Fin D.m₀) 𝔹 :=
  (Minors.exact_minimum (RingHom.id 𝔹) D.c D.hr D.W D.selfDual).choose

def vertical : Matrix (Sites D.r) (Fin D.m₀) 𝔹 :=
  (Minors.exact_minimum (RingHom.id 𝔹) D.c D.hr D.W D.selfDual).choose_spec.choose

def background := D.horizontalᵀ * D.vertical

def blocks (i : Fin D.k) := components D.horizontal i

def order := (universal D.background D.blocks).rank

def minCost := D.c + D.m₀ - D.order

theorem lifts : Lifts D.W D.horizontal D.vertical :=
  (Minors.exact_minimum (RingHom.id 𝔹) D.c D.hr D.W D.selfDual).choose_spec.choose_spec.1

theorem background_symm : D.backgroundᵀ = D.background := D.selfDual.symmetry D.lifts

theorem greatest : IsGreatest (orders D.background D.blocks) D.order :=
  (Minors.exact_minimum (RingHom.id 𝔹) D.c D.hr D.W D.selfDual).choose_spec.choose_spec.2.1

theorem binary_minimum : IsLeast (Set.range D.cost) D.minCost := by
  rw [show D.cost = _ from funext D.reduced_cost]
  exact (Minors.exact_minimum (RingHom.id 𝔹) D.c D.hr D.W D.selfDual).choose_spec.choose_spec.2.2.1

/-- The same integer is least on the original conditions and on every
extension of the remaining low-rank pencil. The rank is the largest
number of original principal indices. -/
theorem combined_minimum {L : Type} [Field L] [CharP L 2] (f : 𝔹 →+* L) :
    IsGreatest (orders D.background D.blocks) D.order ∧
    IsLeast (Set.range D.cost) D.minCost ∧
    IsLeast (Set.range fun z => D.c +
      finrank L (extendedSpace f D.W ⊓ pencil D.r z : Submodule L _)) D.minCost := by
  have h := (descent (r := D.r) f D.c D.hr D.selfDual D.lifts).2
  rw [Fintype.card_fin,extension_span f D.selfDual D.lifts] at h
  exact ⟨D.greatest,D.binary_minimum,h⟩

theorem finite_formula :
    sInf (Set.range D.cost) = D.c + D.m₀ - sSup (orders D.background D.blocks) ∧
    sInf (Set.range D.cost) + D.order = D.c + D.m₀ := by
  have h := (universal D.background D.blocks).rank_le_card_width
  rw [Fintype.card_fin] at h
  rw [D.binary_minimum.csInf_eq,D.greatest.csSup_eq,minCost]
  exact ⟨rfl,Nat.sub_add_cancel (h.trans (Nat.le_add_left _ _))⟩

theorem cost_from_border (I : Finset (Fin D.k)) :
    D.cost I = D.c + nullity (border D.background D.blocks I) := by
  rw [D.reduced_cost,coordinates D.selfDual D.lifts _ (extract_injective I),extract_mul]
  rfl

/-- The zero test does not require a quadratic refinement. -/
theorem reaches_zero : (∃ I, D.cost I = 0) ↔ D.minCost = 0 := by
  simp_rw [D.cost_from_border]
  simpa only [Fintype.card_fin,minCost,order] using reach_zero (r := D.r) D.c D.hr D.background D.background_symm D.blocks

/-- If there are no fixed odd places the binary score is precisely the
minimum defined using all Boolean choices in the dyadic construction. -/
theorem all_free [IsEmpty ι] :
    minimum D.R D.π D.ρ D.Q D.P = D.minCost := by
  have h : Set.range (fun z => D.physical (selected D.P z)) = Set.range D.cost := by
    ext n
    constructor
    · rintro ⟨z,rfl⟩
      let I := Finset.univ.filter fun i => z (.inr i)
      have he : D.points I = z := by
        funext i
        rcases i with i|i
        · exact isEmptyElim i
        · simp [points,I]
      exact ⟨I,by rw [cost,he]⟩
    · rintro ⟨I,rfl⟩
      exact ⟨D.points I,rfl⟩
  change sInf (Set.range (fun z => D.physical (selected D.P z))) = _
  rw [h,D.binary_minimum.csInf_eq]

/-- A fixed bit at a rank-zero place represents both local choices. -/
theorem ignore_zero (z w : ι ⊕ Fin D.k → Bool) (h : ∀ i, (D.P i).rank ≠ 0 → z i = w i) :
    D.physical (selected D.P z) = D.physical (selected D.P w) := by
  apply congrArg D.physical
  funext i
  unfold selected
  by_cases hi : (D.P i).rank = 0
  · rw [← rank_zero _ hi,← rank_zero _ hi]
  rw [h _ hi]

/-- Restrict only the high-rank bits. Rank-zero bits in the fixed list
may be changed without modifying the set of scores. -/
theorem fixed_minimum (high : ∀ i, (D.P (.inl i)).rank = 0 ∨ 3 ≤ (D.P (.inl i)).rank) :
    IsLeast {n | ∃ z, (∀ i, 3 ≤ (D.P (.inl i)).rank → z (.inl i) = D.fixed i) ∧
      D.physical (selected D.P z) = n} D.minCost := by
  obtain ⟨⟨I,hI⟩,hl⟩ := D.binary_minimum
  refine ⟨⟨D.points I,fun _ _ => rfl,hI⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let J := Finset.univ.filter fun i => z (.inr i)
  have e : D.physical (selected D.P z) = D.cost J := by
    apply D.ignore_zero
    rintro (i|i) hi
    · exact hz i ((high i).resolve_left hi)
    · simp [J,points]
  rw [e]
  exact hl (Set.mem_range_self J)

end Input

/-- Only the one-dimensional test uses this additional hypothesis. -/
structure Data (V ι : Type) [AddCommGroup V] [Module 𝔹 V] [FiniteDimensional 𝔹 V] [Fintype ι]
    extends Input V ι where
  hd : ∀ j, toInput.background j j = 0

namespace Data
def ofQuadratic (D : Input V ι)
    (h : ∀ x, D.loc x ∈ D.plane.orthogonal D.forced →
      (D.ζ (D.loc x)).1 ⬝ᵥ (D.ζ (D.loc x)).2 = 0) : Data V ι where
  toInput := D
  hd := by
    apply D.lifts.alternating
    rintro u v ⟨z,⟨⟨x,rfl⟩,hk⟩,e⟩
    simpa only [e] using h x hk

def ofPolar (D : Input V ι) (q : Ambient V (ι ⊕ Fin D.k) → 𝔹)
    (polar : ∀ x y, q (x + y) = q x + q y + D.plane x y)
    (global : ∀ x, q (D.loc x) = 0)
    (left : ∀ x ∈ localSpace D.R D.Q (selected D.P (D.points ∅)), q x = 0)
    (right : ∀ x ∈ localSpace D.R D.Q (selected D.P (D.points Finset.univ)), q x = 0) : Data V ι :=
  ofQuadratic D fun x hx => (D.reduced_quadratic q polar left right _ hx).symm.trans (global x)

variable (D : Data V ι)

def branch : Branch 𝔹 where
  dim := D.m₀
  sites := D.k
  c := D.c
  r := D.r
  hr := D.hr
  A := D.background
  ha := D.background_symm
  hd := D.hd
  P := D.blocks

def value (I : Finset (Fin D.k)) := D.cost I

def μ := D.minCost

theorem value_eq (I : Finset (Fin D.k)) :
    D.value I = D.branch.value I := D.cost_from_border I

theorem minimum : IsLeast (Set.range D.value) D.μ := D.binary_minimum

end Data

variable {β : Type} (D : β → Data V ι)

/-- A branch index may include the sign, the dyadic class and any
collection of previously fixed high-rank endpoints. -/
theorem zero_iff :
    (∃ b I, (D b).value I = 0) ↔ ∃ b, (D b).μ = 0 := by
  simp_rw [Data.value_eq]
  exact Branch.zero_iff (fun b => (D b).branch)

theorem one_iff :
    (∃ b I, (D b).value I = 1) ↔
      (∃ b, (D b).μ = 1) ∨ (∃ b, (D b).μ = 0 ∧ ∃ i, (D b).r i = 1) := by
  simp_rw [Data.value_eq]
  exact Branch.one_iff (fun b => (D b).branch)

theorem all_branches [Nonempty β] :
    IsLeast {n | ∃ b I, (D b).value I = n} (sInf (Set.range fun b => (D b).μ)) := by
  constructor
  · obtain ⟨b,hb⟩ := Nat.sInf_mem (Set.range_nonempty (fun b => (D b).μ))
    obtain ⟨I,hI⟩ := (D b).minimum.1
    exact ⟨b,I,hI.trans hb⟩
  · rintro _ ⟨b,I,rfl⟩
    exact (Nat.sInf_le (Set.mem_range_self b)).trans ((D b).minimum.2 (Set.mem_range_self I))

namespace TwoPairs
open TwistCompatibility.Genus2.Local.Star
local notation "U" => Family.V

/-- A rank-two example using the two-pair unit planes and the virtual
dyadic factors. Its principal order differs from its minimum. -/
def I : Pairs := {0,1}

def endpoints : Greedy.Pair (oddForm 0) where
  L b := unitL 0 I 0 (if b then 1 else 0)
  isotropic b := le_of_eq (unit_lagrangian _ _ _).symm
  half b := by rw [unitL,unit_dimension,finrank_prod,dim_V]

theorem endpoints_rank : endpoints.rank = 2 := by
  rw [Pair.rank,show endpoints.L false = unitL 0 I 0 0 from rfl,unitL,unit_dimension]
  exact unit_rank I 0 0 (fun _ _ => rfl) (Submodule.zero_mem _)
    |>.trans (by decide)

theorem real_plane : weil.orthogonal (pairSpan I) = pairSpan I := by
  apply (Submodule.eq_of_le_of_finrank_eq (pairSpan_isotropic I) _).symm
  have h := dimensionPerp weil_nondegenerate (pairSpan I)
  rw [dim_V,dim_pairSpan,show min I.card 2 = 2 by decide] at h
  rw [dim_pairSpan,show min I.card 2 = 2 by decide]
  omega

abbrev Places := Empty ⊕ Fin 1

def rho : Support U Places →ₗ[𝔹] Triple U :=
  (LinearMap.fst _ _ _).prod ((0 : Support U Places →ₗ[𝔹] U).prod
    ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)))

def piOdd (i : Places) : Support U Places →ₗ[𝔹] U × U :=
  ((LinearMap.proj i).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))).prod 0

def model : Input U Empty where
  g := 2
  dim := dim_V
  k := 1
  B := weil
  nd := weil_nondegenerate
  alt := weil_alt
  G _ := oddForm 0
  ndG _ := odd_nondegenerate _
  sym _ := ⟨odd_symm _⟩
  R := pairSpan I
  realPlane := real_plane
  Q := virtual (pairSpan I)
  valid := virtual_valid real_plane.symm
  P _ := endpoints
  fixed := Empty.elim
  hr _ := Or.inr endpoints_rank
  ρ := rho
  π := piOdd
  inject := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Ambient U Places => z.1) h) (Prod.ext (congrArg (fun x => x.2.1.2.2) h)
      (funext fun i => congrArg (fun x => (x.2.2 i).1) h))
  recip x y := by
    simp [rho,piOdd,oddForm_apply,pairing_apply,CharTwo.add_self_eq_zero]

theorem horizontal (x : Support U Places) (hx : model.loc x ∈ model.plane.orthogonal model.forced) :
    (model.ζ (model.loc x)).2 = 0 := by
  have hp := ((model.perp_iff _).mp hx).2.2.2
  ext ⟨i,j⟩
  apply congrFun ((model.chart i).horizontal _ (hp i) |>.mpr _) j
  have e : (x.2.2 (.inr i),0) ∈ (oddForm 0).orthogonal endpoints.common := hp i
  rw [common_perp endpoints (odd_nondegenerate 0) ⟨odd_symm 0⟩] at e
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp e
  have h₁ : b.1 = 0 := by
    change b ∈ unitSpace 0 (splitSet I 0 1) at hb
    rw [mem_unitSpace,uniform_split _ _ (fun _ => rfl)] at hb
    simpa [empty_span,N_apply] using hb.1
  have h₂ := congrArg Prod.fst he
  rw [Prod.fst_add,h₁,add_zero] at h₂
  change (x.2.2 (.inr i),0) ∈ unitSpace 0 (splitSet I 0 0)
  have h₃ := (mem_unitSpace 0 (splitSet I 0 0) a).mp ha
  rw [mem_unitSpace]
  simpa [N_apply,h₂] using h₃.1

def data : Data U Empty := Data.ofQuadratic model fun x hx => by
  rw [horizontal x hx,dotProduct_zero]

theorem horizontal_dimension : model.m₀ = 2 := by
  have h : domain model.W = ⊤ := by
    apply top_unique
    intro u _
    refine ⟨(u,0),(model.selfDual u 0).mpr ?_,rfl⟩
    rintro a b ⟨x,⟨⟨z,rfl⟩,hz⟩,e⟩
    have hb := horizontal z hz
    rw [e] at hb
    rw [← show (a,b).2 = b from rfl,hb,dotProduct_zero,zero_dotProduct,zero_add]
  rw [Input.m₀,h,finrank_top,finrank_pi,Fintype.card_sigma]
  change ∑ _ : Fin 1, Fintype.card (Fin endpoints.rank) = 2
  simp [endpoints_rank]

theorem constant : model.c = 6 := by
  have unit (i : Places) (x : Support U Places) :
      piOdd i x ∈ model.common i ↔ x.2.2 i = 0 := by
    cases i with
    | inl i => exact isEmptyElim i
    | inr i =>
      change (x.2.2 (.inr i),0) ∈ unitL 0 I 0 0 ⊓ unitL 0 I 0 1 ↔ _
      rw [unit_intersection _ _ _ (fun _ _ => rfl) (Submodule.zero_mem _)]
      simp [fixedUnits]
  have image := virtual_projection (pairSpan I) piOdd rho model.common unit (fun _ _ => rfl)
  rw [Input.c]
  change overlap (subspaceEquiv.symm ((solution (signPlane (pairSpan I)) piOdd model.common).map rho))
    (virtual (pairSpan I)) + finrank 𝔹 (solution (signPlane (pairSpan I)) piOdd model.common ⊓
     LinearMap.ker rho : Submodule 𝔹 _) = 6
  rw [image.1,image.2,finrank_bot,add_zero,← intersection]
  have h := subspaceEquiv.apply_symm_apply (virtual (pairSpan I)).space
  rw [show (subspaceEquiv.symm (virtual (pairSpan I)).space).space = _ from h,inf_idem]
  exact valid_dimension weil_nondegenerate (g := 2) dim_V (virtual_valid real_plane.symm)

theorem distinction : data.μ = 6 ∧ IsGreatest (orders model.background model.blocks) 2 := by
  have h : model.W ⊓ axes (extract 𝔹 model.r Finset.univ) = ⊥ := by
    apply bot_unique
    rintro ⟨x,y⟩ ⟨⟨a,⟨⟨z,rfl⟩,hz⟩,e⟩,h⟩
    have hy := horizontal z hz
    rw [e] at hy
    have hx : x = 0 := by
      ext ⟨i,j⟩
      have hv := (axes_iff _ _ _).mp h i
      simp only [Finset.mem_univ,↓reduceIte] at hv
      exact congrFun hv j
    exact Prod.ext hx hy
  have hi := model.binary_minimum.2 (Set.mem_range_self Finset.univ)
  change model.minCost ≤ model.cost Finset.univ at hi
  rw [model.reduced_cost,constant,h,finrank_bot,add_zero] at hi
  obtain ⟨I,hI⟩ := model.binary_minimum.1
  change model.cost I = model.minCost at hI
  rw [model.reduced_cost,constant] at hI
  have lo : model.minCost = 6 := by omega
  have eq := model.finite_formula.2
  rw [model.binary_minimum.csInf_eq,constant,horizontal_dimension,lo] at eq
  have g := model.greatest
  rw [show model.order = 2 by omega] at g
  exact ⟨lo,g⟩

end TwoPairs
end TwistCompatibility.Genus2.Minors.Combined
