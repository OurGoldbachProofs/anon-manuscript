import TwistCompatibility.Elliptic.Roots

noncomputable section
namespace TwistCompatibility.Elliptic.Normalized.Curve
open Restoration
open Boundary (F outer)
variable (E : Curve)

def core := data E.p E.prime_index (E.kind ∘ E.p) (E.order ∘ E.p)
def f (i : Fin E.places.card) := Redei.two (E.p i)
def P : Menu E.core := fun i => Kind.rule (Redei.minus (E.p i)) (E.kind (E.p i))

def sites := Finset.univ.filter fun i => (E.kind (E.p i)).isActive

def embedding : Fin E.sites.card ↪ Fin E.places.card :=
  E.sites.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem is_active (i : Fin E.places.card) :
    i ∈ active E.embedding ↔ (E.kind (E.p i)).isActive = true := by
  rw [active,Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (Finset.mem_filter.mp (E.sites.equivFin.symm j).property).2
  · intro h
    let x : ↥E.sites := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    exact ⟨E.sites.equivFin x,Finset.mem_univ _,congrArg Subtype.val
      (E.sites.equivFin.symm_apply_apply x)⟩

def model : Model E.places.card E.sites.card where
  D := E.core
  f := E.f
  a := E.embedding
  P := E.P
  i := E.profile
  t := E.shift
  start := by
    intro j b
    have h := (E.is_active _).mp (in_active E.embedding j)
    change Kind.rule _ (E.kind (E.p (E.embedding j))) b =
      graph (E.kind (E.p (E.embedding j))).s _ _
    cases hc : E.kind (E.p (E.embedding j)) <;> rw [hc] at h <;> first | rfl | contradiction
  finish := by
    intro j hj
    exact Kind.exchange _ _ (Bool.eq_false_iff.mpr (mt (E.is_active j).mpr hj))
  support := by
    intro h
    obtain ⟨i,hi,he⟩ := E.shift_prime h
    by_cases ha : i ∈ active E.embedding
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ha
      exact Or.inl ⟨j,show E.f (E.embedding j) ≠ 0 from by rw [f,he];exact one_ne_zero⟩
    exact Or.inr ⟨i,ha,he,Kind.reject _ _ _
      (Bool.eq_false_iff.mpr (mt (E.is_active i).mpr ha)) (E.collision_order _ hi)⟩

/-- Input bits are the signed twist symbols. The fixed twist and the
interchange of an endpoint pair are absorbed here. -/
def bias (i : Fin E.places.card) :=
  Kind.flip (Redei.minus (E.p i)) (E.kind (E.p i)) + if E.neg then Redei.minus (E.p i) else 0

def encode (z : ↥E.places → Bit) := fun i => z (E.places.equivFin.symm i) + E.bias i

theorem encode_onto : Function.Surjective E.encode := by
  intro w
  refine ⟨fun j => w (E.places.equivFin j) + E.bias (E.places.equivFin j),?_⟩
  funext i
  simp [encode,add_assoc,CharTwo.add_self_eq_zero]

def sAlg (l : Label) (z : ↥E.places → Bit) := E.model.rank l (E.encode z)
open scoped Classical in
def labels : Finset Label := Finset.univ.filter fun l => ∃ z, E.sAlg l z ≤ 1

theorem mem (l : Label) : l ∈ E.labels ↔ ∃ z, E.sAlg l z ≤ 1 := by
  classical
  simp [labels]

theorem identified : E.labels = E.model.achievable := by
  ext l
  rw [E.mem,Model.achievable_iff]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_,h⟩
  · rintro ⟨w,h⟩
    obtain ⟨z,rfl⟩ := E.encode_onto w
    exact ⟨z,h⟩

theorem five :
    5 ≤ E.labels.card ∧ (E.labels.card = 5 → (Finset.univ \ E.labels).card = 3 ∧
      ∀ l ∉ E.labels, Redei.unit l = 1 ∨ Redei.unit l = 7) := by
  rw [E.identified]
  have h := E.model.five
  exact ⟨h.1,fun he => ⟨(h.2 he).1,fun l hl => by
    have hu := (h.2 he).2 l hl
    unfold outer at hu
    unfold Redei.unit
    omega⟩⟩

theorem large : Large E.labels := E.identified.symm ▸ E.model.large

theorem two (G : Curve) : 2 ≤ (E.labels ∩ G.labels).card :=
  two_curves E.five.1 G.five.1

theorem three (G H : Curve) :
    ∃ l x y z, E.sAlg l x ≤ 1 ∧ G.sAlg l y ≤ 1 ∧ H.sAlg l z ≤ 1 := by
  obtain ⟨l,h⟩ := three_curves E.large G.large H.large
  simp only [Finset.mem_inter,mem] at h
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,⟨z,hz⟩⟩ := h
  exact ⟨l,x,y,z,hx,hy,hz⟩

open scoped Classical in
theorem count_of_predicate (A : Label → (↥E.places → Bit) → Prop)
    (h : ∀ l, l ∈ E.labels ↔ ∃ z, A l z) :
    5 ≤ (Finset.univ.filter (fun l => ∃ z, A l z)).card := by
  refine le_trans E.five.1 (Finset.card_le_card ?_)
  intro l hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h l).mp hl⟩

open scoped Classical in
theorem redei {D : ℤ} (hd : Squarefree D) (h : Disjoint E.places (Redei.oddPlaces D)) :
    2 ≤ (Finset.univ.filter (Redei.jointAtPrimes E.places (fun l z => E.sAlg l z ≤ 1) D)).card :=
  Redei.disjoint_primes E.prime (fun l z => E.sAlg l z ≤ 1) hd h
    (E.count_of_predicate (fun l z => E.sAlg l z ≤ 1) E.mem)

def atPrime (l : Label) (q : ℕ) := E.sAlg l (fun p => Redei.symbol (Redei.signed l q) p.val)

theorem simultaneous (G H : Curve) (h₁ : Disjoint E.places G.places)
    (h₂ : Disjoint E.places H.places) (h₃ : Disjoint G.places H.places) :
    ∃ l, ∀ N : ℕ, ∃ q > N, q.Prime ∧ q ≠ 2 ∧ q ∉ E.places ∪ G.places ∪ H.places ∧
      q % 8 = Redei.qResidue l ∧ E.atPrime l q ≤ 1 ∧ G.atPrime l q ≤ 1 ∧ H.atPrime l q ≤ 1 := by
  obtain ⟨l,x,y,z,hx,hy,hz⟩ := E.three G H
  let w (p : ℕ) : Bit := if he : p ∈ E.places then x ⟨p,he⟩ else
    if hg : p ∈ G.places then y ⟨p,hg⟩ else if hh : p ∈ H.places then z ⟨p,hh⟩ else 0
  refine ⟨l,fun N => ?_⟩
  have hp : ∀ p ∈ E.places ∪ G.places ∪ H.places, Nat.Prime p ∧ p ≠ 2 := by
    intro p h
    simp only [Finset.mem_union] at h
    exact h.elim (fun h => h.elim (E.prime _) (G.prime _)) (H.prime _)
  obtain ⟨q,hq,pr,ho,hn,hr,hw⟩ := Redei.realize _ hp l w N
  have eqx : (fun p : ↥E.places => Redei.symbol (Redei.signed l q) p.val) = x := by
    ext p
    rw [hw p.val (by simp [p.property])]
    simp [w,p.property]
  have eqy : (fun p : ↥G.places => Redei.symbol (Redei.signed l q) p.val) = y := by
    ext p
    have he := Finset.disjoint_right.mp h₁ p.property
    rw [hw p.val (by simp [p.property])]
    simp [w,p.property,he]
  have eqz : (fun p : ↥H.places => Redei.symbol (Redei.signed l q) p.val) = z := by
    ext p
    have he := Finset.disjoint_right.mp h₂ p.property
    have hg := Finset.disjoint_right.mp h₃ p.property
    rw [hw p.val (by simp [p.property])]
    simp [w,p.property,he,hg]
  exact ⟨q,hq,pr,ho,hn,hr,by rwa [atPrime,eqx],by rwa [atPrime,eqy],by rwa [atPrime,eqz]⟩

end TwistCompatibility.Elliptic.Normalized.Curve
