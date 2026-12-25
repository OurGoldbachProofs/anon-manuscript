import FixedResidueHughes.Kloosterman
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
open Polynomial Ideal Finset

namespace FixedResidueHughes

noncomputable section
open scoped Classical
variable {S : Type} [CommRing S] [IsDedekindDomain S]

abbrev Assignment (I : Ideal S) :=
  {d : Triple (Ideal S) // d.1 * d.2.1 * d.2.2 = I}

theorem parts {I : Ideal S} (d : Assignment I) :
    I ≤ d.val.1 ∧ I ≤ d.val.2.1 ∧ I ≤ d.val.2.2 := by
  simp only [← Ideal.dvd_iff_le]
  obtain ⟨d,rfl⟩ := d
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _,dvd_mul_left _ _⟩

theorem finiteAssignments {I : Ideal S} (hi : I ≠ 0) : Finite (Assignment I) := by
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd I hi
  let f : Assignment I → Triple {x : Ideal S // x ∣ I} := fun d =>
    (⟨_,Ideal.dvd_iff_le.mpr (parts d).1⟩,⟨_,Ideal.dvd_iff_le.mpr (parts d).2.1⟩,
      ⟨_,Ideal.dvd_iff_le.mpr (parts d).2.2⟩)
  apply Finite.of_injective f
  intro d e h
  apply Subtype.ext
  exact congrArg (fun t => (t.1.val,t.2.1.val,t.2.2.val) : Triple {x : Ideal S // x ∣ I} →
    Triple (Ideal S)) h

def idealTau (I : Ideal S) := Nat.card (Assignment I)

def residues {I J : Ideal S} [Fintype (S ⧸ I)] (h : I ≤ J) : Finset (S ⧸ I) :=
  univ.filter fun x => Ideal.Quotient.factor h x = 0

def levels {I : Ideal S} [Fintype (S ⧸ I)] (d : Assignment I) : Triple (Finset (S ⧸ I)) :=
  (residues (parts d).1,residues (parts d).2.1,residues (parts d).2.2)

theorem quota {I J : Ideal S} [Fintype (S ⧸ I)] (hi : I ≠ 0) (h : I ≤ J) :
    (residues h).card * J.absNorm = I.absNorm := by
  have hj : J ≠ ⊥ := fun he => hi (le_bot_iff.mp (he ▸ h : I ≤ ⊥))
  rw [Ideal.absNorm_of_ne_bot hj,Ideal.absNorm_of_ne_bot hi,
    Submodule.cardQuot_apply,Submodule.cardQuot_apply,← Nat.card_eq_finsetCard]
  let f := (Ideal.Quotient.factor h).toAddMonoidHom
  have e : ↥(residues h) ≃ ↥f.ker :=
    Equiv.subtypeEquivRight fun x => by simp [residues,f]
  rw [Nat.card_congr e]
  exact AddSubgroup.card_ker_mul_card_of_surjective
    (f := f) (Ideal.Quotient.factor_surjective h)

theorem productQuota {I : Ideal S} [Fintype (S ⧸ I)] (hi : I ≠ 0) (d : Assignment I) :
    (levels d).1.card * (levels d).2.1.card * (levels d).2.2.card = (Nat.card (S ⧸ I))^2 := by
  have hc : I.absNorm = Nat.card (S ⧸ I) := by
    rw [Ideal.absNorm_of_ne_bot hi,Submodule.cardQuot_apply]
  have hp : 0 < I.absNorm := hc ▸ Nat.card_pos
  rw [← hc]
  apply Nat.eq_of_mul_eq_mul_right hp
  have ht := congrArg Ideal.absNorm d.property
  rw [map_mul,map_mul] at ht
  calc
    _ = ((levels d).1.card * d.val.1.absNorm) *
        ((levels d).2.1.card * d.val.2.1.absNorm) *
        ((levels d).2.2.card * d.val.2.2.absNorm) := by rw [← ht]; ring
    _ = _ := by simp only [levels,quota hi]; ring

def allowed {R : Type} [CommRing R] [Fintype R] (s : Triple (Finset R)) :
    Finset (Triple R) :=
  univ.filter fun t => (forms t).1 ∈ s.1 ∧ (forms t).2.1 ∈ s.2.1 ∧
    (forms t).2.2 ∈ s.2.2

abbrev Core (R : Type) [CommRing R] :=
  {t : Triple R // (forms t).1 * (forms t).2.1 * (forms t).2.2 = 0}

theorem assign {I : Ideal S} [Fintype (S ⧸ I)] (t : Core (S ⧸ I)) :
    ∃ d : Assignment I, t.val ∈ allowed (levels d) := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (forms t.val).1
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (forms t.val).2.1
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (forms t.val).2.2
  have h : I ∣ Ideal.span {x} * Ideal.span {y} * Ideal.span {z} := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
      Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,
      map_mul,map_mul,hx,hy,hz]
    exact t.property
  obtain ⟨ab,c,hab,hc,eq⟩ := dvd_mul.mp h
  obtain ⟨a,b,ha,hb,eq'⟩ := dvd_mul.mp hab
  rw [eq'] at eq
  refine ⟨⟨(a,b,c),eq.symm⟩,?_⟩
  simp only [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] at ha hb hc
  simp [allowed,levels,residues,← hx,← hy,← hz,Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem,ha,hb,hc]

theorem maximalBox {I : Ideal S} [Fintype (S ⧸ I)] (hi : I ≠ 0) :
    ∃ d : Assignment I, Nat.card (Core (S ⧸ I)) ≤ idealTau I * (allowed (levels d)).card := by
  let : Finite (Assignment I) := finiteAssignments hi
  let := Fintype.ofFinite (Assignment I)
  let b := fun d : Assignment I => allowed (levels d)
  have hne : (univ : Finset (Assignment I)).Nonempty :=
    ⟨⟨(I,1,1),by simp⟩,mem_univ _⟩
  obtain ⟨d,_,hd⟩ := exists_max_image univ (fun i => (b i).card) hne
  let u := univ.biUnion b
  have hm (t : Core (S ⧸ I)) : t.val ∈ u := by
    obtain ⟨e,he⟩ := assign t
    exact mem_biUnion.mpr ⟨e,mem_univ _,he⟩
  refine ⟨d,?_⟩
  have hinj : Function.Injective (fun t : Core (S ⧸ I) => (⟨t.val,hm t⟩ : ↥u)) :=
    fun _ _ he => Subtype.ext (congrArg (fun x : ↥u => x.val) he)
  apply (Nat.card_le_card_of_injective _ hinj).trans
  rw [Nat.card_eq_finsetCard]
  apply card_biUnion_le.trans
  exact (sum_le_sum hd).trans (by simp [idealTau,Nat.card_eq_fintype_card,b])

end
end FixedResidueHughes
