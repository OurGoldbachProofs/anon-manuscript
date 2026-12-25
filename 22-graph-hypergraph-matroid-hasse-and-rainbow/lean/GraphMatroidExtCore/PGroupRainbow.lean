import GraphMatroidExtCore.CentralTwist
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Abelianization.Defs

namespace GraphMatroidExt
open Function

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem invariantPrime (h : IsPGroup p G) (K : Subgroup G) [K.Normal]
    (hc : K ≠ ⊥) (ht : K ≠ ⊤) (hi : ∀ (s : G →* G) (x : G), x ∈ K → s x ∈ K)
    (S : Set (G →* G)) : Nat.card G * p ∣ Nat.card {u // accepts S u} := by
  let _ := h.isNilpotent
  let Z := K ⊓ Subgroup.center G
  have hz : Z ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hc
  have hd : p ∣ Nat.card Z :=
    (h.to_subgroup Z).card_eq_or_dvd.resolve_left (mt (Subgroup.eq_bot_iff_card Z).mpr hz)
  have hd' : p ∣ Nat.card (G ⧸ K) := by
    apply (h.to_quotient K).card_eq_or_dvd.resolve_left
    rw [← Subgroup.index_eq_card,Subgroup.index_eq_one]
    exact ht
  obtain ⟨H,hH,hN⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    hd'
  rw [Subgroup.index_eq_card] at hH
  obtain ⟨z,hz'⟩ := exists_prime_orderOf_dvd_card' p hd
  have he : Nat.card (Subgroup.zpowers z) = p := (Nat.card_zpowers _).trans hz'
  let e : ((G ⧸ K) ⧸ H) ≃* Subgroup.zpowers z := mulEquivOfPrimeCardEq hH he
  let φ : ((G ⧸ K) ⧸ H) →* G := Z.subtype.comp ((Subgroup.zpowers z).subtype.comp e.toMonoidHom)
  have hφ : Injective φ := Z.subtype_injective.comp
    ((Subgroup.zpowers z).subtype_injective.comp e.injective)
  let _ := isCyclic_of_prime_card hH
  let _ : CommGroup ((G ⧸ K) ⧸ H) := IsCyclic.commGroup
  let D := (G ⧸ K) →* ((G ⧸ K) ⧸ H)
  let _ : Finite D := Finite.of_injective (fun f : D => (f : (G ⧸ K) → ((G ⧸ K) ⧸ H)))
    (fun _ _ a => MonoidHom.ext (congrFun a))
  have hpD : IsPGroup p D := by
    intro f
    refine ⟨1, MonoidHom.ext fun x => ?_⟩
    rw [MonoidHom.pow_apply, pow_one, ← hH, pow_card_eq_one']
    rfl
  have hp : p ∣ Nat.card D := by
    apply hpD.card_eq_or_dvd.resolve_left
    intro eq
    have h1 := (Nat.card_eq_one_iff_unique.mp eq).1.elim (QuotientGroup.mk' H) (1 : D)
    have h2 (a : (G ⧸ K) ⧸ H) : a = 1 := by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H a
      exact DFunLike.congr_fun h1 x
    have h3 : Subsingleton ((G ⧸ K) ⧸ H) := ⟨fun a b => (h2 a).trans (h2 b).symm⟩
    exact (Fact.out : p.Prime).ne_one (hH.symm.trans (Nat.card_eq_one_iff_unique.mpr
      ⟨h3,inferInstance⟩))
  refine extraPrime (D := D) {
    K := K
    invariant := hi
    t := fun d => φ.comp (d.comp (QuotientGroup.mk' K))
    central := fun d x => (e (d (x : G ⧸ K))).val.property.2
    small := fun d x => (e (d (x : G ⧸ K))).val.property.1
    kill := ?_
    unit := fun _ => map_one φ
    add := ?_
    faithful := ?_ } S h hp
  · intro d x hx
    change φ (d (x : G ⧸ K)) = 1
    rw [(QuotientGroup.eq_one_iff x).mpr hx,map_one,map_one]
  · intro a b x
    change φ (a (x : G ⧸ K) * b (x : G ⧸ K)) = φ (b (x : G ⧸ K)) * φ (a (x : G ⧸ K))
    rw [mul_comm,map_mul]
  · intro d hd'
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective K x
    exact hφ ((hd' y).trans (map_one φ).symm)

theorem noncommutativePrime (h : IsPGroup p G) (hn : ¬ IsMulCommutative G)
    (S : Set (G →* G)) : Nat.card G * p ∣ Nat.card {u // accepts S u} := by
  have hc : commutator G ≠ ⊥ := fun he => hn ((commutator_eq_bot_iff G).mp he)
  have hd := (h.to_subgroup (commutator G)).card_eq_or_dvd.resolve_left
    (mt (Subgroup.eq_bot_iff_card _).mpr hc)
  let _ := h.isNilpotent
  obtain ⟨H,hH,hN⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    (hd.trans (commutator G).card_subgroup_dvd_card)
  rw [Subgroup.index_eq_card] at hH
  let _ := isCyclic_of_prime_card hH
  let _ : CommGroup (G ⧸ H) := IsCyclic.commGroup
  have hlt : commutator G ≠ ⊤ := by
    intro he
    have hk := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' H)
    rw [he,QuotientGroup.ker_mk'] at hk
    exact (Fact.out : p.Prime).ne_one
      (hH.symm.trans ((Subgroup.index_eq_card H).symm.trans
        (Subgroup.index_eq_one.mpr (top_le_iff.mp hk))))
  apply invariantPrime h (commutator G) hc hlt _ S
  · intro s x hx
    have hm : (commutator G).map s ≤ commutator G := by
      rw [map_commutator_eq, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    exact hm (Subgroup.mem_map_of_mem s hx)

theorem abelianPrime {A : Type*} [CommGroup A] [Finite A] (h : IsPGroup p A)
    (large : ∃ a : A, a ^ p ≠ 1) (S : Set (A →* A)) :
    Nat.card A * p ∣ Nat.card {u // accepts S u} := by
  obtain ⟨a,ha⟩ := large
  have hd : p ∣ Nat.card A := by
    apply h.card_eq_or_dvd.resolve_left
    intro e
    exact ha ((Nat.card_eq_one_iff_unique.mp e).1.elim _ _)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  let K := (powMonoidHom p : A →* A).ker
  refine invariantPrime h K ?_ ?_ ?_ S
  · intro he
    have h1 : z ∈ K := by change z ^ p = 1; rw [← hz,pow_orderOf_eq_one]
    rw [he,Subgroup.mem_bot] at h1
    rw [h1,orderOf_one] at hz
    exact (Fact.out : p.Prime).ne_one hz.symm
  · intro he
    exact ha (show a ∈ K by rw [he]; exact Subgroup.mem_top _)
  · intro s x hx
    change s x ^ p = 1
    rw [← map_pow, show x ^ p = 1 from hx,map_one]

end GraphMatroidExt
