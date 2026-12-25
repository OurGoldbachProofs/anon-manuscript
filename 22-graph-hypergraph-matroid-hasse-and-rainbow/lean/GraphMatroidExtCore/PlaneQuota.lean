import GraphMatroidExtCore.ProjectiveLines
import GraphMatroidExtCore.Hypergraph

namespace GraphMatroidExt
open Finset
open scoped Classical
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

noncomputable def primeLines (G : Type*) [Group G] [Finite G] (p : ℕ) : Finset (Subgroup G) :=
  let _ := Fintype.ofFinite (Subgroup G)
  univ.filter (fun H => Nat.card H = p)

theorem memPrimeLines (H : Subgroup G) :
    H ∈ primeLines G p ↔ Nat.card H = p := by simp [primeLines]

theorem lineInPlane (E : Subgroup G) (torsion : ∀ x, x ∈ E ↔ x ^ p = 1)
    (H : Subgroup G) (h : H ∈ primeLines G p) : H ≤ E := by
  intro x hx
  apply (torsion x).mpr
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [← (memPrimeLines H).mp h, Subgroup.orderOf_coe (⟨x,hx⟩ : H)]
  exact orderOf_dvd_natCard _

theorem countPrimeLines (hp : p.Prime) (E : Subgroup G)
    (torsion : ∀ x, x ∈ E ↔ x ^ p = 1) (he : Nat.card E = p ^ 2) :
    (primeLines G p).card = p + 1 := by
  let _ := Fintype.ofFinite G
  let pts (K : Subgroup G) := (univ.filter fun x : G => x ∈ K).erase 1
  have sz (K : Subgroup G) : (pts K).card = Nat.card K - 1 := by
    let _ := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    unfold pts
    rw [card_erase_of_mem (by simp)]
    congr 1
    exact (Fintype.card_subtype (fun x => x ∈ K)).symm
  have one (x : G) (hx : x ∈ pts E) :
      (∑ H ∈ primeLines G p, if x ∈ H then 1 else 0 : ℕ) = 1 := by
    obtain ⟨ne,h⟩ := mem_erase.mp hx
    have pow := (torsion x).mp (mem_filter.mp h).2
    have hL : Nat.card (Subgroup.zpowers x) = p := (Nat.card_zpowers x).trans
      (((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left
        (mt orderOf_eq_one_iff.mp ne))
    rw [sum_boole, Nat.cast_id]
    suffices (primeLines G p).filter (fun H => x ∈ H) = {Subgroup.zpowers x} by
      rw [this,card_singleton]
    ext H
    rw [mem_filter,mem_singleton,memPrimeLines]
    constructor
    · rintro ⟨hc,hm⟩
      exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm) (by rw [hc,hL])).symm
    · rintro rfl
      exact ⟨hL, Subgroup.mem_zpowers _⟩
  have col (H : Subgroup G) (h : H ∈ primeLines G p) :
      (∑ x ∈ pts E, if x ∈ H then 1 else 0 : ℕ) = p - 1 := by
    have inc := lineInPlane E torsion H h
    have eq : (pts E).filter (fun x => x ∈ H) = pts H := by
      ext x
      simp only [pts,mem_filter,mem_erase,mem_univ,true_and]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,inc h.2⟩,h.2⟩⟩
    rw [sum_boole,Nat.cast_id,eq,sz,(memPrimeLines H).mp h]
  have key : p^2 - 1 = (primeLines G p).card * (p-1) := by
    calc
      _ = ∑ _x ∈ pts E, (1 : ℕ) := by rw [sum_const,sz,he,smul_eq_mul,mul_one]
      _ = _ := by rw [← sum_congr rfl one, sum_comm, sum_congr rfl col]; simp
  apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by have := hp.one_lt; omega)
  rw [← key,Nat.mul_sub,Nat.mul_one]
  have := hp.one_lt
  rw [add_mul,one_mul,pow_two]
  omega

attribute [local instance] packF

theorem planeQuota {V E : Type*} [Fintype E] [MulAction G E]
    (hp : p.Prime) (hG : IsPGroup p G) (P : Subgroup G)
    (torsion : ∀ x, x ∈ P ↔ x ^ p = 1) (he : Nat.card P = p ^ 2)
    (B : V → E → ℕ) (ok : V → ℕ → Prop)
    (stable : ∀ (g : G) y, fits B ok y → fits B ok (fun e => y (g • e))) :
    ∃ k : ℕ, (Nat.card (Sel B ok) : ℤ) =
      (∑ H ∈ primeLines G p, (Nat.card (Sel (contracted B H) ok) : ℤ)) -
        p * Nat.card (Sel (contracted B P) ok) + Nat.card G * (k : ℤ) := by
  let _ := shifts B ok stable
  have hc := lineCount hp hG P _ he memPrimeLines (lineInPlane P torsion)
    (countPrimeLines hp P torsion he)
  have h := lineCompression (Sel B ok) _ _ _ hc
  simp_rw [quotaMark B ok stable] at h
  exact h

theorem elementaryPlane {V E : Type*} [Fintype E] [MulAction G E]
    (hp : p.Prime) (he : Nat.card G = p^2) (exp : ∀ x : G, x^p = 1)
    (B : V → E → ℕ) (ok : V → ℕ → Prop)
    (stable : ∀ (g : G) y, fits B ok y → fits B ok (fun e => y (g • e))) :
    ∃ k : ℕ, (Nat.card (Sel B ok) : ℤ) =
      (∑ H ∈ primeLines G p, (Nat.card (Sel (contracted B H) ok) : ℤ)) -
        p * Nat.card (Sel (contracted B (⊤ : Subgroup G)) ok) + (p : ℤ)^2 * k := by
  have ht : Nat.card (⊤ : Subgroup G) = p^2 := by rw [Subgroup.card_top,he]
  have h := planeQuota hp (IsPGroup.of_card he) ⊤ (fun x => iff_of_true (Subgroup.mem_top x)
    (exp x)) ht B ok stable
  rw [he,Nat.cast_pow] at h
  exact h

end GraphMatroidExt
