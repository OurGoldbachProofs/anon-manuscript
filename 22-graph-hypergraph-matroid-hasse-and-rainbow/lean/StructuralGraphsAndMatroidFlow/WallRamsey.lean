module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Finset
namespace Ramsey

lemma factorialGap (k : ℕ) (hk : 3 ≤ k) : 4 * 2^k < k.factorial ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, mul_pow, pow_succ]
    have h : 2 ≤ (k+1)^2 := by nlinarith
    exact lt_of_lt_of_le (show 4 * (2^k * 2) < 2 * k.factorial ^ 2 by linarith)
      (Nat.mul_le_mul_right _ h)

theorem erdosEstimate (n k : ℕ) (hk : 3 ≤ k) (hn : n ^ 2 ≤ 2^k) :
    n.choose k * 2 < 2 ^ k.choose 2 := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have he : k*k = k.choose 2 * 2 + k := by
    have he := Nat.choose_succ_right_eq k 1
    rw [Nat.choose_one_right] at he
    rw [he, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  have hu : k.factorial^2 * n.choose k ^2 ≤ (2^k.choose 2)^2 * 2^k := by
    calc
      _ = (k.factorial * n.choose k)^2 := (mul_pow _ _ _).symm
      _ ≤ (n^k)^2 := Nat.pow_le_pow_left h 2
      _ = (n^2)^k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2^k)^k := Nat.pow_le_pow_left hn k
      _ = _ := by rw [← pow_mul, he, pow_add, pow_mul]
  have hpos : 0 < (2^k.choose 2 : ℕ)^2 := by positivity
  by_contra! hh
  have ha := Nat.pow_le_pow_left hh 2
  have hb := Nat.mul_lt_mul_of_pos_right (factorialGap k hk) hpos
  have hc := Nat.mul_le_mul_left (k.factorial^2) ha
  nlinarith only [hu,hb,hc]

def Mono {n : ℕ} (f : Finset (Fin n) → Bool) (S : Finset (Fin n)) (b : Bool) :=
  ∀ e ∈ S.powersetCard 2, f e = b

def Forces (n k : ℕ) : Prop :=
  ∀ f : Finset (Fin n) → Bool, ∃ S : Finset (Fin n), S.card = k ∧ ∃ b, Mono f S b

lemma cylinder {α : Type} [Fintype α] [DecidableEq α] (T : Finset α) (b : Bool)
    (U : Finset (α → Bool)) (h : ∀ f ∈ U, ∀ t ∈ T, f t = b) :
    U.card * 2^T.card ≤ 2^Fintype.card α := by
  let g (x : U × (T → Bool)) (a : α) := if ha : a ∈ T then x.2 ⟨a,ha⟩ else x.1.val a
  have inj : Function.Injective g := by
    rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,v⟩ he
    have hxy : x = y := by
      funext i
      by_cases hi : i ∈ T
      · exact (h x hx i hi).trans (h y hy i hi).symm
      · simpa [g,hi] using congrFun he i
    have huv : u = v := by
      funext i
      simpa [g,i.property] using congrFun he i.val
    subst y v
    rfl
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective g inj

theorem erdosLower (n k : ℕ) (hk : 3 ≤ k) (hn : n^2 ≤ 2^k) : ¬Forces n k := by
  classical
  let F := ((univ : Finset (Fin n)).powersetCard k) ×ˢ (univ : Finset Bool)
  let U := fun p : Finset (Fin n) × Bool => univ.filter fun f => Mono f p.1 p.2
  let N := Fintype.card (Finset (Fin n))
  intro h
  have he : F.biUnion U = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨S,hS,b,hb⟩ := h f
    exact mem_biUnion.mpr ⟨(S,b),by simp [F,hS],mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have hub : (F.biUnion U).card * 2^k.choose 2 ≤ F.card * 2^N := by
    refine le_trans (Nat.mul_le_mul_right _ card_biUnion_le) ?_
    rw [sum_mul, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    rintro ⟨S,b⟩ hp
    have hs := (mem_powersetCard.mp (mem_product.mp hp).1).2
    have ht := cylinder (S.powersetCard 2) b (U (S,b)) (fun _ h => (mem_filter.mp h).2)
    rwa [card_powersetCard,hs] at ht
  rw [he,card_univ,Fintype.card_fun,Fintype.card_bool] at hub
  have hF : F.card = n.choose k * 2 := by simp [F,card_powersetCard]
  rw [hF,mul_comm] at hub
  exact (Nat.mul_lt_mul_of_pos_right (erdosEstimate n k hk hn)
    (show 0 < 2^N by positivity)).not_ge hub

theorem diagonal (k : ℕ) (hk : 3 ≤ k) : ¬Forces (Nat.sqrt (2^k)) k :=
  erdosLower _ _ hk (Nat.sqrt_le' _)

theorem small : Forces 1 0 ∧ Forces 1 1 ∧ Forces 2 2 := by
  refine ⟨fun _ => ⟨∅,rfl,false,?_⟩,fun _ => ⟨univ,by simp,false,?_⟩,
    fun f => ⟨univ,by simp,f univ,?_⟩⟩
  · intro e h
    simp at h
    simp [h.1] at h
  · intro e h
    have he := (mem_powersetCard.mp h).2
    have := card_le_univ e
    simp at this
    omega
  · intro e h
    have he := (mem_powersetCard.mp h).2
    rw [eq_univ_of_card e (by simpa using he)]

end Ramsey

end StructuralGraphsAndMatroidFlow
