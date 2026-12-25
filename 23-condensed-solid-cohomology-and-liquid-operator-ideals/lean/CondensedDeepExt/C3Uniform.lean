
import CondensedDeepExt.C3Flag
noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Descent
open scoped Classical
namespace CondensedDeepExt.C3Mean
variable {q : ℕ} [Fact q.Prime]
local notation "𝕜" => ZMod q

section
variable {X Y : Type} [Fintype X] [Fintype Y]
def avg (f : X → ℝ) : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ i, f i

lemma avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ h]

lemma avg_congr {f g : X → ℝ} (h : ∀ i, f i = g i) : avg f = avg g := congrArg avg (funext h)

lemma avg_eq {f : X → ℝ} [Nonempty X] {c : ℝ} (h : ∀ i, f i = c) : avg f = c :=
  (avg_congr h).trans (avg_const c)

lemma avg_sum {ι : Type} (s : Finset ι) (f : X → ι → ℝ) :
    avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg fun i => f i j := by
  simp only [avg]
  rw [sum_comm,mul_sum]

lemma avg_mul (a : ℝ) (f : X → ℝ) : avg (fun i => a * f i) = a * avg f := by
  rw [avg,avg,← mul_sum,mul_left_comm]

lemma swap (f : X → Y → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg fun i => f i j) := by
  simp only [avg,← mul_sum]
  rw [sum_comm,mul_left_comm]

lemma avg_prod (f : X → Y → ℝ) :
    avg (fun i : X × Y => f i.1 i.2) = avg (fun i => avg (f i)) := by
  simp only [avg,Fintype.sum_prod_type',Fintype.card_prod,Nat.cast_mul,← mul_sum]
  rw [mul_inv, mul_assoc]

lemma avg_surj [AddCommGroup X] [AddCommGroup Y] (L : X → Y)
    (ha : ∀ x y, L (x+y) = L x + L y) (hs : Function.Surjective L) (f : Y → ℝ) :
    avg (fun i => f (L i)) = avg f := by
  have ht (y : Y) : avg (fun i => f (L i+y)) = avg (fun i => f (L i)) := by
    obtain ⟨x,rfl⟩ := hs y
    unfold avg
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun i => congrArg f (ha i x).symm)
  have hu (i : X) : avg (fun y => f (L i+y)) = avg f := by
    unfold avg
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft (L i)) _ _ (fun _ => rfl)
  exact (avg_eq ht).symm.trans ((swap (fun i y => f (L i+y))).symm.trans (avg_eq hu))

lemma avg_indicator (r : X → ℕ) (j : ℕ) :
    avg (fun i => if r i = j then 1 else 0) =
    (Nat.card {i // r i = j} : ℝ) / Nat.card X := by
  rw [avg,sum_boole, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    div_eq_inv_mul]
end

end CondensedDeepExt.C3Mean
