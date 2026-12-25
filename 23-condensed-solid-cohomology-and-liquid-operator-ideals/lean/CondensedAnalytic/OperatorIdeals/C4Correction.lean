import CondensedAnalytic.OperatorIdeals.C4Flags
import CondensedAnalytic.OperatorIdeals.C4GeomSum

/-! The overcount of planes contained in the chosen hyperplane
is corrected exactly by a single centered term for each remaining vector. -/
noncomputable section
open Finset CondensedAnalytic.OperatorIdeals.C3
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}
    {ι : Type} [Fintype ι]

lemma mark_cost (hp : 3 ≤ p) (f : ι → ZMod p) :
    HalfCost (fun i j => mark p (f i) (f j)) ((p:ℝ)*Fintype.card ι) := by
  have h := bucket_cost (fun (_ : Unit) => f) (fun _ a j => mark p a (f j))
    (by norm_num : (0:ℝ) ≤ 1) (fun _ _ _ => mark_bound hp _ _)
  have he : bucket (fun (_ : Unit) => f) (fun _ a j => mark p a (f j)) =
      fun i j => mark p (f i) (f j) := by ext; simp [bucket]
  simpa [he,ZMod.card] using h

lemma sum_cost {α : Type} (T : Finset α) (M : α → ι → ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hh : ∀ x ∈ T, HalfCost (M x) a) :
    HalfCost (fun i j => ∑ x ∈ T, M x i j) ((T.card:ℝ)^2*a) := by
  have h := HalfCost.sum (M := fun x : ↥T => M x.val) ha (fun x => hh _ x.property)
  have he : (fun i j => ∑ k : ↥T, M k.val i j) = fun i j => ∑ x ∈ T, M x i j := by
    funext i j
    exact sum_coe_sort T (fun x => M x i j)
  rw [he,Fintype.card_coe] at h
  exact h

variable [Fintype E] [DecidableEq E]

def piece (H : E →ₗ[ZMod p] ZMod p) (s : ∀ x : ↥R, Slice B x.val)
    (A : ι → E →ₗ[ZMod p] E) (x : ↥R) (i j : ι) :=
  ((p^6-1:ℕ):ℝ)⁻¹ * ∑ y ∈ cone (B.restrict (s x).T),
    discount H x.val y.val * marks B (A i) (A j) x.val y.val

def localMean (s : ∀ x : ↥R, Slice B x.val) (A : ι → E →ₗ[ZMod p] E) (x : ↥R) (i j : ι) :=
  ((cone (B.restrict (s x).T)).card:ℝ)⁻¹ * ∑ y ∈ cone (B.restrict (s x).T),
    marks B (A i) (A j) x.val y.val

lemma piece_bound (hp : 3 ≤ p) (hs : B.IsSymm) (H : E →ₗ[ZMod p] ZMod p)
    (s : ∀ x : ↥R, Slice B x.val) (A : ι → E →ₗ[ZMod p] E) (x : ↥R) (hx : H x.val = 0)
    (hy : ((cone (B.restrict (s x).T)).filter fun y => H y.val = 0).card ≤ 2*p^5)
    (hm : HalfCost (localMean s A x) (1000*(Fintype.card ι:ℝ)*p^5)) :
    HalfCost (piece H s A x) (4100*(Fintype.card ι:ℝ)*p^6) := by
  let C := cone (B.restrict (s x).T)
  let T := C.filter fun y => H y.val = 0
  let d := ((p^6-1:ℕ):ℝ)
  let M (y : (s x).T) (i j) := marks B (A i) (A j) x.val y.val
  have ht : HalfCost (fun i j => ∑ y ∈ T, M y i j) ((T.card:ℝ)^2*((p:ℝ)*Fintype.card ι)) :=
    sum_cost T M (by positivity) fun y _ => mark_cost hp (fun i => B (A i x.val) y.val)
  have he : (C.card:ℝ) = d := by
    simpa only [C,d,Fintype.card_coe] using congrArg Nat.cast ((s x).cone_card hp hs)
  have hf : piece H s A x = (fun i j => ((p:ℝ)+1) * localMean s A x i j)
      + (fun i j => (-(d⁻¹*p)) * ∑ y ∈ T, M y i j) := by
    funext i j
    change d⁻¹ * ∑ y ∈ C, discount H x.val y.val * M y i j =
      ((p:ℝ)+1)*((C.card:ℝ)⁻¹ * ∑ y ∈ C, M y i j) + -(d⁻¹*p)*(∑ y ∈ T, M y i j)
    unfold T
    rw [he,sum_filter,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hv : H y.val = 0 <;> simp [discount,hx,hv] <;> ring
  rw [hf]
  have hn : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hb : 2 ≤ p^6 := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by decide) p)
  have hd : (p:ℝ)^6 ≤ 2*d := by
    unfold d
    rw [← Nat.cast_pow,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul]
    exact_mod_cast (show p^6 ≤ 2*(p^6-1) by omega)
  have hd' : 0 < d := by unfold d; exact Nat.cast_pos.mpr (by omega)
  have hh : |-(d⁻¹*(p:ℝ))| * ((T.card:ℝ)^2*((p:ℝ)*Fintype.card ι)) ≤
      8*(Fintype.card ι:ℝ)*p^6 := by
    rw [abs_neg,abs_of_nonneg (by positivity),mul_assoc,inv_mul_le_iff₀ hd']
    have ht' : (T.card:ℝ) ≤ 2*(p:ℝ)^5 := by exact_mod_cast hy
    calc
      _ ≤ (p:ℝ)*((2*(p:ℝ)^5)^2*((p:ℝ)*Fintype.card ι)) := by gcongr
      _ = (p:ℝ)^6 * (4*Fintype.card ι*p^6) := by ring
      _ ≤ (2*d) * (4*Fintype.card ι*p^6) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  have hu := (hm.scale ((p:ℝ)+1)).mono (show |(p:ℝ)+1| * (1000*(Fintype.card ι:ℝ)*p^5) ≤
      1*(2000*(Fintype.card ι:ℝ)*p^6) by
    rw [abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (Fintype.card ι:ℝ)*p^5)])
  exact (HalfCost.append zero_lt_one hu ((ht.scale _).mono hh)).mono
    (by linarith only [show 0 ≤ (Fintype.card ι:ℝ)*p^6 by positivity])

end CondensedAnalytic.OperatorIdeals.Further
