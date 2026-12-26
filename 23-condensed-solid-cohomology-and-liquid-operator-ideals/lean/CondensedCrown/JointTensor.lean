import CondensedCrown.JointTensorSplit
import CondensedCrown.JointTensorTransfer

/-! Joint restrictions with an exact prescribed kernel in the first factor. -/

noncomputable section
open Module Finset CondensedDeep
open CondensedAnalytic.OperatorIdeals.C3 CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Joint

lemma rate_linear (K E W n d : ℝ) :
    rate K E W n d = n * rate K E W 1 d := by
  unfold rate
  ring

variable {q l k d b K : ℕ} [Fact q.Prime] {U X Y ι : Type}
    [AddCommGroup U] [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod q) U] [Module (ZMod q) X] [Module (ZMod q) Y]
    [Fintype U] [Fintype X] [Fintype Y] [Fintype ι]

lemma hom_size [Fintype (U →ₗ[ZMod q] X)] (hl : finrank (ZMod q) U = l)
    (hd : finrank (ZMod q) X = d) :
    (Fintype.card (U →ₗ[ZMod q] X):ℝ) = (q:ℝ)^(l*d) := by
  rw [Module.card_eq_pow_finrank (K := ZMod q),ZMod.card,Module.finrank_linearMap,hl,hd,
    Nat.cast_pow]

theorem kernel_cost [Fintype (U →ₗ[ZMod q] Y)] (hq : 3 ≤ q)
    (hl : finrank (ZMod q) U = l) (hd : finrank (ZMod q) X = d) (hb : finrank (ZMod q) Y = b)
    (V : Submodule (ZMod q) U) (hk : finrank (ZMod q) V = k) (hK : 0 < K)
    (B : ι → U →ₗ[ZMod q] X) (C : ι → U →ₗ[ZMod q] Y)
    (H : (U →ₗ[ZMod q] Y) → ℝ) {u : ℝ}
    (hu : HalfCost (fun i j => H (i-j)) ((q:ℝ)^(l*b)*u)) :
    HalfCost (fun i j => (if (B i-B j).ker = V then 1 else 0) * H (C i-C j))
      ((Fintype.card ι:ℝ) * (tensorConstant * ((q:ℝ)^(k*d))^(11/7+1/10000-1:ℝ) *
        rate K ((q:ℝ)^((l-k)*d)) ((q:ℝ)^((l-k)*(l-k))) 1 ((((l-k:ℕ):ℝ)*d)*q+2) * u)) := by
  obtain ⟨W,hw⟩ := V.exists_isCompl
  have hw' : finrank (ZMod q) W = l-k := by
    have := Submodule.finrank_add_eq_of_isCompl hw
    omega
  let _ := Grass.hom_finite (q := q) V X
  let _ := Grass.hom_finite (q := q) W X
  let _ := Fintype.ofFinite (V →ₗ[ZMod q] X)
  let _ := Fintype.ofFinite (W →ₗ[ZMod q] X)
  have hr := rectangular hq hw' hd hK (id : (W →ₗ[ZMod q] X) → _)
  rw [rate_linear] at hr
  rw [← hom_size hl hb] at hu
  have hc := transfer (fun i => (B i).domRestrict V) (fun i => (B i).domRestrict W)
    C full H hr hu
  rw [hom_size hk hd] at hc
  simp_rw [split_indicator hw]
  exact hc

end CondensedCrown.Joint
