import AlgebraicLifting.GTheorem.Central
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Regular pieces of a wall crossing and the addition or deletion of
one primitive direction. All forms here carry the primitive sign. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap

abbrev E (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := LinearMap.BilinForm ℝ (E n)

variable {n : ℕ} {Q : Form n}

def Positive (Q : Form n) := ∀ v, v ≠ 0 → 0 < Q v v

theorem strict (hs : Q.IsSymm) (hr : Q.Nondegenerate) (hn : ∀ v, 0 ≤ Q v v) :
    Positive Q := by
  intro v hv
  apply lt_of_le_of_ne (hn v)
  intro he
  apply hv
  apply hr.1
  intro w
  by_contra h
  let t := -(Q w w + 1) / (Q v w)
  have ht : t * Q v w = -(Q w w + 1) := div_mul_cancel₀ _ h
  have hp := hn (w + t • v)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    ← he,mul_zero,add_zero,hs.eq w v] at hp
  linarith only [hn w,hp,ht]

set_option maxHeartbeats 650000 in
/-- Along a continuous regular segment the signed primitive form
cannot lose positive definiteness, even if the dimension is zero. -/
theorem regular_segment (P : unitInterval → Form n)
    (hc : Continuous (fun tx : unitInterval × E n => P tx.1 tx.2 tx.2))
    (hs : ∀ t, (P t).IsSymm) (hr : ∀ t, (P t).Nondegenerate)
    (hp : Positive (P 0)) : Positive (P 1) := by
  let S := {t | ∀ v, 0 ≤ P t v v}
  have cl : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk (continuous_const (y := v))))
  have op : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h := strict (hs t) (hr t) ht
    have hc' := isOpen_lt (continuous_const (y := (0 : ℝ))) hc
    obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
      (isCompact_sphere (0 : E n) 1) hc' (by
        rintro ⟨r,w⟩ ⟨hr',hw⟩
        have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
        change 0 < P r w w
        have er : r = t := Set.mem_singleton_iff.mp hr'
        rw [er]
        exact h w (norm_ne_zero_iff.mp (hw'.trans_ne one_ne_zero)))
    apply Filter.mem_of_superset (hu.mem_nhds (h₁ (Set.mem_singleton _)))
    intro r hr' w
    by_cases hw : w = 0
    · simp [hw]
    have hw' := norm_ne_zero_iff.mpr hw
    have hm : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E n) 1 := by
      simp [norm_smul,inv_mul_cancel₀ hw']
    have he : 0 < P r (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) := h₃ (show (r,‖w‖⁻¹ • w) ∈ u ×ˢ v from ⟨hr',h₂ hm⟩)
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at he
    have hi := inv_pos.mpr (norm_pos_iff.mpr hw)
    exact (pos_of_mul_pos_right (pos_of_mul_pos_right he hi.le) hi.le).le
  have h₀ : (0 : unitInterval) ∈ S := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    exact (hp _ hv).le
  exact strict (hs 1) (hr 1) (show (1 : unitInterval) ∈ S by
    rw [IsClopen.eq_univ ⟨cl,op⟩ ⟨_,h₀⟩]; exact Set.mem_univ _)


abbrev Chart := Σ n, Form n

/-- A regular segment, with optional insertion and deletion of one
orthogonal square at its ends. Setting the extra coordinate to zero
gives ordinary change of basis. -/
def Crossing (U V : Chart) : Prop :=
  ∃ (n : ℕ) (P : unitInterval → Form n),
    Continuous (fun tx : unitInterval × E n => P tx.1 tx.2 tx.2) ∧
    (∀ t, (P t).IsSymm) ∧ (∀ t, (P t).Nondegenerate) ∧
    (∃ (L : E n →ₗ[ℝ] E U.1) (r : E n →ₗ[ℝ] ℝ),
      (∀ x, L x = 0 → r x = 0 → x = 0) ∧
      (∀ x, P 0 x x = U.2 (L x) (L x) + (r x)^2)) ∧
    (∃ (L : E V.1 →ₗ[ℝ] E n), Function.Injective L ∧
      (∀ x, V.2 x x = P 1 (L x) (L x))) ∧
    n ≤ U.1 + 1 ∧ U.1 ≤ n ∧ n ≤ V.1 + 1

theorem crossing_positive {U V : Chart} (h : Crossing U V) (hu : Positive U.2) :
    Positive V.2 := by
  obtain ⟨n,P,hc,hs,hr,⟨L,r,hL,h₀⟩,⟨M,hM,h₁⟩,_⟩ := h
  have hp : Positive (P 0) := by
    intro x hx
    rw [h₀]
    by_cases he : L x = 0
    · have hn : r x ≠ 0 := fun h => hx (hL _ he h)
      rw [he,map_zero,zero_add]
      exact sq_pos_of_ne_zero hn
    exact add_pos_of_pos_of_nonneg (hu _ he) (sq_nonneg _)
  intro x hx
  rw [h₁]
  exact regular_segment P hc hs hr hp _ (fun e => hx (hM (e.trans (map_zero _).symm)))

def start : Chart := ⟨0,0⟩

theorem transport {V : Chart} (h : Relation.ReflTransGen Crossing start V) : Positive V.2 := by
  induction h with
  | refl => exact fun x hx => (hx (funext fun i => Fin.elim0 i)).elim
  | tail _ h ih => exact crossing_positive h ih

end AlgebraicLifting.GTheorem.McMullen
