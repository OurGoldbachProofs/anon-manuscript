import ZariskiCancellationCharZeroDimThree.ZczMPoint
import ZariskiCancellationCharZeroDimThree.ZczMPaths

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Compression

noncomputable section

variable {k : Type} [Field k] {v d : k}

theorem match_points {a b c i j l : Polynomial k} {r s : k}
    {h : a*b = c*(c+1)+algebraMap k (Polynomial k) d}
    {g : i*j = l*(l+1)+algebraMap k (Polynomial k) d}
    (ha : Polynomial.aeval r a = Polynomial.aeval s i)
    (hb : Polynomial.aeval r b = Polynomial.aeval s j)
    (hc : Polynomial.aeval r c = Polynomial.aeval s l) :
    (Polynomial.aeval r).comp (point v d a b c h) =
      (Polynomial.aeval s).comp (point v d i j l g) := by
  apply Charts.extCyl (h := equation k v d)
  · intro m
    rw [point, point, AlgHom.comp_apply, AlgHom.comp_apply,
      Charts.cylPoint_base, Charts.cylPoint_base]
    simp at ha hb hc
    fin_cases m <;> simp [triple, ha,hb,hc]
  · simp [point]

def line (v d r : k) (hr : r*(r+1)+d = 0) : Tube v d →ₐ[k] Polynomial k :=
  point v d Polynomial.X 0 (Polynomial.C r) (by
    have h := congrArg (Polynomial.C (R := k)) hr
    rw [map_add,map_mul,map_add,map_one,map_zero] at h
    rw [mul_zero]
    exact h.symm)

def link (v d a : k) (ha : a ≠ 0) : Tube v d →ₐ[k] Polynomial k :=
  point v d (Polynomial.C a)
    (Polynomial.C a⁻¹*(Polynomial.X*(Polynomial.X+1)+Polynomial.C d))
    Polynomial.X (by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]; rfl)

theorem link_line (v d a r : k) (ha : a ≠ 0) (hr : r*(r+1)+d = 0) :
    (Polynomial.aeval r).comp (link v d a ha) =
      (Polynomial.aeval a).comp (line v d r hr) := by
  apply match_points
  · simp
  · simp [hr]
  · simp

theorem constant_factor [Infinite k] (r s : k) (hr : r*(r+1)+d = 0) (hs : s*(s+1)+d = 0)
    (a b : Tube v d)
    (h : ∀ F : Tube v d →ₐ[k] Polynomial k, F (P v d) = 1 → F (a*b) = F (X v d)) :
    line v d r hr a = line v d s hs a := by
  apply glue r s _ _ a b
  intro c hc
  refine ⟨link v d c hc, link_line v d c r hc hr, link_line v d c s hc hs, ?_⟩
  unfold link
  rw [h _ (point_p _ _ _ _ _ _), point_x]

end

end ZariskiCancellationCharZeroDimThree.Compression
