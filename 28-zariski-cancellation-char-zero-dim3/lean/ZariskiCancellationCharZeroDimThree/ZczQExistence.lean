import ZariskiCancellationCharZeroDimThree.ZczQFactor
import ZariskiCancellationCharZeroDimThree.ZczJGlue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k : Type} [Field k]
variable {φ : A k →ₐ[k] Polynomial (A k)} {N e r s : ℕ} {a : A k}

def Good (φ : A k →ₐ[k] Polynomial (A k)) (N e : ℕ) : Prop :=
  ∀ a, Danielewski.Extends fun u : kˣ => curve φ N e u a

theorem good_generators
    (hx : Danielewski.Extends fun u => curve φ N e u (x k))
    (hy : Danielewski.Extends fun u => curve φ N e u (y k))
    (hz : Danielewski.Extends fun u => curve φ N e u (z k))
    (ht : Danielewski.Extends fun u => curve φ N e u (t k)) : Good φ N e := by
  intro a
  refine inductionA k (fun b => Danielewski.Extends fun u => curve φ N e u b)
    ?_ hx hy hz ht ?_ ?_ a
  · intro c
    simp only [AlgHom.commutes]
    exact Danielewski.extends_const _
  · intro b c hb hc
    simpa only [map_add] using Danielewski.extends_add hb hc
  · intro b c hb hc
    simpa only [map_mul] using Danielewski.extends_mul hb hc

theorem coeff_late (hφ : IsExpMap φ) (ha : Track N r s a) (i : ℕ) :
    ∃ n : ℕ, ∀ e ≥ n, Danielewski.Extends fun u : kˣ => (curve φ N e u a).coeff i := by
  by_cases hi : i = 0
  · subst i
    refine ⟨0, fun e _ => ⟨Polynomial.C a, fun u => ?_⟩⟩
    change _ = (curve φ N e u a).coeff 0
    rw [Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero, curve, scaled_zero hφ]
  obtain ⟨m,q,hq⟩ := weight_orbit ((φ a).coeff i)
  refine ⟨N*m+r, fun e he => ?_⟩
  have hle : r+N*m ≤ s+e*i := by
    have hx := Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hi)
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨Polynomial.X^j * q.comp (Polynomial.X^N), fun u => ?_⟩
  apply ((Danielewski.scalar_unit (A k) u).pow r).mul_right_inj.mp
  rw [curve_formula φ ha, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, ← scale_scalar_pow u N, hq]
  change sc u^r * (sc u^j * (sc (u^N)^m * _)) = _
  rw [sc_pow, hj, pow_add, pow_add, pow_mul]
  ring

theorem generator_late (hφ : IsExpMap φ) (ha : Track N r s a) :
    ∃ n : ℕ, ∀ e ≥ n, Danielewski.Extends fun u => curve φ N e u a := by
  choose m hm using coeff_late hφ ha
  let d := (φ a).natDegree
  refine ⟨(Finset.range (d+1)).sup m, fun e he =>
    glue_coeffs _ d (curve_bound φ ha e) (fun i hi => hm i e ?_)⟩
  exact le_trans (Finset.le_sup (f := m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) he

theorem good_exists (hφ : IsExpMap φ) (N : ℕ) : ∃ e, Good φ N e := by
  obtain ⟨a,ha⟩ := generator_late hφ (track_x k N)
  obtain ⟨b,hb⟩ := generator_late hφ (track_y k N)
  obtain ⟨c,hc⟩ := generator_late hφ (track_z k N)
  obtain ⟨d,hd⟩ := generator_late hφ (track_t k N)
  exact ⟨a+b+c+d, good_generators (ha _ (by omega)) (hb _ (by omega))
    (hc _ (by omega)) (hd _ (by omega))⟩

end

end ZariskiCancellationCharZeroDimThree.Asanuma
