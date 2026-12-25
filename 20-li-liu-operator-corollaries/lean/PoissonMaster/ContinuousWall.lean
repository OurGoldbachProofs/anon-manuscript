import PoissonMaster.SchurAssembly
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set
namespace PoissonMaster
namespace Schur

def shape (p : Layer) (t : ℝ) := p.c+p.g t

theorem shape_integrable {p : Layer} (hp : Regular p) :
    IntervalIntegrable (fun t => shape p t ^ 2) volume (-p.r) p.r := by
  have he : (fun t => shape p t^2) = fun t => p.c^2+2*p.c*p.g t+p.g t^2 := by
    ext t; unfold shape; ring
  rw [he]
  exact (intervalIntegrable_const.add (hp.lin.const_mul _)).add hp.sq

theorem transport_shape (p : Layer) (x t : ℝ) :
    transport (shape p) x t = p.c + transport p.g x t := by
  unfold shape transport; ring

def noPenalty (κ : ℝ) (p : Layer) (f : ℝ → Layer) :=
  κ * (p.r*p.c)^2 + (∫ x in 0..p.r, outgoing p f x)

def paid (c : ℝ) (p : Layer) := p.s/c * mass p

structure WallStep (p : Layer) (f : ℝ → Layer) : Prop where
  regular : Regular p
  add : ∀ x ∈ Ioo 0 p.r, (f x).s = p.s+x
  next : ∀ x ∈ Ioo 0 p.r, Regular (f x)
  prod : ∀ x ∈ Ioo 0 p.r, IntervalIntegrable
    (fun t => (p.c+transport p.g x t)*((f x).c+(f x).g t)) volume (-(p.r-x)) (p.r-x)
  edgeInt : IntervalIntegrable (outgoing p f) volume 0 p.r
  sqInt : IntervalIntegrable (fun x => x^2 * mass (f x)) volume 0 p.r

theorem wall_edge {p : Layer} {f : ℝ → Layer} {κ x : ℝ}
    (hk : 0 < κ) (h : WallStep p f) (hx : x ∈ Ioo 0 p.r) :
    outgoing p f x ≤ wall κ * shiftedMean p.r (fun t => shape p t^2) x +
      x^2 * mass (f x)/wall κ := by
  have hg := shape_integrable h.regular
  have hi := shape_integrable (h.next x hx)
  have he : (f x).r = p.r-x := by unfold Layer.r; rw [h.add x hx]; ring
  rw [he] at hi
  have hs := shift_integrable hg hx.1.le hx.2.le
  have hm := intervalIntegral.integral_mono_on (show -(p.r-x) ≤ p.r-x by linarith [hx.2])
    ((h.prod x hx).const_mul (2*x)) ((hs.const_mul (wall κ)).add (hi.const_mul (x^2/wall κ)))
    (by
      intro t _
      have hl := mul_le_mul_of_nonneg_left (young (shape p (t+x)) (shape (f x) t) x κ hx.1 hk)
        hx.1.le
      have hr := mul_le_mul_of_nonneg_left (young (shape p (t-x)) (shape (f x) t) x κ hx.1 hk)
        hx.1.le
      have hc := (wallRoot κ hk).1
      have hx' := hx.1
      field_simp at hl hr ⊢
      unfold shape transport at *
      linarith only [hl,hr])
  rw [intervalIntegral.integral_add (hs.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm
  unfold outgoing edgeValue
  rw [mass_eq (h.next x hx),energy,he,shiftedMean_eq hg hx.1.le hx.2.le]
  unfold shape at *
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

theorem paid_debit {p : Layer} {f : ℝ → Layer} (h : WallStep p f) (c : ℝ) :
    debit (paid c) p f = ∫ x in 0..p.r, x^2 * mass (f x)/c := by
  have hr : 0 < p.r := sub_pos.mpr h.regular.range.2
  unfold debit
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hr.le]
  have he : ∀ᵐ x : ℝ ∂volume, x ≠ p.r := by simp [ae_iff]
  filter_upwards [he] with x hne hx
  have hx' : x ∈ Ioo 0 p.r := ⟨hx.1,lt_of_le_of_ne hx.2 hne⟩
  have hv : 0 < p.s+x := add_pos_of_nonneg_of_pos h.regular.range.1 hx'.1
  unfold paid
  rw [h.add x hx']
  field_simp

theorem wall_step {p : Layer} {f : ℝ → Layer} {κ : ℝ} (hk : 0 < κ) (h : WallStep p f) :
    noPenalty κ p f + receive (paid (wall κ)) p f ≤
      (1/wall κ)*mass p + debit (paid (wall κ)) p f := by
  have hr : 0 < p.r := sub_pos.mpr h.regular.range.2
  obtain ⟨hs,he⟩ := shift_unweighted hr.le (shape_integrable h.regular)
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo hr.le h.edgeInt
    ((hs.const_mul (wall κ)).add (h.sqInt.div_const (wall κ))) (fun _ hx => wall_edge hk h hx)
  rw [intervalIntegral.integral_add (hs.const_mul _) (h.sqInt.div_const _),
    intervalIntegral.integral_const_mul,he,← paid_debit h] at hu
  have hm : (∫ t in -p.r..p.r, shape p t ^ 2)/2 = mass p := (mass_eq h.regular).symm
  rw [hm] at hu
  have he' : receive (paid (wall κ)) p f = p.s/wall κ * mass p := by
    unfold receive paid
    split
    · rename_i hz; rw [hz,zero_div,zero_mul]
    · rfl
  have hmean : (p.r*p.c)^2 ≤ p.r*mass p := by
    have hg : 0 ≤ energy p.r p.g :=
      div_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
        (by norm_num)
    unfold mass
    linarith only [mul_nonneg hr.le hg]
  have hw : κ*p.r + p.s/wall κ + wall κ*p.r/2 = 1/wall κ := budget κ p.s hk
  rw [he']
  unfold noPenalty
  linarith only [hu, mul_le_mul_of_nonneg_left hmean hk.le,congrArg (fun v => v*mass p) hw]

/-- The continuous upper estimate on the labelled simplices, including layer zero. -/
theorem continuousWall {F : Family} {κ : ℝ} (hk : 0 < κ)
    (h : Symmetric F)
    (ht : ∀ (n : ℕ) (z : Coord n), z ∈ simplex n → WallStep (F n z) (nextLayer F n z))
    (hg : Converges F volumeMass) (ha : Converges F (noPenalty κ))
    (hi : Converges F (receive (paid (wall κ)))) :
    series F (noPenalty κ) ≤ series F volumeMass / wall κ := by
  rw [div_eq_inv_mul,← one_div]
  exact assembly h hg ha hi (fun n z hz => wall_step hk (ht n z hz))

end Schur
end PoissonMaster
