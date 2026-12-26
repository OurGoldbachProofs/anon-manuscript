import TwistCompatibility.Genus2.PadicGeneral.DivClass

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Polynomial

variable {R : Type*} [CommRing R]

def series (g z a b c d : R) :=
  128*g^4 + 64*g^3*(z*a+z^2*b+z^3*c+z^4*d) -
    16*g^2*(z^2*a^2+2*z^3*a*b+z^4*(b^2+2*a*c)) +
    8*g*(z^3*a^3+3*z^4*a^2*b) - 5*z^4*a^4

theorem first (g y z : R) (hy : z ∣ y-1) :
    let t := g*(y^2-1)
    z^5 ∣ 128*g^4*y-(128*g^4+64*g^3*t-16*g^2*t^2+8*g*t^3-5*t^4) := by
  intro t
  apply (pow_dvd_pow_of_dvd hy 5).trans
  refine ⟨g^4*(5*y^3+25*y^2+47*y+35),?_⟩
  unfold t
  ring

theorem truncate (g z a b c d e : R) :
    let l := d+z*e
    let w := c+z*l
    let v := b+z*w
    let t := z*(a+z*v)
    z^5 ∣ 128*g^4+64*g^3*t-16*g^2*t^2+8*g*t^3-5*t^4-series g z a b c d := by
  intro l w v t
  have h1 : z^5 ∣ t-(z*a+z^2*b+z^3*c+z^4*d) := ⟨e,by unfold t v w l; ring⟩
  have h2 : z^5 ∣ t^2-(z^2*a^2+2*z^3*a*b+z^4*(b^2+2*a*c)) :=
    ⟨2*a*l+2*b*w+z*w^2,by unfold t v; rw [show c = w-z*l by unfold w; ring]; ring⟩
  have h3 : z^5 ∣ t^3-(z^3*a^3+3*z^4*a^2*b) :=
    ⟨3*a^2*w+3*a*v^2+z*v^3,by unfold t; rw [show b = v-z*w by unfold v; ring]; ring⟩
  have h4 : z^5 ∣ t^4-z^4*a^4 :=
    ⟨4*a^3*v+6*z*a^2*v^2+4*z^2*a*v^3+z^3*v^4,by unfold t; ring⟩
  have h := dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_right h1 (64*g^3))
    (dvd_mul_of_dvd_right h2 (16*g^2))) (dvd_mul_of_dvd_right h3 (8*g)))
    (dvd_mul_of_dvd_right h4 5)
  convert h using 1
  unfold series
  ring

theorem approximation (g y z a b c d e : R) (hy : z ∣ y-1)
    (he : g*(y^2-1) = z*(a+z*(b+z*(c+z*(d+z*e))))) :
    z^5 ∣ 128*g^4*y-series g z a b c d := by
  have hh := first g y z hy
  dsimp only at hh
  rw [he] at hh
  simpa only [sub_add_sub_cancel] using dvd_add hh (truncate g z a b c d e)

theorem obstruction (g y z a b c d : R) (h : 128*g^4*y = series g z a b c d)
    (hg : IsCoprime g z) (ha : IsCoprime g a) : g ∣ 5 := by
  apply (hg.pow_right (n := 4)).dvd_of_dvd_mul_right
  apply (ha.pow_right (n := 4)).dvd_of_dvd_mul_right
  refine ⟨128*g^3 + 64*g^2*(z*a+z^2*b+z^3*c+z^4*d) -
    16*g*(z^2*a^2+2*z^3*a*b+z^4*(b^2+2*a*c)) +
    8*(z^3*a^3+3*z^4*a^2*b) - 128*g^3*y,?_⟩
  unfold series at h
  linear_combination h

variable {K : Type*} [Field K] {g z : K[X]}

theorem approx_degree {a b c d : K[X]} {p : ℕ} (hp : 28 < p)
    (hg : g.natDegree ≤ 8) (hz : z.natDegree = p)
    (ha : a.natDegree ≤ 7) (hb : b.natDegree ≤ 6) (hc : c.natDegree ≤ 5)
    (hd : d.natDegree ≤ 4) : (series g z a b c d).natDegree < 5*p := by
  unfold series
  compute_degree!
  omega

theorem taylor_expansion (g z : K[X]) (hg : g.natDegree ≤ 8) :
    ∃ e : K[X], g.comp (z+X)-g = z*(derivative g+z*(hasseDeriv 2 g+
      z*(hasseDeriv 3 g+z*(hasseDeriv 4 g+z*e)))) := by
  have he : ∀ h : K[X], eval X (h.map (C : K →+* K[X])) = h := by
    intro h
    rw [eval_map]; exact comp_X
  have hl : (taylor X (g.map (C : K →+* K[X]))).natDegree < 9 := by
    rw [natDegree_taylor]
    exact (natDegree_map_le.trans hg).trans_lt (by decide)
  have h := congrArg (eval z) (as_sum_range_C_mul_X_pow' _ hl)
  rw [taylor_eval,eval_map] at h
  change g.comp (z+X) = _ at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,eval_add,eval_mul,eval_C,
    eval_pow,eval_X,taylor_coeff,hasseDeriv_map,he,hasseDeriv_zero',hasseDeriv_one'] at h
  refine ⟨hasseDeriv 5 g + z*(hasseDeriv 6 g + z*(hasseDeriv 7 g + z*hasseDeriv 8 g)),?_⟩
  rw [h]
  ring

end TwistCompatibility.Genus2.MumfordV6.Residue
