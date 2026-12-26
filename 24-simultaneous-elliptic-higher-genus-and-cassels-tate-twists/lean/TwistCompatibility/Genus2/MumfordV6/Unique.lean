import TwistCompatibility.Genus2.MumfordV6.Reduction

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6

open Polynomial PadicGeneral.Mumford Relation
open scoped Classical

variable {K : Type*} [Field K] {f u v w z t a b c i j k U V V' U' : K[X]}

theorem common_greatest (hu : u = t*a) (hw : w = t*b) (hc : z = t*c)
    (h1 : i*a+j*b+k*c = 1) {s : K[X]} (hs : s ∣ u) (hs' : s ∣ w) (hs'' : s ∣ z) :
    s ∣ t := by
  have he : t = i*u+j*w+k*z := by
    rw [hu,hw,hc]
    linear_combination -t*h1
  rw [he]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right hs' _))
    (dvd_mul_of_dvd_right hs'' _)

theorem remainder_eq (hu : u.Monic) (h : u ∣ v-z) : v %ₘ u = z %ₘ u := by
  have hh := dvd_add (dvd_modByMonic_sub v u) (dvd_sub h (dvd_modByMonic_sub z u))
  rw [show v %ₘ u - v + (v-z-(z %ₘ u-z)) = v %ₘ u - z %ₘ u by ring] at hh
  by_contra he
  exact (not_lt.mpr (degree_le_of_dvd hh (sub_ne_zero.mpr he)))
    ((degree_sub_le _ _).trans_lt (max_lt (degree_modByMonic_lt _ hu) (degree_modByMonic_lt _ hu)))

/-- Bézout coefficients are immaterial, including when the residual
abscissas still share a common factor. -/
theorem compose_unique (hu : u.Monic) (hw : w.Monic) (hv : u ∣ v^2-f)
    (hz : w ∣ z^2-f) (h : Compose f u v w z U V) (h' : Compose f u v w z U' V') :
    U = U' ∧ V %ₘ U = V' %ₘ U' := by
  have hm := (compose_valid hu hw hv hz h).1
  obtain ⟨t,a,b,c,i,j,k,ht,ha,hb,hc,h1,he,hl⟩ := h
  obtain ⟨s,A,B,C,I,J,L,hs,hA,hB,hC,h2,hE,hn⟩ := h'
  have eqt : t = s := eq_of_monic_of_associated ht hs (associated_of_dvd_dvd
    (common_greatest hA hB hC h2 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩)
    (common_greatest ha hb hc h1 ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩))
  subst s
  have eqA := mul_left_cancel₀ ht.ne_zero (ha.symm.trans hA)
  have eqB := mul_left_cancel₀ ht.ne_zero (hb.symm.trans hB)
  have eqC := mul_left_cancel₀ ht.ne_zero (hc.symm.trans hC)
  subst A B C U U' u w
  obtain ⟨h₁,h₂,h₃,_⟩ := interpolate_product ht hv hz hc h1 hl
  obtain ⟨k₁,k₂,k₃,_⟩ := interpolate_product ht hv hz hc h2 hn
  have hu' := dvd_sub h₁ k₁
  have hw' := dvd_sub h₂ k₂
  have hc' := dvd_sub h₃ k₃
  rw [sub_sub_sub_cancel_right] at hu' hw' hc'
  rw [hc,← mul_sub,mul_assoc, mul_dvd_mul_iff_left ht.ne_zero] at hc'
  refine ⟨rfl,remainder_eq hm ?_⟩
  rw [← one_mul (V-V'),← h1,add_mul,add_mul,mul_assoc,mul_assoc j,mul_assoc k]
  exact dvd_add (dvd_add
    (dvd_mul_of_dvd_right (mul_dvd_mul_left a hw') _)
    (dvd_mul_of_dvd_right (by rw [mul_comm b]; exact mul_dvd_mul_right hu' b) _))
    (dvd_mul_of_dvd_right hc' _)

theorem step_unique {p q : K[X] × K[X]} (h : Step f (u,v) p) (k : Step f (u,z) q)
    (hmod : v %ₘ u = z %ₘ u) : p = q := by
  obtain ⟨hu,_,hp,_,hv,c,hc,he⟩ := h
  obtain ⟨_,_,hq,_,hz,d,_,he'⟩ := k
  change p.2 = -(v %ₘ u) at hv
  change q.2 = -(z %ₘ u) at hz
  change (v %ₘ u)^2 - f = C c * (u*p.1) at he
  change (z %ₘ u)^2 - f = C d * (u*q.1) at he'
  rw [hmod,he'] at he
  have ht := congrArg leadingCoeff he
  rw [leadingCoeff_mul,leadingCoeff_C,(hu.mul hq).leadingCoeff,mul_one,
    leadingCoeff_mul,leadingCoeff_C,(hu.mul hp).leadingCoeff,mul_one] at ht
  subst d
  have heq := mul_left_cancel₀ (C_ne_zero.mpr hc) he
  exact Prod.ext (mul_left_cancel₀ hu.ne_zero heq).symm (by rw [hv,hz,hmod])

theorem reduces_unique {D E : Pair f} (h : Reduces u v D) (h' : Reduces u z E)
    (hmod : v %ₘ u = z %ₘ u) : D = E := by
  induction u using (measure (fun g : K[X] => g.natDegree)).wf.induction generalizing v z with
  | h u ih =>
    obtain ⟨a,ha,hD⟩ := h
    obtain ⟨b,hb,hE⟩ := h'
    rcases ha.cases_head with eq|⟨p,hp,hr⟩
    · obtain ⟨h1,h2⟩ := Prod.mk.inj eq
      subst u v
      rcases hb.cases_head with eq'|⟨q,hq,_⟩
      · obtain ⟨h3,h4⟩ := Prod.mk.inj eq'
        subst z
        have he : D.v = E.v := by rw [hD,hE,hmod,h3]
        cases D
        cases E
        congr
      exact (not_lt.mpr D.small hq.2.1).elim
    rcases hb.cases_head with eq'|⟨q,hq,hs⟩
    · obtain ⟨h1,_⟩ := Prod.mk.inj eq'
      subst u
      exact (not_lt.mpr E.small hp.2.1).elim
    have he := step_unique hp hq hmod
    subst q
    exact ih p.1 hp.2.2.2.1 ⟨a,hr,hD⟩ ⟨b,hs,hE⟩ rfl

theorem sum_unique {P Q D E : Pair f} (h : Sum P Q D) (h' : Sum P Q E) : D = E := by
  obtain ⟨U,V,hc,hr⟩ := h
  obtain ⟨U',V',hc',hr'⟩ := h'
  obtain ⟨rfl,hm⟩ := compose_unique P.monic Q.monic P.on_curve Q.on_curve hc hc'
  exact reduces_unique hr hr' hm

theorem sum_iff (hf : f.natDegree = 5) (P Q R : Pair f) :
    Sum P Q R ↔ compose_reduce hf P Q = R :=
  ⟨sum_unique (compose_reduce_spec hf P Q),fun he => he ▸ compose_reduce_spec hf P Q⟩

end TwistCompatibility.Genus2.MumfordV6
