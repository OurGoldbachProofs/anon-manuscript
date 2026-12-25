import TwistCompatibility.Elliptic.Mixed.GaussianSupport
import TwistCompatibility.Elliptic.Mixed.Twisted

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Gaussian

attribute [local instance] noSquare

/-- Representatives before completion. -/
def integral (a : V) : GaussianInt :=
  (if a.1 = 0 then 1 else j) * (if a.2 = 0 then 1 else π₂)

theorem complete_integral (a : V) : completion (integral a) = rep a := by
  have hj : completion j = i := by ext <;> simp [completion,j,i]
  rw [integral,map_mul,apply_ite completion,apply_ite completion,π₂,map_add,map_one,hj,rep]

theorem integral_supported : ∀ a, integral a ≠ 0 ∧ evenAway (integral a) := by
  intro a
  have div : integral a ∣ 2 := by
    have e : ∀ a : V, integral a * (if a.1 = 0 then -j else -1) *
        (if a.2 = 0 then π₂^2 else π₂) = 2 := by decide +kernel
    exact ⟨_,(e a).symm.trans (mul_assoc _ _ _)⟩
  refine ⟨ne_zero_of_dvd_ne_zero (by decide +kernel : (2:GaussianInt) ≠ 0) div,?_⟩
  intro q _ hq
  rw [multiplicity_eq_zero_of_not_dvd (fun h => hq (dvd_trans h div))]
  exact dvd_zero _

theorem unit_shape {u : GaussianInt} (h : IsUnit u) :
    ∃ (a : F) (t : GaussianInt), u = (if a = 0 then 1 else j) * t^2 := by
  rcases four_units h with rfl|rfl|rfl|rfl
  · exact ⟨0,1,by decide +kernel⟩
  · exact ⟨0,j,by decide +kernel⟩
  · exact ⟨1,1,by decide +kernel⟩
  · exact ⟨1,j,by decide +kernel⟩

/-- Concretely, n/b represents a if (n/b) / integral(a) is a square in
the fraction field. -/
def represents (n b : GaussianInt) (a : V) : Prop :=
  ∃ s t : GaussianInt, s ≠ 0 ∧ t ≠ 0 ∧ n*t^2 = b*integral a*s^2

theorem fraction_exists {n b : GaussianInt} (hn : n ≠ 0) (hb : b ≠ 0)
    (he : evenAway (n*b)) : ∃ a, represents n b a := by
  obtain ⟨r,u,f,h⟩ := factorization (mul_ne_zero hn hb) (supported_of_even he)
  obtain ⟨g,v,hv⟩ := unit_shape u.isUnit
  rw [hv] at h
  have eq : n*b = integral (g,f)*(v*r)^2 := by
    rw [h]
    unfold integral
    dsimp only
    ring
  have h₀ : v*r ≠ 0 := by
    intro h₀
    rw [h₀,zero_pow (by decide : 2 ≠ 0),mul_zero] at eq
    exact mul_ne_zero hn hb eq
  exact ⟨(g,f),v*r,b,h₀,hb,by linear_combination b*eq⟩

theorem completion_ne {n : GaussianInt} (hn : n ≠ 0) : completion n ≠ 0 := by
  intro e
  have er := congrArg QuadraticAlgebra.re e
  have ei := congrArg QuadraticAlgebra.im e
  exact hn (Zsqrtd.ext (by simpa [completion] using er) (by simpa [completion] using ei))

theorem local_rep {n b : GaussianInt} {a : V} (hb : b ≠ 0) (h : represents n b a) :
    ∃ t : K, t ≠ 0 ∧ completion n / completion b = rep a * t^2 := by
  obtain ⟨s,t,hs,ht,h⟩ := h
  have e := congrArg completion h
  simp only [map_mul,map_pow,complete_integral] at e
  have ht' := completion_ne ht
  have hb' := completion_ne hb
  refine ⟨completion s / completion t,div_ne_zero (completion_ne hs) ht',?_⟩
  field_simp
  exact e

theorem square_twist (x t : K) (ht : t ≠ 0) : IsSquare (x*t^2) ↔ IsSquare x := by
  constructor
  · intro h
    have h' := h.div (show IsSquare (t^2) from ⟨_,sq _⟩)
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ ht)] at h'
  exact fun h => h.mul ⟨_,sq _⟩

theorem rep_difference (a b : V) : IsSquare (rep a * rep b) ↔ a = b := by
  have fold (x y : F) (v : K) :
      (if x = 0 then 1 else v) * (if y = 0 then 1 else v) =
        (if x-y = 0 then 1 else v) * (if x ≠ 0 ∧ y ≠ 0 then v else 1)^2 := by
    have bit : ∀ a : F, a = 0 ∨ a = 1 := by decide +kernel
    rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp [sq]
  let t := (if a.1 ≠ 0 ∧ b.1 ≠ 0 then i else 1) * (if a.2 ≠ 0 ∧ b.2 ≠ 0 then 1+i else 1)
  have hi : i ≠ 0 := by intro e; have h := i_squared; rw [e] at h; norm_num at h
  have hu : 1+i ≠ 0 := by
    intro e
    have h := congrArg QuadraticAlgebra.im e
    norm_num [i,QuadraticAlgebra.im_one] at h
  have ht : t ≠ 0 := by unfold t; split_ifs <;> simp [hi,hu]
  have e : rep a * rep b = rep (a-b)*t^2 := by
    unfold rep t
    rw [mul_mul_mul_comm,fold a.1 b.1,fold a.2 b.2,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [e,square_twist _ _ ht,infinity_class,sub_eq_zero]

theorem unique_fraction {n b : GaussianInt} (hn : n ≠ 0) (hb : b ≠ 0)
    (he : evenAway (n*b)) : ∃! a, represents n b a := by
  obtain ⟨a,ha⟩ := fraction_exists hn hb he
  refine ⟨a,ha,fun c hc => ?_⟩
  obtain ⟨u,_,hu⟩ := local_rep hb ha
  obtain ⟨v,hv,hv'⟩ := local_rep hb hc
  rw [← rep_difference,← square_twist _ _ hv]
  have e : rep c * rep a * v^2 = (rep a*u)^2 := by
    rw [mul_right_comm,← hv',hu]
    ring
  exact ⟨_,e.trans (sq _)⟩

end TwistCompatibility.Elliptic.Mixed.Gaussian
