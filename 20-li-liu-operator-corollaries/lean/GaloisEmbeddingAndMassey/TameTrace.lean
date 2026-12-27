import GaloisEmbeddingAndMassey.Cochains

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.TameTrace

open Cohomology

variable {G F : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [Field F]

/-- A normalized Frobenius annihilates all characters. -/
def First (y : G) (F : Type*) [Field F] : Prop :=
  ∀ f : C1 G F, Closed f → f y = 0

/-- This version of the degree-two test is local to one Frobenius. -/
def Second (y : G) (F : Type*) [Field F] : Prop :=
  ∀ a b c d u : C1 G F, Closed a → Closed b → Closed c → Closed d →
    δ u = cup a b + cup c d → u y = 0

theorem Second.pair {y : G} (h : Second y F) {a b u : C1 G F}
    (ha : Closed a) (hb : Closed b) (e : δ u = cup a b) : u y = 0 := by
  apply h a b 0 0 u ha hb (map_zero δ) (map_zero δ)
  rw [e]
  apply LocallyConstant.ext
  rintro ⟨g,k⟩
  simp [cup_eval]

theorem eq_at {y : G} (h : First y F) {u v : C1 G F} (e : δ u = δ v) :
    u y = v y := by
  exact sub_eq_zero.mp (h (u-v) (by unfold Closed; rw [map_sub,e,sub_self]))

theorem eq_third {y : G} (h : Second y F) {a c u v r u' v' r' : C1 G F}
    (ha : Closed a) (hc : Closed c) (hu : δ u = δ u') (hv : δ v = δ v')
    (hr : δ r = cup a v + cup u c) (hr' : δ r' = cup a v' + cup u' c) :
    r y = r' y := by
  apply sub_eq_zero.mp
  apply h a (v-v') (u-u') c (r-r') ha
    (by unfold Closed; rw [map_sub,hv,sub_self])
    (by unfold Closed; rw [map_sub,hu,sub_self]) hc
  rw [map_sub,hr,hr']
  apply LocallyConstant.ext
  rintro ⟨g,k⟩
  simp only [LocallyConstant.add_apply,LocallyConstant.sub_apply,cup_eval]
  ring

theorem eval {u : C1 G F} {z : C2 G F} (e : δ u = z) (x y : G) :
    u (x*y) = u x + u y + z (x,y) := by
  have f := congrArg (fun w : C2 G F => w (x,y)) e
  change δ u (x,y) = z (x,y) at f
  rw [δ_eval] at f
  linear_combination f

theorem linear_powers {u : C1 G F} {z : C2 G F} (e : δ u = z) (t : G)
    (van : ∀ g, z (t,g) = 0) (n : ℕ) : u (t^n) = (n:F) * u t := by
  induction n with
  | zero =>
    have f := eval e t 1
    rw [mul_one,van] at f
    rw [pow_zero,Nat.cast_zero,zero_mul]
    linear_combination -f
  | succ n ih =>
    rw [pow_succ',eval e,van,ih,Nat.cast_succ]
    ring

theorem quadratic_powers {u : C1 G F} {z : C2 G F} (e : δ u = z) (t : G)
    (k : F) (van : ∀ n : ℕ, z (t^n,t) = (n:F) * k) (n : ℕ) :
    u (t^n) = (n:F) * u t + (n.choose 2 : F) * k := by
  induction n with
  | zero =>
    have f := eval e (t^0) t
    rw [van,pow_zero,one_mul,Nat.cast_zero,zero_mul] at f
    simp only [pow_zero,Nat.choose_zero_succ,Nat.cast_zero,zero_mul,add_zero]
    linear_combination -f
  | succ n ih =>
    rw [pow_succ,eval e,van,ih,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    ring

/-- No choice of either intermediate entry can remove the terminal trace. -/
theorem strict_triple {y t : G} {q : ℕ} (tame : y*t = t^q*y) (hq : (q:F) = 1)
    (h₂ : (q.choose 2 : F) = 0) (hy : First y F) {a b c u₀ : C1 G F}
    (ha : Closed a) (hc : Closed c) (at₀ : a t = 0) (ct : c t = 1)
    (e₀ : δ u₀ = cup a b) (nonzero : u₀ y ≠ 0)
    (u v : C1 G F) (eu : δ u = cup a b) :
    ¬ Exact (cup a v + cup u c) := by
  rintro ⟨z,ez⟩
  have up := linear_powers eu t (fun g => by simp [cup_eval,at₀])
  have ap := linear_powers ha t (fun _ => rfl)
  have zp := quadratic_powers ez t (u t) (fun n => by
    simp only [LocallyConstant.add_apply,cup_eval,up,ap,at₀,mul_zero,zero_mul,ct,mul_one,zero_add])
  have e := eval ez y t
  rw [tame,eval ez,zp,hq,h₂] at e
  simp only [LocallyConstant.add_apply,cup_eval,ct,hy a ha,hy c hc,ap,up,at₀,zero_mul,mul_zero,
    one_mul,mul_one,add_zero,zero_add] at e
  exact nonzero (by rw [← eq_at hy (eu.trans e₀.symm)]; linear_combination -e)

/-- No assumption is made on the other end of the defining system.
A single normalized Frobenius, tested through degree two, is enough. -/
theorem strict_four {y t : G} {q : ℕ} (tame : y*t = t^q*y) (hq : (q:F) = 1)
    (h₂ : (q.choose 2 : F) = 0) (hy : First y F) (hy' : Second y F)
    {a b c d u₀ v₀ r₀ : C1 G F}
    (ha : Closed a) (hb : Closed b) (hc : Closed c) (hd : Closed d)
    (at₀ : a t = 0) (ct₀ : c t = 0) (dt : d t = 1)
    (e₀ : δ u₀ = cup a b) (f₀ : δ v₀ = cup b c)
    (h₀ : δ r₀ = cup a v₀ + cup u₀ c) (nonzero : r₀ y ≠ 0)
    (u v w r s : C1 G F) (eu : δ u = cup a b) (ev : δ v = cup b c)
    (ew : δ w = cup c d) (er : δ r = cup a v + cup u c) :
    ¬ Exact (cup a s + cup u w + cup r d) := by
  rintro ⟨z,ez⟩
  have up := linear_powers eu t (fun g => by simp [cup_eval,at₀])
  have ap := linear_powers ha t (fun _ => rfl)
  have rp (n : ℕ) : r (t^n) = (n:F) * r t := by
    simpa only [mul_zero,add_zero] using quadratic_powers er t 0 (fun m => by
      simp only [LocallyConstant.add_apply,cup_eval,ap,at₀,ct₀,mul_zero,zero_mul,zero_add]) n
  have zp := quadratic_powers ez t (u t * w t + r t) (fun n => by
    simp only [LocallyConstant.add_apply,cup_eval,up,ap,rp,at₀,dt]
    ring)
  have e := eval ez y t
  rw [tame,eval ez,zp,hq,h₂] at e
  simp only [LocallyConstant.add_apply,cup_eval,dt,hy a ha,hy d hd,hy'.pair ha hb eu,
    hy'.pair hc hd ew,ap,at₀,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add] at e
  apply nonzero
  rw [← eq_third hy' ha hc (eu.trans e₀.symm) (ev.trans f₀.symm) er h₀]
  linear_combination -e

/-- Trace coordinates for a triple obstruction and for its two possible
correction terms. The last coordinate corresponds to the auxiliary place. -/
def residual (l r u v p q x y : F) : F × F × F :=
  (l + v*p, r + u*q, u*x + v*y)

theorem auxiliary_odd (l r p q : F) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ u v, residual l r u v p q 0 0 = (0,0,0) := by
  refine ⟨-r/q,-l/p,?_⟩
  simp [residual,div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hq]

theorem auxiliary_binary (l r : ZMod 2) (h : l+r = 0) :
    ∃ u v, residual l r u v 1 1 1 1 = (0,0,0) := by
  refine ⟨-r,-l,?_⟩
  simp [residual,CharTwo.add_self_eq_zero,add_comm r l,h]

/-- The correction preserves both lower entries. Detection is only required
on the affine family of cocycles obtained by this change of primitives. -/
theorem corrected {a b c u v f : C1 G F} (eu : δ u = cup a b) (ev : δ v = cup b c)
    (hf : Closed f) {l r p q x y : F}
    (detect : ∀ i j : F, residual l r i j p q x y = (0,0,0) →
      Exact (cup a (v + j • f) + cup (u + i • f) c))
    (solve : ∃ i j, residual l r i j p q x y = (0,0,0)) :
    ∃ u' v', δ u' = cup a b ∧ δ v' = cup b c ∧ Exact (cup a v' + cup u' c) := by
  obtain ⟨i,j,h⟩ := solve
  have zero (k : F) : δ (k • f) = 0 := by
    apply (closed_iff _).mpr
    intro g t
    simp only [LocallyConstant.smul_apply, (closed_iff _).mp hf, smul_add]
  exact ⟨u + i • f,v + j • f, by rw [map_add,zero,add_zero,eu],
    by rw [map_add,zero,add_zero,ev], detect i j h⟩

end GaloisEmbeddingAndMassey.TameTrace
