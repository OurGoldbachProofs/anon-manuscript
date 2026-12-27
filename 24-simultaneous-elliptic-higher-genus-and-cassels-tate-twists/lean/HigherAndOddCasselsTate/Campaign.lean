import HigherAndOddCasselsTate.Relations
import HigherAndOddCasselsTate.ShortWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate
namespace Campaign
open Finset LinearMap Module Window Real
abbrev F := ZMod 2
abbrev Vec (m : ℕ) := Fin m → F

structure State where
  d : ℕ
  form : LinearMap.BilinForm F (Vec d)
  alternating : Alt form

structure Move (A B : State) (m : ℕ) where
  p : Vec B.d →ₗ[F] Vec A.d
  eval : Vec A.d →ₗ[F] Vec m
  weil : LinearMap.BilinForm F (Vec m)
  reg : Function.Injective weil
  onto : Function.Surjective p
  new : finrank F (ker p) = m
  cover : ∀ v, ∃ x ∈ ker A.form, eval x = v
  law : ∀ x y, B.form x y = A.form (p x) (p y) + weil (eval (p x)) (eval (p y))

def target (A : State) (m t : ℕ) :=
  A.d = m+1+2*t ∧ rk A.form = 2*t

theorem step {A B : State} {g t : ℕ} (α : Move A B (2*g)) (a : target A (2*g) t) :
    target B (2*g) (t+g) := by
  obtain ⟨r,_⟩ := Growth.residual _ _ _ _ _ A.alternating α.reg α.onto α.cover α.law
  have p := α.p.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr α.onto,finrank_top,α.new,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at p
  rw [finrank_pi,Fintype.card_fin] at r
  unfold target at *
  omega

structure Box (M : ℕ) where
  N : ℕ
  degree : ℕ
  density : ℝ
  X : ℕ
  test : ℕ → Prop
  positive : 0 < density
  start : 2 ≤ X
  large : (1000 * (degree:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ)
  quota : (M:ℝ) ≤ density * X / (2 * log (2*X:ℝ))
  endpoints : Endpoints N degree X density test

variable {M g : ℕ}

noncomputable def choices (W : Box M) := interval W.N W.test W.X

theorem many (W : Box M) : M ≤ (choices W).card := by
  exact_mod_cast (W.quota.trans (lower _ _ _ _ _ W.start W.positive W.large W.endpoints))

def bundle (Q : Finset ℕ) (L : ℕ → Finset (List ℕ)) :=
  Q.biUnion (fun q => (L q).image (List.cons q))

theorem distinct (Q : Finset ℕ) (L : ℕ → Finset (List ℕ)) :
    (bundle Q L).card = ∑ q ∈ Q, (L q).card := by
  unfold bundle
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (fun a b h => (List.cons.inj h).2)
  intro a _ b _ ne
  rw [Function.onFun,disjoint_left]
  intro l ha hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,hy⟩ := mem_image.mp hb
  exact ne (List.cons.inj hy.symm).1

structure Route (A : ℕ → State) (g M : ℕ) where
  live : ℕ → Prop
  window : ℕ → Box M
  exclude : ∀ a, live a → ∀ q, q ∣ a → q ∣ (window a).N
  next : ∀ a, live a → ∀ q, q.Prime → ¬ q ∣ (window a).N → (window a).test q →
    live (a*q) ∧ Nonempty (Move (A a) (A (a*q)) (2*g))

def walk (W : ℕ → Box M) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, q::l => (W a).X < q ∧ q ≤ 2*(W a).X ∧ q.Prime ∧ ¬ q ∣ a ∧ walk W (a*q) l

theorem grow {A : ℕ → State} (R : Route A g M) (r a u : ℕ)
    (live : R.live a) (start : target (A a) (2*g) u) :
    ∃ L : Finset (List ℕ), M^r ≤ L.card ∧
      ∀ l ∈ L, l.length = r ∧ walk R.window a l ∧ target (A (a*l.prod)) (2*g) (u+r*g) := by
  induction r generalizing a u with
  | zero =>
    refine ⟨{[]},by simp,?_⟩
    intro l hl
    obtain rfl := mem_singleton.mp hl
    simpa [walk] using start
  | succ r ih =>
    have recStep (q : ℕ) (h : q ∈ choices (R.window a)) :
        ∃ L : Finset (List ℕ), M^r ≤ L.card ∧ ∀ l ∈ L, l.length = r ∧
        walk R.window (a*q) l ∧ target (A ((a*q)*l.prod)) (2*g) (u+g+r*g) := by
      obtain ⟨_,_,p,e,c⟩ := (member _ _ _ _).mp h
      obtain ⟨v,⟨m⟩⟩ := R.next _ live q p e c
      exact ih _ _ v (step m start)
    choose! L hL using recStep
    refine ⟨bundle (choices (R.window a)) L,?_,?_⟩
    · rw [distinct,pow_succ']
      apply le_trans (Nat.mul_le_mul_right _ (many _))
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun q hq => (hL q hq).1
    intro l hl
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq'
    obtain ⟨len,path,done⟩ := (hL q hq).2 v hv
    obtain ⟨lo,hi,p,e,_⟩ := (member _ _ _ _).mp hq
    refine ⟨by simp [len],⟨lo,hi,p,fun d => e (R.exclude _ live _ d),path⟩,?_⟩
    rw [List.prod_cons,← mul_assoc,show u+(r+1)*g = u+g+r*g by ring]
    exact done

end Campaign

end HigherAndOddCasselsTate
