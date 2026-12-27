import ClassGroupRedeiLifting.ShortWindow
import ClassGroupRedeiLifting.Coupling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Campaign
open Window Coupling Finset Real LinearMap Module

structure System where
  n : ℕ
  m : ℕ
  map : (Fin n → F) →ₗ[F] (Fin m → F)

noncomputable def size (S : System) := finrank F (ker S.map)

def extendsBy (S T : System) (g : ℕ) : Prop :=
  ∃ e : (Fin T.m → F) ≃ₗ[F] ((Fin S.m → F) × (Fin g → F)),
    Nonempty (Leaf S.map (e.toLinearMap.comp T.map))

theorem preserve {S T : System} {g : ℕ} (l : extendsBy S T g) : size T = size S := by
  obtain ⟨e,⟨L⟩⟩ := l
  have k : ker (e.toLinearMap.comp T.map) = ker T.map := by
    ext x
    simp
  rw [size,← k,invariant L]
  rfl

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

variable {M : ℕ}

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

def valid (W : Box M) (d q : ℕ) :=
  W.X < q ∧ q ≤ 2*W.X ∧ q.Prime ∧ ¬ q ∣ d ∧ W.test q

def walk (windows : ℕ → ℕ → Box M) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | j, a, q::l => valid (windows j a) a q ∧ walk windows (j+1) (a*q) l

structure Route (C E : ℕ → System) (M : ℕ) where
  live : ℕ → ℕ → Prop
  window : ℕ → ℕ → Box M
  exclude : ∀ j a, live j a → ∀ q, q ∣ a → q ∣ (window j a).N
  law : ∀ j a, live j a → ∀ q, valid (window j a) a q →
    live (j+1) (a*q) ∧ extendsBy (C a) (C (a*q)) 1 ∧ extendsBy (E a) (E (a*q)) 2

/-- Count ordered paths, retaining both dimensions at every depth. -/
theorem grow {C E : ℕ → System} (R : Route C E M)
    (k j a : ℕ) (h : R.live j a) :
    ∃ L : Finset (List ℕ), M^k ≤ L.card ∧
      ∀ l ∈ L, l.length = k ∧ walk R.window j a l ∧
        size (C (a*l.prod)) = size (C a) ∧ size (E (a*l.prod)) = size (E a) := by
  induction k generalizing j a with
  | zero =>
    refine ⟨{[]},by simp,?_⟩
    intro l hl
    obtain rfl := mem_singleton.mp hl
    simp [walk]
  | succ k ih =>
    let W := R.window j a
    have ok : ∀ q ∈ choices W, valid W a q := by
      intro q hq
      obtain ⟨l,u,p,b,t⟩ := (member _ _ _ _).mp hq
      exact ⟨l,u,p,fun g => b (R.exclude j a h _ g),t⟩
    have sub : ∀ q ∈ choices W, ∃ L : Finset (List ℕ), M^k ≤ L.card ∧
        ∀ l ∈ L, l.length = k ∧ walk R.window (j+1) (a*q) l ∧
          size (C (a*q*l.prod)) = size (C a) ∧ size (E (a*q*l.prod)) = size (E a) := by
      intro q hq
      obtain ⟨hl,c,e⟩ := R.law j a h q (ok q hq)
      obtain ⟨T,t,g⟩ := ih (j+1) (a*q) hl
      refine ⟨T,t,fun l ll => ?_⟩
      obtain ⟨x,y,z,w⟩ := g l ll
      exact ⟨x,y,z.trans (preserve c),w.trans (preserve e)⟩
    choose! L hL using sub
    refine ⟨bundle (choices W) L,?_,?_⟩
    · rw [distinct,pow_succ']
      apply le_trans (Nat.mul_le_mul_right _ (many W))
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun q hq => (hL q hq).1
    intro l hl
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq'
    obtain ⟨len,path,c,e⟩ := (hL q hq).2 v hv
    refine ⟨by simp [len],⟨ok q hq,path⟩,?_⟩
    rw [List.prod_cons,← mul_assoc]
    exact ⟨c,e⟩

end Campaign

end ClassGroupRedeiLifting
