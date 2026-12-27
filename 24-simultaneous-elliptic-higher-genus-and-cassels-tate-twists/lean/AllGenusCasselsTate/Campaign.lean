import AllGenusCasselsTate.ShortWindow
import AllGenusCasselsTate.Kummer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

open Finset Window Real

namespace Campaign
/-- Window, field degree, Chebotarev class and endpoint estimate for one step. -/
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

variable {g m M u d : ℕ}

noncomputable def choices (W : Box M) := interval W.N W.test W.X

theorem many (W : Box M) : M ≤ (choices W).card := by
  exact_mod_cast (W.quota.trans (lower _ _ _ _ _ W.start W.positive W.large W.endpoints))

def valid (W : Box M) (d q : ℕ) :=
  W.X < q ∧ q ≤ 2*W.X ∧ q.Prime ∧ ¬ q ∣ d

theorem eligible (W : Box M) (exclude : ∀ q, q ∣ d → q ∣ W.N)
    (q : ℕ) (h : q ∈ choices W) : valid W d q ∧ W.test q := by
  obtain ⟨l,r,p,e,c⟩ := (member _ _ _ _).mp h
  exact ⟨⟨l,r,p,fun b => e (exclude q b)⟩,c⟩

/-- A coordinate chart supplied by the old kernel and a chosen Frobenius. -/
structure Seed (A : Descent m) (u : ℕ) where
  chart : Vec A.dim →ₗ[F] Vec (2*u)
  onto : Function.Surjective chart
  fiber : LinearMap.ker chart = A.torsion
  block : Pairing (2*u)
  reg : Function.Injective block
  comparison : ∀ x y, A.ct x y = block (chart x) (chart y)

theorem initial {A : Descent m} (s : Seed A u) : Exact A u := by
  have eq := s.chart.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s.onto,finrank_top,s.fiber,A.counted,
    Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at eq
  apply exact_of_image A (by omega)
  rw [← s.fiber]
  ext x
  rw [Block.test_zero, LinearMap.mem_ker]
  constructor
  · intro h
    apply s.reg
    rw [map_zero]
    apply LinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := s.onto v
    exact (s.comparison x y).symm.trans (h y)
  · intro e y
    simp [s.comparison,e]

def walk {M : ℕ} (windows : ℕ → ℕ → Box M) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | j, a, q::l => valid (windows j a) a q ∧ walk windows (j+1) (a*q) l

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

/-- The predicate records curves on which the next inertia evaluation is available. -/
structure Route (A : ℕ → Descent m) (M : ℕ) where
  live : ℕ → ℕ → Prop
  window : ℕ → ℕ → Box M
  exclude : ∀ j a, live j a → ∀ q, q ∣ a → q ∣ (window j a).N
  law : ∀ j a, live j a → ∀ q, valid (window j a) a q → (window j a).test q →
    live (j+1) (a*q) ∧ Nonempty (Step (A a) (A (a*q)))

theorem grow {A : ℕ → Descent m} (R : Route A M) (gm : m = 2*g)
    (r j a u : ℕ) (h : R.live j a) (s : Exact (A a) u) :
    ∃ L : Finset (List ℕ), M^r ≤ L.card ∧
      ∀ l ∈ L, l.length = r ∧ walk R.window j a l ∧ Exact (A (a*l.prod)) (u+r*g) := by
  induction r generalizing j a u with
  | zero =>
    refine ⟨{[]},by simp,?_⟩
    intro l hl
    obtain rfl := mem_singleton.mp hl
    simpa [walk] using s
  | succ r ih =>
    let W := R.window j a
    have sub : ∀ q ∈ choices W, ∃ L : Finset (List ℕ), M^r ≤ L.card ∧
        ∀ l ∈ L, l.length = r ∧ walk R.window (j+1) (a*q) l ∧
          Exact (A (a*q*l.prod)) (u+g+r*g) := by
      intro q hq
      obtain ⟨v,t⟩ := eligible W (R.exclude j a h) q hq
      obtain ⟨hl,⟨step⟩⟩ := R.law j a h q v t
      exact ih (j+1) (a*q) (u+g) hl (advance step s g gm)
    choose! L hL using sub
    refine ⟨bundle (choices W) L,?_,?_⟩
    · rw [distinct,pow_succ',← smul_eq_mul]
      apply le_trans (Nat.mul_le_mul_right _ (many W))
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun q hq => (hL q hq).1
    intro l hl
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq'
    obtain ⟨len,path,done⟩ := (hL q hq).2 v hv
    refine ⟨by simp [len],⟨(eligible W (R.exclude j a h) q hq).1,path⟩,?_⟩
    rw [List.prod_cons,← mul_assoc, Nat.succ_mul,show u+(r*g+g) = u+g+r*g by omega]
    exact done

end Campaign
open Campaign

theorem all_genus_all_t_short_window_cassels_tate {m M : ℕ} (g t : ℕ) (_hg : 0 < g)
    (gm : m = 2*g) (A : ℕ → Descent m) (R : Route A M) (start : Box M)
    (first : ∀ q, q.Prime → ¬ q ∣ start.N → start.test q →
      R.live 1 q ∧ Nonempty (Seed (A q) (if t = 0 then 0 else (t-1)%g + 1))) :
    ∃ L : Finset (List ℕ), M^((t-1)/g+1) ≤ L.card ∧
      ∀ l ∈ L, l.length = (t-1)/g+1 ∧ Exact (A l.prod) t ∧
        ∃ q v, l = q::v ∧ valid start 1 q ∧ walk R.window 1 q v := by
  let r := (t-1)/g
  let u := if t = 0 then 0 else (t-1)%g + 1
  have eq : u + r*g = t := by
    have h := Nat.div_add_mod (t-1) g
    unfold u r
    split
    · subst t
      simp
    rw [mul_comm _ g]
    omega
  have good : ∀ q ∈ choices start, valid start 1 q ∧ R.live 1 q ∧ Exact (A q) u := by
    intro q hq
    obtain ⟨l,b,p,e,c⟩ := (member _ _ _ _).mp hq
    obtain ⟨live,⟨seed⟩⟩ := first q p e c
    exact ⟨⟨l,b,p,fun h => p.ne_one (Nat.eq_one_of_dvd_one h)⟩,live,initial seed⟩
  have sub := fun q hq => grow R gm r 1 q u (good q hq).2.1 (good q hq).2.2
  choose! L hL using sub
  refine ⟨bundle (choices start) L,?_,?_⟩
  · rw [distinct,pow_succ']
    apply le_trans (Nat.mul_le_mul_right _ (many start))
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => (hL q hq).1
  intro l hl
  obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hl
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq'
  obtain ⟨len,path,done⟩ := (hL q hq).2 v hv
  rw [eq] at done
  exact ⟨by simp [len,r],done,q,v,rfl,(good q hq).1,path⟩

end AllGenusCasselsTate
