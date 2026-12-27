module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow

open Set
namespace Polygon
variable {V : Type*} {X Y : V → ℝ} {A S : Set V} {a b c : V}

noncomputable def slope (X Y : V → ℝ) (a b : V) := (Y b - Y a) / (X b - X a)

def Cup (X Y : V → ℝ) (S : Set V) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, X a < X b → X b < X c → slope X Y a b < slope X Y b c

def HasCup (X Y : V → ℝ) (S : Set V) (n : ℕ) :=
  ∃ U ⊆ S, U.ncard = n ∧ Cup X Y U

lemma turn (hab : X a < X b) (hbc : X b < X c) (h : slope X Y a b < slope X Y b c) :
    slope X Y a b < slope X Y a c ∧ slope X Y a c < slope X Y b c := by
  have ha := sub_pos.mpr hab
  have hb := sub_pos.mpr hbc
  have hc := sub_pos.mpr (hab.trans hbc)
  unfold slope at *
  rw [div_lt_div_iff₀ ha hb] at h
  rw [div_lt_div_iff₀ ha hc,div_lt_div_iff₀ hc hb]
  constructor <;> linarith

lemma backwards (X Y : V → ℝ) (a b : V) : slope (-X) (-Y) a b = slope X Y b a := by
  simp [slope, sub_eq_add_neg, add_comm]

lemma extend (h : Cup X Y A) (hb : b ∈ A) (hm : ∀ x ∈ A, X x ≤ X b)
    (hbc : X b < X c) (ht : ∀ x ∈ A, X x < X b → slope X Y x b < slope X Y b c)
    (hi : Function.Injective X) : Cup X Y (insert c A) := by
  have hl (x) (hx : x ∈ A) : X x < X c := (hm x hx).trans_lt hbc
  intro i hi' j hj k hk hij hjk
  have hle (x) (hx : x ∈ insert c A) : X x ≤ X c :=
    (mem_insert_iff.mp hx).elim (fun e => e ▸ le_rfl) (fun e => (hl _ e).le)
  have ia := (mem_insert_iff.mp hi').resolve_left (fun e => (hij.trans_le (hle j hj)).ne (congrArg X e))
  have ja := (mem_insert_iff.mp hj).resolve_left (fun e => (hjk.trans_le (hle k hk)).ne (congrArg X e))
  rcases hk with rfl | ka
  · rcases (hm j ja).eq_or_lt with eq | lt
    · obtain rfl := hi eq
      exact ht i ia hij
    · exact (h i ia j ja b hb hij lt).trans (turn lt hbc (ht j ja lt)).1
  · exact h i ia j ja k ka hij hjk

variable [Finite V]

lemma base (X Y : V → ℝ) (h : 1 < S.ncard) : HasCup X Y S 2 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := (one_lt_ncard S.toFinite).mp h
  refine ⟨{x,y},pair_subset hx hy,ncard_pair hxy,?_⟩
  intro a ha b hb c hc h1 h2
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb hc
  grind

lemma leastTwo (X : V → ℝ) (hi : Function.Injective X) (h : 1 < S.ncard) :
    ∃ b ∈ S, ∃ c ∈ S, X b < X c ∧ (∀ z ∈ S, X b ≤ X z) ∧
      ∀ z ∈ S, X b < X z → X c ≤ X z := by
  obtain ⟨b,hb,hm⟩ := S.toFinite.exists_minimalFor X _ ((ncard_pos S.toFinite).mp (by omega))
  have hle (z) (hz : z ∈ S) : X b ≤ X z := le_of_not_gt fun g => g.not_ge (hm hz g.le)
  let T := {z ∈ S | X b < X z}
  have hT : T.Nonempty := by
    by_contra hn
    apply h.not_ge
    apply (ncard_le_one S.toFinite).mpr
    have eq (z) (hz : z ∈ S) : b = z := hi ((hle _ hz).eq_or_lt.resolve_right
      (fun g => hn ⟨z,hz,g⟩))
    exact fun i u j v => (eq i u).symm.trans (eq j v)
  obtain ⟨c,hc,m⟩ := T.toFinite.exists_minimalFor X _ hT
  exact ⟨b,hb,c,hc.1,hc.2,hle,fun z hz g => le_of_not_gt fun e => e.not_ge (m ⟨hz,g⟩ e.le)⟩

def Ends (X Y : V → ℝ) (S : Set V) (n : ℕ) (b : V) :=
  ∃ A ⊆ S, A.ncard = n ∧ Cup X Y A ∧ b ∈ A ∧ ∀ z ∈ A, X z ≤ X b

lemma glue (hi : Function.Injective X)
    (gp : ∀ a b c, X a < X b → X b < X c → slope X Y a b ≠ slope X Y b c)
    {p q : ℕ} {T : Set V} (ht : T ⊆ S) (hend : ∀ z ∈ T, Ends X Y S (p+2) z)
    (hn : T.ncard = q+2) (h : Cup (-X) (-Y) T) :
    HasCup X Y S (p+3) ∨ HasCup (-X) (-Y) S (q+3) := by
  obtain ⟨b,hb,c,hc,hbc,hmin,hnext⟩ := leastTwo X hi (by rw [hn]; omega)
  obtain ⟨A,ha,an,ac,ab,am⟩ := hend b hb
  by_cases g : ∀ a ∈ A, X a < X b → slope X Y a b < slope X Y b c
  · have hc' : c ∉ A := fun u => hbc.not_ge (am c u)
    exact .inl ⟨insert c A,insert_subset (ht hc) ha,by rw [ncard_insert_of_notMem hc',an],
      extend ac ab am hbc g hi⟩
  push Not at g
  obtain ⟨a,hA,hab,ge⟩ := g
  have lt := ge.lt_of_ne (gp a b c hab hbc).symm
  have ha' : a ∉ T := fun u => hab.not_ge (hmin a u)
  refine .inr ⟨insert a T,insert_subset (ha hA) ht,by rw [ncard_insert_of_notMem ha',hn],
    extend h hb (fun x h => neg_le_neg (hmin _ h)) (neg_lt_neg hab) ?_ (fun i j e => hi (neg_injective e))⟩
  intro z hz l
  have hbz : X b < X z := neg_lt_neg_iff.mp l
  rw [backwards,backwards]
  rcases (hnext z hz hbz).eq_or_lt with e|e
  · obtain rfl := hi e
    exact lt
  · have u := (turn (X := -X) (a := z) (b := c) (c := b) (neg_lt_neg e) (neg_lt_neg hbc)
      (h z hz c hc b hb (neg_lt_neg e) (neg_lt_neg hbc))).2
    change slope (-X) (-Y) z b < slope (-X) (-Y) c b at u
    rw [backwards,backwards] at u
    exact u.trans lt

theorem cupsCaps (X Y : V → ℝ) (hi : Function.Injective X)
    (gp : ∀ a b c, X a < X b → X b < X c → slope X Y a b ≠ slope X Y b c)
    (p q : ℕ) (S : Set V) (hs : (p+q).choose p < S.ncard) :
    HasCup X Y S (p+2) ∨ HasCup (-X) (-Y) S (q+2) := by
  induction p generalizing q S with
  | zero => exact .inl (base X Y (by simpa using hs))
  | succ p ih =>
    induction q generalizing S with
    | zero => exact .inr (base _ _ (by simpa using hs))
    | succ q jh =>
      let T := {z ∈ S | Ends X Y S (p+2) z}
      have ht : T ⊆ S := fun _ h => h.1
      have lift {U : Set V} {Z W : V → ℝ} {n} (h : U ⊆ S) (ha : HasCup Z W U n) :
          HasCup Z W S n := by
        obtain ⟨A,a,b,c⟩ := ha
        exact ⟨A,a.trans h,b,c⟩
      by_cases g : (p.succ+q).choose p.succ < T.ncard
      · rcases jh T g with h | ⟨U,hu,hn,hc⟩
        · exact .inl (lift ht h)
        exact glue hi gp (hu.trans ht) (fun _ h => (hu h).2) hn hc
      · have h : (p+q.succ).choose p < (S \ T).ncard := by
          rw [ncard_sdiff ht, Nat.add_succ]
          rw [Nat.add_succ, Nat.choose_succ_succ, Nat.succ_add] at hs
          rw [Nat.succ_add] at g
          omega
        rcases ih q.succ (S \ T) h with ⟨A,ha,hn,hc⟩ | h
        · obtain ⟨b,hb,m⟩ := A.toFinite.exists_maximalFor X _ ((ncard_pos A.toFinite).mp (by omega))
          exact ((ha hb).2 ⟨(ha hb).1,A,ha.trans sdiff_subset,hn,hc,hb,fun _ hz =>
            le_of_not_gt fun e => e.not_ge (m hz e.le)⟩).elim
        exact .inr (lift sdiff_subset h)

end Polygon

end StructuralGraphsAndMatroidFlow
