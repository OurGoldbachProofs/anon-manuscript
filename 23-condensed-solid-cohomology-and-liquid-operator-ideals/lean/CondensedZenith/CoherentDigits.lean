import CondensedZenith.CoherentGrid
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Prod

/-! Passing from one integral precision to all the local precisions. -/

noncomputable section
open scoped Classical
namespace CondensedZenith.Coherence

variable {J : Type}

def admissible (v : Labels J) : Prop :=
  ∀ j i, {h : ℕ | v ((j,h),i) ≠ 0}.Finite

def canonical (J : Type) : Weight J := ⟨fun _ i => i,fun _ k => ⟨k,fun _ h => h⟩⟩

def weaker (a : Weight J) (m : ℕ) : Weight J where
  value j i := a.value j i - m
  escapes j k := by
    obtain ⟨n,hn⟩ := a.escapes j (k+m)
    exact ⟨n,fun i hi => by have := hn i hi; omega⟩

def finer (b a : Weight J) : Prop := ∀ j i, b.value j i ≤ a.value j i

def joint (a b : Weight J) : Weight J where
  value j i := min (a.value j i) (b.value j i)
  escapes j k := by
    obtain ⟨m,hm⟩ := a.escapes j k
    obtain ⟨n,hn⟩ := b.escapes j k
    exact ⟨max m n,fun i hi => le_min (hm i (by omega)) (hn i (by omega))⟩

def compatible (z : Weight J → Labels J) (m : ℕ) : Prop :=
  ∀ a b, finer b a → (difference (region (weaker a m)) (z b) (z a)).Finite

lemma intersection (z : Weight J → Labels J) (hz : compatible z 0) (a b : Weight J) :
    (difference (region a ∩ region b) (z a) (z b)).Finite := by
  have ha := hz a (joint a b) (fun _ _ => min_le_left _ _)
  have hb := hz b (joint a b) (fun _ _ => min_le_right _ _)
  apply (ha.union hb).subset
  intro x hx
  by_cases h : z (joint a b) x = z a x
  · exact Or.inr ⟨hx.1.2,fun e => hx.2 (h.symm.trans e)⟩
  exact Or.inl ⟨hx.1.1,h⟩

lemma decode {t v : Labels J} (hv : admissible v)
    (h : (difference (region (canonical J)) t v).Finite) : admissible t := by
  intro j i
  have hs := h.image (fun x => x.1.2)
  have hi : {k : ℕ | k < i}.Finite :=
    (Set.finite_range (fun x : Fin i => x.val)).subset (fun k hk => ⟨⟨k,hk⟩,rfl⟩)
  apply ((hi.union (hv j i)).union hs).subset
  intro k hk
  by_cases hki : k < i
  · exact Or.inl (Or.inl hki)
  by_cases he : v ((j,k),i) = 0
  · exact Or.inr ⟨((j,k),i),⟨le_of_not_gt hki,fun e => hk (e.trans he)⟩,rfl⟩
  exact Or.inl (Or.inr he)

theorem simultaneous (hp : principle J) (z : Weight J → Labels J)
    (hv : ∀ a, admissible (z a)) (hz : compatible z 0)
    (normalize : Cell J → ℤ → ℤ)
    (hn : ∀ a x, normalize x (z a x) = z a x) (hi : ∀ x y, normalize x (normalize x y) = normalize x y) :
    ∃ t : Labels J, admissible t ∧ (∀ x, normalize x (t x) = t x) ∧
      ∀ m, compatible z m → ∀ a, (difference (region (weaker a m)) t (z a)).Finite := by
  obtain ⟨u,hu⟩ := transfer hp z (intersection z hz)
  let t : Labels J := fun x => normalize x (u x)
  have ht (a : Weight J) : (difference (region a) t (z a)).Finite := by
    refine (hu a).subset (fun x hx => ⟨hx.1,fun he => hx.2 ?_⟩)
    exact (congrArg (normalize x) he).trans (hn a x)
  refine ⟨t,decode (hv _) (ht _),fun _ => hi _ _,fun m hm a => ?_⟩
  have h := hm a (weaker a m) (fun _ _ => Nat.sub_le _ _)
  apply ((ht (weaker a m)).union h).subset
  intro x hx
  by_cases he : t x = z (weaker a m) x
  · exact Or.inr ⟨hx.1,fun e => hx.2 (he.trans e)⟩
  exact Or.inl ⟨hx.1,he⟩

end CondensedZenith.Coherence
