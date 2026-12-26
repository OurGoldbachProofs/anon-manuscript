import CondensedCrown.EndCompact

/-! Thin pairs of row and column indices simultaneously. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


theorem pair_selection (R : ℕ → ℕ → Prop)
    (h : ∀ N, ∃ i j, N ≤ i ∧ N ≤ j ∧ R i j)
    (grow : ℕ → ℕ → ℕ) :
    ∃ u v : ℕ → ℕ, (∀ a, R (u a) (v a)) ∧
      (∀ a b, a < b → max (max (u a) (v a)) (grow (u a) (v a)) < min (u b) (v b)) ∧
      StrictMono u ∧ StrictMono v := by
  choose f g hf hg hr using h
  let next (n : ℕ) := max (max (f n) (g n)) (grow (f n) (g n)) + 1
  let t : ℕ → ℕ := Nat.rec 0 (fun _ x => next x)
  have step (a : ℕ) : t (a+1) = next (t a) := rfl
  have ht : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro a
    rw [step]
    unfold next
    have := hf (t a)
    omega
  have sep (a b : ℕ) (hab : a < b) :
      max (max (f (t a)) (g (t a))) (grow (f (t a)) (g (t a))) < min (f (t b)) (g (t b)) := by
    have he := ht.monotone (show a+1 ≤ b from hab)
    rw [step] at he
    unfold next at he
    have := hf (t b)
    have := hg (t b)
    omega
  refine ⟨fun a => f (t a),fun a => g (t a),fun a => hr _,sep,?_,?_⟩
  · intro a b hab
    have := sep a b hab
    dsimp
    omega
  intro a b hab
  have := sep a b hab
  dsimp
  omega

lemma column_bound {f : Operator p} (h : columns f) (K n : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ j < K, digit p n (cell f i j) = 0 := by
  induction K with
  | zero => exact ⟨0,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ K ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := h K n
    refine ⟨max M N,fun i hi j hj => ?_⟩
    by_cases e : j = K
    · subst j; exact hM i (by omega)
    exact hN i (by omega) j (by omega)

theorem separate (R : ℕ → ℕ → Prop)
    (h : ∀ N, ∃ i j, N ≤ i ∧ N ≤ j ∧ i ≠ j ∧ R i j) :
    ∃ S : Set ℕ, ∀ N, ∃ i j, N ≤ i ∧ i ∈ S ∧ j ∉ S ∧ R i j := by
  obtain ⟨u,v,hr,hs,hu,_⟩ := pair_selection (fun i j => i ≠ j ∧ R i j) h (fun _ _ => 0)
  refine ⟨Set.range u,fun N => ⟨u N,v N,hu.id_le N,⟨N,rfl⟩,?_,(hr N).2⟩⟩
  rintro ⟨j,hj⟩
  rcases lt_trichotomy j N with hlt|rfl|hgt
  · have := hs j N hlt; omega
  · exact (hr j).1 hj
  have := hs N j hgt
  omega

end CondensedCrown.Corona
