import CondensedDeep.IdentityShapes

/-! Classify triples in equal dimensions by eight multiplicities. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
namespace CondensedDeep.Grass
open Module Finset
open scoped Classical
variable {K : Type} [Field K]

def cut (b : Fin 8) (c : Fin 8 → ℕ) (a : Fin 8) := c a - if a = b then 1 else 0

def Encodes (n : ℕ) (c : Fin 8 → ℕ) {V : Type} [AddCommGroup V] [Module K V]
    (X : Fin 3 → Submodule K V) : Prop :=
  match n with
  | 0 => ¬ Peels X
  | d+1 => (c = 0 ∧ ¬ Peels X) ∨
      ∃ b : Fin 8, 0 < c b ∧ (∀ a, 0 < c a → b ≤ a) ∧
      ∃ L M, Splits b X L M ∧ Encodes d (cut b c) (Rest X M)

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
  {X : Fin 3 → Submodule K V} {Y : Fin 3 → Submodule K W}

lemma encode_exists (n : ℕ) (X : Fin 3 → Submodule K V) (hv : finrank K V = n) :
    ∃ c : Fin 8 → ℕ, (∀ i, c i ≤ n) ∧ (∀ i, 0 < c i → Available i X) ∧ Encodes n c X := by
  induction n generalizing V with
  | zero =>
    refine ⟨0,fun i => le_rfl,fun i h => (Nat.lt_irrefl 0 h).elim,?_⟩
    rw [Encodes]
    rintro ⟨L,M,hm,hL,_⟩
    have := Submodule.finrank_add_eq_of_isCompl hm
    omega
  | succ n ih =>
    by_cases h : Peels X
    case neg =>
      exact ⟨0,fun i => Nat.zero_le _,fun i hh => (Nat.lt_irrefl 0 hh).elim,
        by rw [Encodes]; exact Or.inl ⟨rfl,h⟩⟩
    let s := univ.filter (fun b => Available b X)
    have hs : s.Nonempty := by
      obtain ⟨b,hb⟩ := available_of_peels h
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    let b := s.min' hs
    have hb : Available b X := (mem_filter.mp (s.min'_mem hs)).2
    obtain ⟨L,M,hM⟩ := split_of_available hb
    obtain ⟨c,hc,ha,he⟩ := ih (Rest X M) (by have := hM.rest_dim; omega)
    let d (i : Fin 8) := c i + if i = b then 1 else 0
    have hd (i) (hi : 0 < d i) : Available i X := by
      by_cases e : i = b
      · exact e.symm ▸ hb
      apply hM.lift
      exact ha i (by simpa only [d,ite_eq_right e,add_zero] using hi)
    refine ⟨d,fun i => ?_,hd,?_⟩
    · unfold d
      split <;> have := hc i <;> omega
    rw [Encodes]
    refine Or.inr ⟨b,by simp [d],fun i hi => s.min'_le i
      (mem_filter.mpr ⟨mem_univ _,hd i hi⟩),L,M,hM,?_⟩
    have hcut : cut b d = c := by funext i; simp [cut,d]
    rwa [hcut]

lemma encode_matches (n : ℕ) (c : Fin 8 → ℕ) (hx : Encodes n c X) (hy : Encodes n c Y)
    (h : finrank K V = finrank K W) : Matches X Y := by
  induction n generalizing V W c with
  | zero =>
    rw [Encodes] at hx hy
    exact core_matches hx hy h
  | succ n ih =>
    rw [Encodes] at hx hy
    rcases hx with ⟨rfl,hx⟩|⟨a,ha,hmin,L,M,hs,hx⟩
    · rcases hy with ⟨_,hy⟩|⟨b,hb,_⟩
      · exact core_matches hx hy h
      exact (Nat.lt_irrefl 0 hb).elim
    rcases hy with ⟨rfl,_⟩|⟨b,hb,hle,P,Q,ht,hy⟩
    · exact (Nat.lt_irrefl 0 ha).elim
    have e := le_antisymm (hmin b hb) (hle a ha)
    subst b
    exact hs.glue ht (ih _ hx hy (by have := hs.rest_dim; have := ht.rest_dim; omega))

end CondensedDeep.Grass
