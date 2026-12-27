import BergeFulkersonAndCubicMatchingSystems.BfmMazScore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Iterated substitution preserves an exact four-matching
coverage fraction of fourteen fifteenths in the Petersen tower.
All witnesses are simple and bridgeless. The construction creates
two-edge cuts, so these are not cyclically four-edge-connected. -/

variable {V E : Type} {G : Graph V E}

theorem lift_sample (σ : E → Fin 6 ≃ Fin 6) (e : E) :
    sample (firstFour (liftRow σ)) e = firstFour (fun i => pTable (σ e i)) := by
  funext i j
  have he : foldIndex j.castSucc = j := by
    apply Fin.ext
    exact min_eq_left (show j.val ≤ 14 by omega)
  change pTable _ (foldIndex j.castSucc) = pTable _ j
  rw [he]

theorem score_attained [Fintype E] [DecidableEq V] {k : ℕ} (h : OptimalPrefix G k) :
    OptimalPrefix (expand G) (Fintype.card E * 14 + k) := by
  obtain ⟨m,hm,dm,he⟩ := h.2
  have hσ := fun e => align_one dm pTable_double hm pTable_pm e 14
  choose σ hσ using hσ
  have hl : ∀ i, PM (expand G) (liftRow σ i) :=
    fun i => lift_pm σ i (hm i) (fun e => hσ e i)
  have hp : ∀ i, PM (expand G) (firstFour (liftRow σ) i) := fun i => hl i.castSucc.castSucc
  have hc : (fun i => contract (firstFour (liftRow σ) i)) = firstFour m := by
    funext i e
    exact (hσ e i.castSucc.castSucc).symm
  refine ⟨score_upper h, liftRow σ, hl, lift_double σ, ?_⟩
  rw [score_split hp, hc, he]
  simp only [lift_sample,permuted_score,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem OptimalPrefix.bf [Fintype E] {k : ℕ} (h : OptimalPrefix G k) : BF G := by
  obtain ⟨m,hm,dm,_⟩ := h.2
  exact ⟨m,hm,dm⟩

theorem OptimalPrefix.no_four [Fintype E] {k : ℕ} (h : OptimalPrefix G k)
    (hk : k < Fintype.card E) : ¬ FourCover G := by
  rintro ⟨m,hm,hc⟩
  have ht := h.1 m hm
  have he : score m = Fintype.card E := by
    unfold score
    rw [Finset.card_filter_eq_iff.mpr (fun e _ => hc e),Finset.card_univ]
  omega

def TowerLevel (n : ℕ) : Prop :=
  ∃ (X Y : Type) (_vx : Fintype X) (_ey : Fintype Y) (K : Graph X Y),
    Fintype.card X = 10 * 16 ^ n ∧ Fintype.card Y = 15 * 16 ^ n ∧
      Simple K ∧ Bridgeless K ∧ OptimalPrefix K (14 * 16 ^ n)

/-- Existence at every level, with the exact optimal numerator.
Both the upper bound over *all* four-tuples and attainment inside
a six-matching double cover are included in OptimalPrefix. -/
theorem petersen_tower (n : ℕ) : TowerLevel n := by
  classical
  induction n with
  | zero =>
    exact ⟨Fin 10,Fin 15,inferInstance,inferInstance,petersen,by simp,by simp,
      petersen_simple,petersen_bridgeless,by simpa using petersen_optimal⟩
  | succ n ih =>
    obtain ⟨X,Y,vx,ey,K,hx,hy,hs,hb,ho⟩ := ih
    refine ⟨BigV X Y,BigE Y,inferInstance,inferInstance,expand K,?_,?_,
      expand_simple K,expand_bridgeless K hb,?_⟩
    · rw [expansion_order, hx, hy, pow_succ]
      omega
    · rw [expansion_size, hy, pow_succ, Nat.mul_assoc]
    · have he : 14 * 16 ^ (n + 1) = Fintype.card Y * 14 + 14 * 16 ^ n := by
        rw [hy,pow_succ]
        omega
      rw [he]
      exact score_attained ho

theorem tower_separation (n : ℕ) :
    ∃ (X Y : Type) (_vx : Fintype X) (_ey : Fintype Y) (K : Graph X Y),
      Fintype.card X = 10 * 16 ^ n ∧ Fintype.card Y = 15 * 16 ^ n ∧
      Simple K ∧ Bridgeless K ∧ BF K ∧ FiveCover K ∧ ¬ FourCover K ∧
      OptimalPrefix K (14 * 16 ^ n) := by
  obtain ⟨X,Y,vx,ey,K,hx,hy,hs,hb,ho⟩ := petersen_tower n
  have ht : 14 * 16 ^ n < Fintype.card Y := by
    rw [hy]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
  exact ⟨X,Y,vx,ey,K,hx,hy,hs,hb,ho.bf,bf_to_five ho.bf,ho.no_four ht,ho⟩

end Bfm.Maz
