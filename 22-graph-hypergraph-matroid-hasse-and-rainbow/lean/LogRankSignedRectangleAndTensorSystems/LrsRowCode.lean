import LogRankSignedRectangleAndTensorSystems.LrsProtocol
import LogRankSignedRectangleAndTensorSystems.LrsSCounting
import LogRankSignedRectangleAndTensorSystems.LrsStripRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {A : Finset X} {B : Finset Y}

theorem sendRow (h : Binary M) (c : ℕ) (code : X → Fin c → Bool)
    (hc : ∀ x ∈ A, ∀ z ∈ A, code x = code z → M.row x = M.row z) :
    Can M A B (c+1) := by
  classical
  induction c generalizing A with
  | zero =>
    rcases A.eq_empty_or_nonempty with ha|⟨z,hz⟩
    · exact Can.empty (.inl ha)
    refine ⟨.col (fun y => decide (M z y = 1)) (.leaf true) (.leaf false), le_rfl, ?_⟩
    intro x hx y _
    have e : M x y = M z y := congrFun (hc x hx z hz (Subsingleton.elim _ _)) y
    rcases h z y with hy|hy <;> simp [e,hy,output,digit]
  | succ c ih =>
    let a := A.filter (fun x => code x 0 = true)
    let t := fun x (i : Fin c) => code x i.succ
    have join (x z : X) (e : t x = t z) (f : code x 0 = code z 0) : code x = code z :=
      funext (Fin.cases f (fun i => congrFun e i))
    apply Can.splitRows a
    · apply ih t
      intro x hx z hz e
      obtain ⟨hx',ex⟩ := Finset.mem_filter.mp hx
      obtain ⟨hz',ez⟩ := Finset.mem_filter.mp hz
      exact hc x hx' z hz' (join x z e (ex.trans ez.symm))
    · apply ih t
      intro x hx z hz e
      obtain ⟨hx',ex⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hz',ez⟩ := Finset.mem_sdiff.mp hz
      have fx : code x 0 ≠ true := fun eq => ex (Finset.mem_filter.mpr ⟨hx',eq⟩)
      have fz : code z 0 ≠ true := fun eq => ez (Finset.mem_filter.mpr ⟨hz',eq⟩)
      exact hc x hx' z hz' (join x z e (by simp_all))

theorem linear_protocol [Fintype X] [Fintype Y] (h : Binary M) :
    Can M Finset.univ Finset.univ (M.rank+1) := by
  classical
  let := (Set.finite_range M.row).fintype
  have count : Fintype.card (Set.range M.row) ≤ Fintype.card (Fin M.rank → Bool) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using binary_row_count h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  exact sendRow h _ (fun x => e ⟨M.row x, Set.mem_range_self x⟩)
    (fun _ _ _ _ he => congrArg Subtype.val (e.injective he))

theorem D_spec [Fintype X] [Fintype Y] (h : Binary M) :
    Can M Finset.univ Finset.univ (D M) :=
  Nat.sInf_mem (s := {k | Can M Finset.univ Finset.univ k}) ⟨_,linear_protocol h⟩

theorem D_linear [Fintype X] [Fintype Y] (h : Binary M) : D M ≤ M.rank + 1 :=
  D_le (linear_protocol h)

theorem block_linear (h : Binary M) : Can M A B ((block M A B).rank+1) := by
  classical
  rcases A.eq_empty_or_nonempty with ha|⟨a,ha⟩
  · exact Can.empty (.inl ha)
  rcases B.eq_empty_or_nonempty with hb|⟨b,hb⟩
  · exact Can.empty (.inr hb)
  have ht : Binary (block M A B) := fun i j => h i.val j.val
  apply (linear_protocol ht).pull (fun x => if hx : x ∈ A then ⟨x,hx⟩ else ⟨a,ha⟩)
    (fun y => if hy : y ∈ B then ⟨y,hy⟩ else ⟨b,hb⟩)
  · intros
    exact Finset.mem_univ _
  · intros
    exact Finset.mem_univ _
  · intro x hx y hy
    simp [hx,hy,block]

end LogRankSignedRectangleAndTensorSystems

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ}

theorem representatives {T : Type} [Fintype X] (f : X → T) :
    ∃ a : Finset X, ∃ p : X → X, a.card ≤ Nat.card (Set.range f) ∧
      (∀ i, p i ∈ a) ∧ ∀ i, f (p i) = f i := by
  classical
  let := (Set.finite_range f).fintype
  have rep : ∀ z : Set.range f, ∃ x, f x = z.val := fun z => z.property
  choose g hg using rep
  refine ⟨Finset.univ.image g, fun i => g ⟨f i,Set.mem_range_self i⟩, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans_eq Finset.card_univ
  · exact fun i => Finset.mem_image_of_mem g (Finset.mem_univ _)
  · exact fun i => hg _

theorem compressed_size (r : ℕ) {a b : ℕ} (ha : a ≤ 2^r) (hb : b ≤ 2^r) :
    a*b < 2^(2^(Nat.clog 2 r+2)) := by
  have h := Nat.mul_le_mul ha hb
  rw [← pow_add] at h
  apply h.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  rw [pow_add]
  have hr := Nat.le_pow_clog (by decide : 1 < 2) r
  have hp : 0 < 2^(Nat.clog 2 r) := by positivity
  omega

theorem compress_protocol [Fintype X] [Fintype Y] {c : ℕ} (h : Binary M)
    (solve : ∀ a : Finset X, ∀ b : Finset Y,
      a.card*b.card < 2^(2^(Nat.clog 2 M.rank+2)) → Can M a b c) :
    D M ≤ c := by
  obtain ⟨a,f,ha,hf,ef⟩ := representatives M.row
  obtain ⟨b,g,hb,hg,eg⟩ := representatives M.col
  apply D_le
  apply (solve a b (compressed_size _ (ha.trans (binary_row_count h))
    (hb.trans (binary_col_count h)))).pull f g (fun i _ => hf i) (fun j _ => hg j)
  intro x _ y _
  exact ((congrFun (ef x) (g y)).trans (congrFun (eg y) x)).symm

end LogRankSignedRectangleAndTensorSystems
