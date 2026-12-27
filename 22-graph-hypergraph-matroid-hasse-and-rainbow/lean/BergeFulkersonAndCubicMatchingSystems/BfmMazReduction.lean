import BergeFulkersonAndCubicMatchingSystems.BfmMazCovers
import BergeFulkersonAndCubicMatchingSystems.BfmMazCuts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-! Restrict to a block, close the missing spoke, and contract all
blocks simultaneously. The conclusion applies to each individual
expansion, without assuming either conjecture. -/

variable {V E : Type}

section

variable [DecidableEq V] {G : Graph V E}

def block (x : BigE E → ℕ) (e : E) : Fin 16 → ℕ := fun j => x (e,j)

def contract (x : BigE E → ℕ) : E → ℕ := fun e => x (e,14)

theorem restrict_valid {x : BigE E → ℕ} (h : PM (expand G) x) (e : E) :
    valid (block x e) := fun i => h (.inr (e,i))

theorem port_value {x : BigE E → ℕ} (h : PM (expand G) x) (v : V) (e : E) :
    x (port G v e) = contract x e := by
  unfold port
  split
  · rfl
  · exact (parity (block x e) (restrict_valid h e)).symm

theorem contract_pm {x : BigE E → ℕ} (h : PM (expand G) x) : PM G (contract x) := by
  intro v
  have hv : degree (fun e => x (port G v e)) (G.star v) = 1 := h (.inl v)
  have he : (fun e => x (port G v e)) = contract x := funext (port_value h v)
  rw [he] at hv
  exact hv

def snapshot (m : Fin 5 → BigE E → ℕ) (e : E) (i : Fin 5) (j : Fin 15) : ℕ :=
  m i (e,j.castSucc)

theorem snapshot_pm {m : Fin 5 → BigE E → ℕ} (h : ∀ i, PM (expand G) (m i))
    (e : E) (i : Fin 5) : PM petersen (snapshot m e i) :=
  close_spoke (block (m i) e) (restrict_valid (h i) e)

theorem snapshot_cover {m : Fin 5 → BigE E → ℕ} (h : ∀ k, 1 ≤ five m k)
    (e : E) (j : Fin 15) : 1 ≤ five (snapshot m e) j := h (e,j.castSucc)

theorem expansion_five_to_bf (h : FiveCover (expand G)) : BF G := by
  obtain ⟨m, hm, hc⟩ := h
  refine complete_five (fun i => contract (m i)) (fun i => contract_pm (hm i)) ?_
  intro e
  exact spoke_bound (snapshot m e) (snapshot_pm hm e) (snapshot_cover hc e)

theorem expansion_bf_to_bf (h : BF (expand G)) : BF G :=
  expansion_five_to_bf (bf_to_five h)

/-- One nonempty block already prevents a four-cover. -/
theorem expansion_no_four (G : Graph V E) [Nonempty E] :
    ¬ FourCover (expand G) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  rintro ⟨m, hm, hc⟩
  apply petersen_no_four
  exact ⟨fun i j => m i (e,j.castSucc),
    fun i => close_spoke (block (m i) e) (restrict_valid (hm i) e),
    fun j => hc (e,j.castSucc)⟩

end

/-- No family of five perfect matchings can give double coverage
at a vertex of a cubic graph. -/
theorem five_not_double (G : Graph V E) [Nonempty V]
    (m : Fin 5 → E → ℕ) (hm : ∀ i, PM G (m i)) : ¬ ∀ e, 2 ≤ five m e := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro h
  have hs : degree (five m) (G.star v) = 5 := by
    rw [degree_five]
    unfold five
    simp only [show ∀ i, degree (m i) (G.star v) = 1 from fun i => hm i v]
  have ha := h (G.star v).1
  have hb := h (G.star v).2.1
  have hc := h (G.star v).2.2
  unfold degree at hs
  omega

/-- Universal quantification includes disconnected finite multigraphs.
Parallel edges are legal, loops are excluded by the graph definition. -/
def Universal (P : {X Y : Type} → Graph X Y → Prop) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] (H : Graph X Y), Bridgeless H → P H

def UniversalSimple (P : {X Y : Type} → Graph X Y → Prop) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] (H : Graph X Y), Bridgeless H → Simple H → P H

theorem simple_five_to_universal_bf (h : UniversalSimple FiveCover) :
    Universal BF := by
  classical
  intro X Y _ _ H hb
  exact expansion_five_to_bf (h (expand H) (expand_bridgeless H hb) (expand_simple H))

theorem universal_bf_iff_simple_five : Universal BF ↔ UniversalSimple FiveCover := by
  exact ⟨fun h _ _ _ _ H hb _ => bf_to_five (h H hb), simple_five_to_universal_bf⟩

theorem mazzuoccolo : Universal BF ↔ Universal FiveCover := by
  exact ⟨fun h _ _ _ _ H hb => bf_to_five (h H hb),
    fun h => simple_five_to_universal_bf (fun H hb _ => h H hb)⟩

theorem simple_mazzuoccolo : UniversalSimple BF ↔ UniversalSimple FiveCover := by
  exact ⟨fun h _ _ _ _ H hb hs => bf_to_five (h H hb hs),
    fun h _ _ _ _ H hb _ => simple_five_to_universal_bf h H hb⟩

theorem universal_bf_iff_simple_bf : Universal BF ↔ UniversalSimple BF := by
  exact universal_bf_iff_simple_five.trans simple_mazzuoccolo.symm

end Bfm.Maz
