import CaccettaHaggkvistFlagAlgebraSystems.ChcIndInduction
import CaccettaHaggkvistFlagAlgebraSystems.ChcIndFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Hompe

variable {V : Type} [Fintype V] {A : V → V → Prop} {v b : V} {a i r : ℕ}

theorem last_subset (h : ¬ Short A r) (hr : i+2 ≤ r)
    (eb : A v b) (hb : ∀ y ∈ out A v, ¬ A b y) : out A b ⊆ region A v i := by
  intro x hx
  have ex := mem_out.mp hx
  exact mem_region.mpr ⟨fun e => hb x (mem_out.mpr e) ex,second_far h eb ex hr⟩

theorem inner_single (h : ¬ Short A r)
    (hp : 0 < (out A v).card) (hv : ∀ z, (out A v).card ≤ (out A z).card)
    (hc : Cap A (out A v) a) (hr : 2*a+1 ≤ r) (hi : i+2 ≤ r) :
    (out A v).card ≤ (region A v i).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  obtain ⟨b,hb,hb',_⟩ := path_sink h hc hr hx
  exact (hv b).trans (Finset.card_le_card (last_subset h hi (mem_out.mp hb) hb'))

theorem inner_double (h : ¬ Short A r)
    (hp : 0 < (out A v).card) (hv : ∀ z, (out A v).card ≤ (out A z).card)
    (hc : Cap A (out A v) 1) (hf : Cap A (region A v i) 1) (hi : i+3 ≤ r) :
    2*(out A v).card ≤ (region A v i).card := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  obtain ⟨b,hb,hb',_⟩ := path_sink h hc (by omega) hx
  have eb := mem_out.mp hb
  have hB := last_subset h (by omega : i+2 ≤ r) eb hb'
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (hp.trans_le (hv b))
  obtain ⟨w,hw,hw',_⟩ := path_sink h (hf.mono hB) (by omega) hy
  have ew := mem_out.mp hw
  have ho : Oriented A := fun _ _ e e' => h (IndTwo.pair_return (by omega) e e')
  have ht : ¬ Triangle A := fun e => h (IndTwo.triple_return (by omega) e)
  have hd := IndTwo.no_cross_back ho ht hc.one hb hb' ew
  have hW : out A w ⊆ region A v i := by
    intro z hz
    have ez := mem_out.mp hz
    refine mem_region.mpr ⟨fun e => Finset.disjoint_left.mp hd (mem_out.mpr e) hz,?_⟩
    intro l hl p
    exact shorten h (((p.snoc eb).snoc ew).snoc ez) (by omega) (by omega)
  have hbw := IndTwo.sink_disjoint hw'
  have hl := Finset.card_le_card (Finset.union_subset hB hW)
  rw [Finset.card_union_of_disjoint hbw] at hl
  have hbv := hv b
  have hwv := hv w
  omega

theorem odd_bound (h : ¬ Short A (2*a+1))
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (ha : 2 ≤ a) (hc : alpha A ≤ a+1) :
    (2*a+1) * (out A v).card < Fintype.card V := by
  have h1 := first_bound h hv hp (by omega) (le_refl _) (by omega) hc
  have h2 := inner_single h hp hv h1 (le_refl _) (by omega : 2*a-1+2 ≤ 2*a+1)
  have h3 := (outer_count h hv hp (by omega) (le_refl _) hc).2
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem even_bound (h : ¬ Short A (2*a+2))
    (hv : ∀ z, (out A v).card ≤ (out A z).card) (hp : 0 < (out A v).card)
    (ha : 1 ≤ a) (hc : alpha A ≤ a+1) :
    (2*a+2) * (out A v).card < Fintype.card V := by
  classical
  have hu : Cap A (out A v ∪ region A v 1) (a+1) :=
    fun s _ => (alpha_le_iff A).mp hc s
  have h1 := first_tournament h hv hp (le_refl 1) ha (by omega) (first_cap hc v) hu
  obtain ⟨h2,h3⟩ := outer_count h hv hp ha (by omega) hc
  have h4 := inner_double h hp hv h1 h2 (by omega)
  rw [Nat.add_mul]
  omega

end Hompe

end Chc
