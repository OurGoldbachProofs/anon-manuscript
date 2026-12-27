module
public import Mathlib.Data.Set.Card

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmTranslation
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmUniqueness
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmCoding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

def alphabet : Finset ℕ := ((List.range 256).filter fun m => survives m 8).toFinset

theorem alphabet_size : alphabet.card ≤ 40 := by
  have hc : countSeeds 256 8 = 40 := by decide +kernel
  exact (List.toFinset_card_le _).trans hc.le

theorem in_alphabet {x : ℝ} (hx : ZNumber x) (j : ℕ) :
    path ⌊x⌋₊ j % 256 ∈ alphabet := by
  rw [← integer_trajectory hx]
  apply List.mem_toFinset.mpr
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),
    residue_survives (z_shift hx j) 8⟩

theorem block_determines {m l d : ℕ}
    (h : ∀ i < d, path m (8*i) % 256 = path l (8*i) % 256) :
    m ≡ l [MOD 2^(8*d)] := by
  apply (binary_coding _ _ _).mpr
  intro i hi
  have he : path m (8*(i/8)) ≡ path l (8*(i/8)) [MOD 2^8] := h _ (by omega)
  have hb := (binary_coding _ _ _).mp he (i%8) (by omega)
  simpa only [bit,path_add,show 8*(i/8)+i%8 = i by omega] using hb

def Seeds (d : ℕ) : Set ℝ := {x : ℝ | ZNumber x ∧ x < (2:ℝ)^(8*d)}

noncomputable def blocks (d : ℕ) (x : Seeds d) (i : Fin d) : alphabet :=
  ⟨path ⌊x.val⌋₊ (8*i.val) % 256,in_alphabet x.property.1 _⟩

theorem blocks_injective (d : ℕ) : Function.Injective (blocks d) := by
  intro x y he
  have hl (z : Seeds d) : ⌊z.val⌋₊ < 2^(8*d) :=
    (Nat.floor_lt z.property.1.1.le).mpr (by push_cast; exact z.property.2)
  have hm := block_determines (m := ⌊x.val⌋₊) (l := ⌊y.val⌋₊) (d := d)
    (fun i hi => congrArg Subtype.val (congrFun he ⟨i,hi⟩))
  exact Subtype.ext (z_unique x.property.1 y.property.1 (hm.eq_of_lt_of_lt (hl x) (hl y)))

theorem counting_bound (d : ℕ) : (Seeds d).Finite ∧ (Seeds d).ncard ≤ 40^d := by
  let hft := Fintype.ofInjective (blocks d) (blocks_injective d)
  have hh := Fintype.card_le_of_injective (blocks d) (blocks_injective d)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hh
  exact ⟨Set.finite_coe_iff.mp (by infer_instance),by
    rw [← Set.fintypeCard_eq_ncard]
    exact hh.trans (Nat.pow_le_pow_left alphabet_size d)⟩

end Iwm
