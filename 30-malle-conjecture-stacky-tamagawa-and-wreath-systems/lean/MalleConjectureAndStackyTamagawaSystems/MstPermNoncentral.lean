import MalleConjectureAndStackyTamagawaSystems.MstPermWreathMinimum
import MalleConjectureAndStackyTamagawaSystems.MstPermConjugation
import MalleConjectureAndStackyTamagawaSystems.MstPermTransitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Nonempty α] [Nontrivial β]
    {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)}

theorem supportedPerm_noncentral [DecidableEq β] {g : Equiv.Perm α}
    (hh : PermTransitive H) (y : β) (hn : g ≠ 1) :
    supportedPerm y g ∉ Subgroup.centralizer (blockGroup A H : Set _) := by
  obtain ⟨h, hk, hy⟩ := hh.moves y
  intro hc
  have e := (Subgroup.mem_centralizer_iff.mp hc) _
    (blockPerm_mem (fun _ => A.one_mem) hk)
  have he : supportedPerm y g = supportedPerm (h y) g := by
    have hconj := supportedPerm_conj (fun _ => (1 : Equiv.Perm α)) h y g
    rw [e, mul_inv_cancel_right, one_mul, inv_one, mul_one] at hconj
    exact hconj
  exact hy (supportedPerm_unique hn he).1.symm

theorem IsPermMinimum.outside_center [Fintype α] [Fintype β] {d : ℕ}
    (hd : IsPermMinimum A d) (hh : PermTransitive H)
    {u : Equiv.Perm (β × α)} (hu : u ∈ blockGroup A H) (he : permIndex u = d) :
    u ∉ Subgroup.centralizer (blockGroup A H : Set _) := by
  classical
  obtain ⟨y, g, _, hg, rfl⟩ := (hd.wreath_extremal u).mp ⟨hu, he⟩
  have hn : g ≠ 1 := (permIndex_pos_iff g).mp (hg.symm ▸ hd.pos)
  exact supportedPerm_noncentral hh y hn

theorem IsPermMinimum.not_mem_center [Fintype α] [Fintype β] {d : ℕ}
    (hd : IsPermMinimum A d) (hh : PermTransitive H)
    (u : blockGroup A H) (he : permIndex u.val = d) :
    u ∉ Subgroup.center (blockGroup A H) := by
  intro hc
  apply hd.outside_center hh u.property he
  exact Subgroup.mem_centralizer_iff.mpr fun v hv =>
    congrArg Subtype.val ((Subgroup.mem_center_iff.mp hc) ⟨v, hv⟩)

end MalleConjectureAndStackyTamagawaSystems
