import MalleConjectureAndStackyTamagawaSystems.MstPermConjugation
import MalleConjectureAndStackyTamagawaSystems.MstPermTransitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Nonempty α] {A : Subgroup (Equiv.Perm α)}
    {H : Subgroup (Equiv.Perm β)}

theorem block_central_top {f : β → Equiv.Perm α} {h : Equiv.Perm β}
    (ha : ∃ g ∈ A, g ≠ 1)
    (hc : blockPerm f h ∈ Subgroup.centralizer (blockGroup A H : Set _)) :
    h = 1 := by
  classical
  obtain ⟨g, hg, hn⟩ := ha
  refine Equiv.Perm.ext fun y => ?_
  have e := (Subgroup.mem_centralizer_iff.mp hc) _ (supportedPerm_mem H y hg)
  have he : supportedPerm y g = supportedPerm (h y) (f y * g * (f y)⁻¹) := by
    rw [← supportedPerm_conj, ← e, mul_inv_cancel_right]
  exact (supportedPerm_unique hn he).1.symm

theorem block_central_constant [Nonempty β] {f : β → Equiv.Perm α}
    (hh : PermTransitive H)
    (hc : blockPerm f 1 ∈ Subgroup.centralizer (blockGroup A H : Set _)) :
    ∃ g ∈ Subgroup.centralizer (A : Set _), f = fun _ => g := by
  let y := Classical.arbitrary β
  refine ⟨f y, Subgroup.mem_centralizer_iff.mpr ?_, ?_⟩
  · intro u hu
    have e := (Subgroup.mem_centralizer_iff.mp hc) _
      (blockPerm_mem (fun _ => hu) H.one_mem)
    rw [blockPerm_mul, blockPerm_mul] at e
    exact congrFun (blockPerm_injective e).1 y
  · funext z
    obtain ⟨k, hk, rfl⟩ := hh y z
    have e := (Subgroup.mem_centralizer_iff.mp hc) _
      (blockPerm_mem (fun _ => A.one_mem) hk)
    rw [blockPerm_mul, blockPerm_mul] at e
    simpa using (congrFun (blockPerm_injective e).1 y).symm

omit [Nonempty α] in
theorem block_diagonal_central {g : Equiv.Perm α}
    (hg : g ∈ Subgroup.centralizer (A : Set _)) (H : Subgroup (Equiv.Perm β)) :
    blockPerm (fun _ : β => g) 1 ∈ Subgroup.centralizer (blockGroup A H : Set _) := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨f, k, hf, _, rfl⟩
  rw [blockPerm_mul, blockPerm_mul, mul_one, one_mul]
  exact congrArg (fun u => blockPerm u k) (funext fun y =>
    (Subgroup.mem_centralizer_iff.mp hg) _ (hf y))

/-- For a nonidentity base and transitive top the center is the diagonal
copy of the center of the base. -/
theorem block_center_iff [Nonempty β] (ha : ∃ g ∈ A, g ≠ 1)
    (hh : PermTransitive H) (u : Equiv.Perm (β × α)) :
    u ∈ blockGroup A H ∧ u ∈ Subgroup.centralizer (blockGroup A H : Set _) ↔
      ∃ g ∈ A, g ∈ Subgroup.centralizer (A : Set _) ∧ u = blockPerm (fun _ => g) 1 := by
  constructor
  · rintro ⟨⟨f, h, hf, _, rfl⟩, hc⟩
    have := block_central_top ha hc
    subst h
    obtain ⟨g, hg, he⟩ := block_central_constant hh hc
    subst f
    exact ⟨g, hf (Classical.arbitrary β), hg, rfl⟩
  · rintro ⟨g, hg, hc, rfl⟩
    exact ⟨blockPerm_mem (fun _ => hg) H.one_mem, block_diagonal_central hc H⟩

end MalleConjectureAndStackyTamagawaSystems
