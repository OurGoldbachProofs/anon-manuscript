import ErdosHajnalBlockadesAndSixVertexSystems.EhbCColumns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

theorem flip_bit {n x i j : ℕ} (hi : i < n) (hj : j < n) (e : i ≠ j) :
    link (x ^^^ (2 ^ start n - 1)) i j = !link x i j := by
  have aux {k l : ℕ} (h : k < l) (b : l < n) :
      link (x ^^^ (2 ^ start n - 1)) k l = !link x k l := by
    simp [link_asc _ h, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, index_bound h b]
  rcases lt_or_gt_of_ne e with h|h
  · exact aux h hj
  rw [link_symm, aux h hi, link_symm]

theorem graph_flip (n x : ℕ) : graph n (x ^^^ (2 ^ start n - 1)) = (graph n x)ᶜ := by
  ext i j
  by_cases h : i = j
  · simp [h]
  rw [SimpleGraph.compl_adj, and_iff_right h]
  change link _ i j = true ↔ ¬ link x i j = true
  rw [flip_bit i.isLt j.isLt (fun a => h (Fin.ext a)), Bool.not_eq_true', Bool.not_eq_true]

def Dual (x y : ℕ) : Prop := Same (graph 6 x)ᶜ (graph 6 y)

theorem dual_sound {x y p : ℕ} (h : matchMap 6 6 (x ^^^ 32767) y p = true) :
    Dual x y := by
  unfold Dual
  rw [← graph_flip]
  exact match_iso h

end Ehb
