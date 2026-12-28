import LabuteMildnessAndTameGaloisSystems.LmtLocalRows
import LabuteMildnessAndTameGaloisSystems.LmtClock

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {I G : Type} [Group G]

theorem depth_barrier {M B : ℕ} (f : G →* Multiplicative (ZMod M))
    (hf : Function.Surjective f) (x y : I → G) (q : I → ℕ)
    (hx : Subgroup.closure (Set.range x) = ⊤) (hq : ∀ i, q i - 1 ∣ B)
    (hpos : ∀ i, 0 < q i) (h : Rows x y q) : M ∣ B := by
  have annihilate (g : G) : f g ^ B = 1 := by
    have hg : g ∈ Subgroup.closure (Set.range x) := by rw [hx]; exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      have e := row_abelian f h i
      have he : f (x i) ^ (q i - 1) = 1 := by
        apply mul_right_cancel (b := f (x i))
        rw [← pow_succ, Nat.sub_add_cancel (hpos i), one_mul]
        exact e.symm
      obtain ⟨a,ha⟩ := hq i
      rw [ha,pow_mul,he,one_pow]
    | one => rw [map_one,one_pow]
    | mul a b _ _ ha hb => rw [map_mul,mul_pow,ha,hb,one_mul]
    | inv a _ ha => rw [map_inv,inv_pow,ha,inv_one]
  obtain ⟨g,hg⟩ := hf (Multiplicative.ofAdd 1)
  have hh := annihilate g
  rw [hg] at hh
  have z := congrArg Multiplicative.toAdd hh
  simpa [ZMod.natCast_eq_zero_iff] using z

theorem no_shallow_basis {p c m d B : ℕ} [Fact p.Prime] (hb : ¬ p^m ∣ B)
    (x y : I → twin p c m d) (q : I → ℕ) (hx : Subgroup.closure (Set.range x) = ⊤)
    (hq : ∀ i, q i - 1 ∣ B) (hpos : ∀ i, 0 < q i) : ¬ Rows x y q :=
  fun h => hb (depth_barrier clockMap (clock_whole p c m d) x y q hx hq hpos h)

end LabuteMildnessAndTameGaloisSystems

end
