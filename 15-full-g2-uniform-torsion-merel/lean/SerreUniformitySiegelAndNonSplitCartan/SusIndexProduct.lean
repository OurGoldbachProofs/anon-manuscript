import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces
import SerreUniformitySiegelAndNonSplitCartan.SusGIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem determinantOnto : Function.Surjective determinant := by
  intro a
  choose g hg using fun p : Nat.Primes =>
    Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) (a p)
  exact ⟨g, funext hg⟩

noncomputable def slSize (p : Nat.Primes) (e : ℕ) : ℕ :=
  Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (p.val ^ e)))

theorem relativeReduction (p : Nat.Primes) (e : ℕ) :
    0 < (reduction p e).ker.relIndex determinant.ker ∧
    (reduction p e).ker.relIndex determinant.ker ≤ slSize p e := by
  let : NeZero (p.val ^ e) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  rw [Subgroup.relIndex_ker]
  refine ⟨Nat.card_pos, ?_⟩
  let K := (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod (p.val ^ e))).ker
  have hK : determinant.ker.map (reduction p e) ≤ K := by
    rintro _ ⟨g, hg, rfl⟩
    have he : Matrix.GeneralLinearGroup.det (g p) = 1 :=
      congrFun (MonoidHom.mem_ker.mp hg) p
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map
      (PadicInt.toZModPow e) (g p)) = 1
    rw [Matrix.GeneralLinearGroup.map_det, he, map_one]
  change _ ≤ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (p.val ^ e)))
  rw [Nat.card_congr Matrix.SpecialLinearGroup.toGLKerEquiv.toEquiv]
  exact Nat.card_le_card_of_injective (Subgroup.inclusion hK) (Subgroup.inclusion_injective hK)

noncomputable def indexBound (d : ℕ) (S : Finset Nat.Primes) (e : Nat.Primes → ℕ) : ℕ :=
  d * ∏ p : S, slSize p.val (e p.val)

theorem integralIndex (H : Subgroup IntegralGroup) (S : Finset Nat.Primes)
    (e : Nat.Primes → ℕ) {d : ℕ}
    (hd : 0 < (H.map determinant).index ∧ (H.map determinant).index ≤ d)
    (contain : ∀ g : IntegralGroup, determinant g = 1 →
      (∀ p ∈ S, reduction p (e p) g = 1) → g ∈ H) :
    0 < H.index ∧ H.index ≤ indexBound d S e := by
  let K := fun p : S => (reduction p.val (e p.val)).ker
  have hn : (⨅ p, K p).relIndex determinant.ker ≠ 0 :=
    Subgroup.relIndex_iInf_ne_zero (fun p => (relativeReduction p.val _).1.ne')
  have sub : (⨅ p, K p) ⊓ determinant.ker ≤ H := by
    intro g hg
    exact contain g hg.2 fun p hp => (Subgroup.mem_iInf.mp hg.1) ⟨p, hp⟩
  have hpos : ((⨅ p, K p) ⊓ determinant.ker).relIndex determinant.ker ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    exact hn
  have hr := Subgroup.relIndex_le_of_le_left sub hpos
  rw [Subgroup.inf_relIndex_right] at hr
  rw [Adelic.mapIndexProduct determinant determinantOnto]
  refine ⟨Nat.mul_pos hd.1 (Nat.pos_of_ne_zero fun h =>
    hpos (Subgroup.relIndex_eq_zero_of_le_left sub h)), Nat.mul_le_mul hd.2 ?_⟩
  exact hr.trans ((Subgroup.relIndex_iInf_le K).trans
    (Finset.prod_le_prod fun p _ => (relativeReduction p.val _).2))

end SerreUniformitySiegelAndNonSplitCartan
