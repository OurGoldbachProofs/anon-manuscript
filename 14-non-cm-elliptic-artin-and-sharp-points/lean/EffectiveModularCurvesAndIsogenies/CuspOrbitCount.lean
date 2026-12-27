module
public import EffectiveModularCurvesAndIsogenies.ParabolicOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open scoped MatrixGroups

abbrev CuspLabels (n : ℕ) :=
  Σ d : ↥n.divisors, (ZMod (Nat.gcd d.val (n/d.val)))ˣ

theorem choose_representative (n : ℕ) (d : ↥n.divisors)
    (u : (ZMod (Nat.gcd d.val (n/d.val)))ˣ) :
    ∃ A : SL(2, ℤ), A 1 0 = d.val ∧
      (A 0 0 : ZMod (Nat.gcd d.val (n/d.val))) = u.val := by
  have : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  have hd := Nat.gcd_dvd_left d.val (n/d.val)
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hd u
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective v.val
  have hc := (ZMod.isUnit_intCast_iff_isCoprime a d.val).mp (ha.symm ▸ v.isUnit)
  obtain ⟨b,c,h⟩ := hc
  let A : SL(2, ℤ) := ⟨!![a,-b; (d.val:ℤ),c], by
    rw [Matrix.det_fin_two]
    change a*c - -b*(d.val:ℤ) = 1
    linear_combination h⟩
  refine ⟨A,rfl,?_⟩
  change (a : ZMod _) = u.val
  rw [← hv]
  change _ = (ZMod.castHom hd _) v.val
  rw [← ha, map_intCast]

theorem all_cusp_orbits (n : ℕ) (hn : 0 < n) :
    Nat.card (ParabolicOrbits n) = cusp n := by
  classical
  choose f hf using choose_representative n
  let decode : CuspLabels n → ParabolicOrbits n := fun z => cuspOf n (f z.1 z.2)
  have hinj : Function.Injective decode := by
    rintro ⟨d,u⟩ ⟨e,v⟩ eq
    change cuspOf n (f d u) = cuspOf n (f e v) at eq
    have de : d = e := Subtype.ext (Nat.dvd_antisymm
      (cusp_denominator (hf d u).1 (hf e v).1 (Nat.mem_divisors.mp d.property).1 eq)
      (cusp_denominator (hf e v).1 (hf d u).1 (Nat.mem_divisors.mp e.property).1 eq.symm))
    subst e
    have uv := cusp_numerator (hf d u).1 (hf d v).1 d.property eq
    rw [(hf d u).2, (hf d v).2] at uv
    rw [Units.ext uv]
  have hsur : Function.Surjective decode := by
    intro z
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨d,hd,c,hb,hc⟩ := normalize_denominator n hn (B 1 0)
    let g := Nat.gcd d (n/d)
    have hdg : (g:ℤ) ∣ d := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hmg : (g:ℤ) ∣ (↑(n/d):ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hu := (ZMod.isUnit_intCast_iff_isCoprime c g).mpr
      (hc.of_isCoprime_of_dvd_left hmg)
    have hv := (ZMod.isUnit_intCast_iff_isCoprime (B 0 0) g).mpr
      ((primitive_column B).of_isCoprime_of_dvd_left (hb.symm ▸ dvd_mul_of_dvd_left hdg c))
    let u := hu.unit⁻¹ * hv.unit
    let t : ↥n.divisors := ⟨d,hd⟩
    refine ⟨⟨t,u⟩,move_cusp (hf t u).1 hb (Nat.mem_divisors.mp hd).1 hc ?_⟩
    rw [(hf t u).2]
    change (B 0 0 : ZMod g) = (c : ZMod g) * (↑(hu.unit⁻¹ * hv.unit) : ZMod g)
    rw [Units.val_mul, ← mul_assoc]
    simp
  have nf (d : ↥n.divisors) : NeZero (Nat.gcd d.val (n/d.val)) :=
    ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors d.property)).ne'⟩
  rw [Nat.card_congr (Equiv.ofBijective decode ⟨hinj,hsur⟩).symm, cusp_formula n hn]
  unfold CuspLabels
  rw [Nat.card_sigma, ← Finset.sum_attach n.divisors]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

#print axioms choose_representative
#print axioms all_cusp_orbits
end EffectiveModularCurvesAndIsogenies
