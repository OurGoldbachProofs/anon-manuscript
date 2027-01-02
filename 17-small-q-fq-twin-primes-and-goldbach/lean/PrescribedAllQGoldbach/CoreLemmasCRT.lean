module
public import PrescribedAllQGoldbach.Defs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

variable {K : Type} [Field K] [Fintype K] {ι : Type} [Fintype ι]
local notation "R" => Polynomial K

def representative {M : R} := Function.surjInv (AdjoinRoot.mk_surjective (g := M))

omit [Fintype K] in
theorem mkRep {M : R} (x : AdjoinRoot M) : AdjoinRoot.mk M (representative x) = x :=
  Function.surjInv_eq _ _

def quotientSize {M : R} (hm : M ≠ 0) := (AdjoinRoot.powerBasis hm).basis.equivFun.toEquiv

theorem sizeMod {M : R} (hm : M ≠ 0) :
    Nat.card (AdjoinRoot M) = Fintype.card K ^ M.natDegree := by
  rw [Nat.card_congr (quotientSize hm), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, AdjoinRoot.powerBasis_dim]

def remainders (P : ι → R) (x : AdjoinRoot (∏ i, P i)) (i : ι) :=
  AdjoinRoot.mk (P i) (representative x)

theorem crtBijective (P : ι → R) (hp : ∀ i, P i ≠ 0)
    (hc : Pairwise fun i j => IsCoprime (P i) (P j)) :
    Function.Bijective (remainders P) := by
  classical
  have hn : (∏ i, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  let _ : Fintype (AdjoinRoot (∏ i, P i)) := Fintype.ofEquiv _ (quotientSize hn).symm
  let _ : ∀ i, Fintype (AdjoinRoot (P i)) := fun i => Fintype.ofEquiv _ (quotientSize (hp i)).symm
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    have hd : (∏ i, P i) ∣ representative x - representative y :=
      Finset.prod_dvd_of_coprime (fun i _ j _ hij => hc hij)
        (fun i _ => AdjoinRoot.mk_eq_mk.mp (congrFun h i))
    simpa only [mkRep] using AdjoinRoot.mk_eq_mk.mpr hd
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, sizeMod hn, Nat.card_pi,
      Polynomial.natDegree_prod _ _ (fun i _ => hp i), ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun i _ => (sizeMod (hp i)).symm)

def pack (M L : R) (x : AdjoinRoot M × AdjoinRoot L) :=
  AdjoinRoot.mk (M*L) (representative x.1 + M * representative x.2)

omit [Fintype K] in
theorem packBijective (M L : R) (hm : M ≠ 0) : Function.Bijective (pack M L) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    change AdjoinRoot.mk (M*L) (representative a + M*representative b) =
      AdjoinRoot.mk (M*L) (representative c + M*representative d) at h
    obtain ⟨w,hw⟩ := AdjoinRoot.mk_eq_mk.mp h
    have he : M ∣ representative a - representative c :=
      ⟨L*w - representative b + representative d, by linear_combination hw⟩
    have ac : a = c := by simpa only [mkRep] using AdjoinRoot.mk_eq_mk.mpr he
    subst c
    have hf : L ∣ representative b - representative d :=
      ⟨w,mul_left_cancel₀ hm (by linear_combination hw)⟩
    exact Prod.ext rfl (by simpa only [mkRep] using AdjoinRoot.mk_eq_mk.mpr hf)
  · intro x
    obtain ⟨F,rfl⟩ := AdjoinRoot.mk_surjective x
    let a := AdjoinRoot.mk M F
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_eq_mk.mp (mkRep a).symm
    let d := AdjoinRoot.mk L b
    obtain ⟨w,hw⟩ := AdjoinRoot.mk_eq_mk.mp (mkRep d)
    refine ⟨(a,d), AdjoinRoot.mk_eq_mk.mpr ⟨w,?_⟩⟩
    change representative a + M*representative d - F = M*L*w
    change F - representative a = M*b at hb
    change representative d - b = L*w at hw
    linear_combination M*hw - hb

def forbidden (P H : R) (a : Kˣ) : Finset (AdjoinRoot P) := by
  classical
  exact {0, AdjoinRoot.mk P (-Polynomial.C ((a⁻¹).val) * H)}

theorem localCount (P H : R) (a : Kˣ) (hp : P ≠ 0) :
    (Nat.card {r : AdjoinRoot P // r ∉ forbidden P H a} : ℝ) =
    (Fintype.card K : ℝ)^P.natDegree * localV H P := by
  classical
  let _ := Fintype.ofEquiv _ (quotientSize hp).symm
  have h : AdjoinRoot.mk P (-Polynomial.C ((a⁻¹).val) * H) = 0 ↔ P ∣ H := by
    rw [AdjoinRoot.mk_eq_zero]
    constructor
    · intro hd
      have he := dvd_mul_of_dvd_right hd (-Polynomial.C a.val)
      simpa [← mul_assoc, ← map_mul] using he
    · exact fun hd => dvd_mul_of_dvd_right hd _
  have e : (forbidden P H a).card = if P ∣ H then 1 else 2 := by
    unfold forbidden
    by_cases hd : P ∣ H
    · rw [h.mpr hd]; simp [hd]
    · have hn := Ne.symm (mt h.mp hd)
      rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hn)]
      simp [hd]
  have f : Nat.card {r : AdjoinRoot P // r ∉ forbidden P H a} =
      Fintype.card (AdjoinRoot P) - (forbidden P H a).card := by
    rw [← Finset.card_compl, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun r => Finset.mem_compl.symm))
  rw [f, Nat.cast_sub (forbidden P H a).card_le_univ, e,
    ← Nat.card_eq_fintype_card, sizeMod hp, Nat.cast_pow]
  have hn : (Fintype.card K : ℝ)^P.natDegree ≠ 0 := by positivity
  unfold localV
  split <;> push_cast <;> field_simp

def good (P : ι → R) (L H : R) (a : Kˣ) (x : AdjoinRoot ((∏ i, P i)*L)) :=
  ∀ i, AdjoinRoot.mk (P i) (representative x) ∉ forbidden (P i) H a

theorem admissibleClasses (P : ι → R) (L H : R) (a : Kˣ) (top : ℕ)
    (hp : ∀ i, P i ≠ 0) (hl : L ≠ 0)
    (hc : Pairwise fun i j => IsCoprime (P i) (P j)) :
    (Nat.card ((Fin top → K) × {x // good P L H a x}) : ℝ) =
    (Fintype.card K : ℝ)^(top + ((∏ i, P i)*L).natDegree) *
      ∏ i, localV H (P i) := by
  classical
  let M := ∏ i, P i
  have hm : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  let E := Equiv.ofBijective _ (packBijective M L hm)
  let F := Equiv.ofBijective _ (crtBijective P hp hc)
  let G := E.symm.trans (Equiv.prodCongr F (Equiv.refl (AdjoinRoot L)))
  have eq (x : AdjoinRoot (M*L)) (i : ι) :
      AdjoinRoot.mk (P i) (representative x) = (G x).1 i := by
    obtain ⟨⟨r,s⟩,rfl⟩ := E.surjective x
    simp only [G, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    change AdjoinRoot.mk (P i) (representative (pack M L (r,s))) =
      AdjoinRoot.mk (P i) (representative r)
    have hd : P i ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    apply AdjoinRoot.mk_eq_mk.mpr
    have hv := AdjoinRoot.mk_eq_mk.mp (mkRep (pack M L (r,s)))
    change M*L ∣ representative (pack M L (r,s)) - (representative r + M*representative s) at hv
    rw [← sub_sub] at hv
    exact (dvd_sub_left (dvd_mul_of_dvd_left hd (representative s))).mp
      ((dvd_mul_of_dvd_left hd L).trans hv)
  let T := fun y : (i : ι) → AdjoinRoot (P i) => ∀ i, y i ∉ forbidden (P i) H a
  have e : {x // good P L H a x} ≃
      ((i : ι) → {r : AdjoinRoot (P i) // r ∉ forbidden (P i) H a}) × AdjoinRoot L := by
    refine (G.subtypeEquiv (q := fun y => T y.1) ?_).trans ?_
    · intro x
      simp only [good,T,eq]
    · exact (show {y : ((i : ι) → AdjoinRoot (P i)) × AdjoinRoot L // T y.1} ≃
          {y // T y} × AdjoinRoot L from
        ⟨fun y => (⟨y.val.1,y.property⟩,y.val.2),fun y => ⟨(y.1,y.2),y.1.property⟩,
         fun _ => rfl,fun _ => rfl⟩).trans (Equiv.prodCongr (Equiv.subtypePiEquivPi (β := fun i => AdjoinRoot (P i)) (p := fun i r => r ∉ forbidden (P i) H a)) (Equiv.refl _))
  rw [Nat.card_prod, Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_pi, sizeMod hl,
     Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Polynomial.natDegree_mul hm hl, Polynomial.natDegree_prod _ _ (fun i _ => hp i)]
  push_cast
  rw [Finset.prod_congr rfl (fun i _ => localCount (P i) H a (hp i)),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, pow_add]
  ring

end
end PrescribedAllQGoldbach
