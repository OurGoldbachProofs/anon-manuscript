import CondensedDeep.IdentityFlags

/-! Descending through restrictions of a rectangular map.  Both sides
of the incidence calculation use actual kernels in the source. -/

noncomputable section
open Module Finset CondensedDeep CondensedDeep.Grass CondensedDeep.Newton CondensedDeep.Descent
open scoped Classical
namespace CondensedZenith.Direct
variable {q n b k l : ℕ} [Fact q.Prime] {V Y : Type}
    [AddCommGroup V] [AddCommGroup Y] [Module (ZMod q) V] [Module (ZMod q) Y]

def nullity (A : V →ₗ[ZMod q] Y) {l : ℕ} (U : Spaces q V l) :=
  finrank (ZMod q) (A.domRestrict U.val).ker

lemma meet (A : V →ₗ[ZMod q] Y) (U : Spaces q V l) :
    finrank (ZMod q) (U.val ⊓ A.ker : Submodule (ZMod q) V) = nullity A U := by
  have he : (A.domRestrict U.val).ker.map U.val.subtype = U.val ⊓ A.ker := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    intro hx
    exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [← he]
  exact (Submodule.equivMapOfInjective U.val.subtype U.val.subtype_injective _).finrank_eq.symm

variable [Fintype V]

lemma vanishes (A : V →ₗ[ZMod q] Y) (U : Spaces q V l) :
    nullity A U = l ↔ U.val ≤ A.ker := by
  rw [← meet]
  constructor
  · intro h
    have he : U.val ⊓ A.ker = U.val :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (U.property.trans h.symm).le
    exact inf_eq_left.mp he
  intro h
  rw [inf_eq_left.mpr h,U.property]

theorem restrict_incidence (hq : 3 ≤ q) (hd : finrank (ZMod q) V = n)
    (hk : k ≤ l) (hl : l ≤ n) (A : V →ₗ[ZMod q] Y) :
    (Fintype.card (Spaces q V k) : ℝ) * ∑ U : Spaces q V l, flag q l k (nullity A U) =
    Fintype.card (Spaces q V l) * ∑ W : Spaces q V k,
      if nullity A W = k then (1:ℝ) else 0 := by
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  apply mul_right_cancel₀ (flag_positive hp hk hl).ne'
  rw [mul_assoc,mul_assoc,sum_mul,sum_mul]
  simp_rw [fun U : Spaces q V l => flag_chain hq hk hl (nullity A U)]
  rw [mul_sum,mul_sum]
  calc
    _ = ∑ U : Spaces q V l, ∑ W : Spaces q V k,
        if W.val ≤ U.val ⊓ A.ker then (1:ℝ) else 0 := by
      exact sum_congr rfl fun U _ => (lower_sum hq _ (meet A U) hd (hk.trans hl)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun W _ => ?_
      by_cases h : W.val ≤ A.ker
      · simpa only [le_inf_iff,h,and_true,vanishes,ite_true,one_mul] using
          (upper_sum hq hd W l)
      simp only [le_inf_iff,h,and_false,vanishes,ite_false,sum_const_zero,zero_mul,mul_zero]

variable {ι : Type}

def read (A : ι → V →ₗ[ZMod q] Y) (l : ℕ) (U : Spaces q V l) (i j : ι) :=
  nullity (A i - A j) U

lemma read_le (A : ι → V →ₗ[ZMod q] Y) (l : ℕ) (U : Spaces q V l) (i j : ι) :
    read A l U i j ≤ l :=
  ((A i - A j).domRestrict U.val).ker.finrank_le.trans_eq U.property

def delta (k z : ℕ) : ℝ := if z = k then 1 else 0

theorem interchange (hq : 3 ≤ q) (hd : finrank (ZMod q) V = n)
    (A : ι → V →ₗ[ZMod q] Y) (hl : l ≤ n) (hk : k ≤ l) :
    mean (read A) l (flag q l k) = mean (read A) k (delta k) := by
  funext i j
  rw [mean,mean,← div_eq_inv_mul,← div_eq_inv_mul,
    div_eq_div_iff (spaces_pos hq hd hl).ne' (spaces_pos hq hd (hk.trans hl)).ne']
  exact (mul_comm ..).trans ((restrict_incidence hq hd hk hl (A i-A j)).trans (mul_comm ..))

omit [Fact q.Prime] in
lemma bounded (hq : 3 ≤ q) (k z : ℕ) : |delta k z| ≤ node q k z ^ k := by
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  by_cases he : z = k
  · simp [delta,he,node_last hp]
  simpa only [delta,ite_eq_right he,abs_zero] using (pow_nonneg (node_pos hp k z).le k)

theorem top (hq : 3 ≤ q) (hd : finrank (ZMod q) V = n)
    (A : ι → V →ₗ[ZMod q] Y) [DecidableEq ι] (ha : Function.Injective A) :
    mean (read A) n (delta n) = fun i j => if i = j then 1 else 0 := by
  funext i j
  have h (U : Spaces q V n) : read A n U i j = n ↔ i = j := by
    have he : U.val = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
      (((finrank_top _ _).trans hd).trans U.property.symm).le
    rw [read,vanishes,he,top_le_iff,LinearMap.ker_eq_top,sub_eq_zero,ha.eq_iff]
  rw [mean]
  simp_rw [delta,h]
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (spaces_pos hq hd le_rfl).ne']

end CondensedZenith.Direct
