import AffineShiftedStrip.PrimeLayers
import AffineShiftedStrip.AbsoluteMass

namespace AffineShiftedStrip.PrimeLayers
open Finset Polynomial Places Singular AffineShiftedStrip.Affine Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [Fintype K] {h : K[X]}

def vectors (h : K[X]) (m : ℕ) : AdjoinRoot h → ℝ :=
  v (fun A : layer h m => AdjoinRoot.mk h A.val) (fun A => mangoldt A.1)

theorem on_units (h : K[X]) (m : ℕ) (A : layer h m) :
    starUnit (AdjoinRoot.mk h A.val) = 1 := by
  rw [starUnit,ite_eq_left (unit_residue.mpr (layer_mem.mp A.2).2)]

section Quotient
variable [Fintype (AdjoinRoot h)]

theorem vector_mass (h : K[X]) [Fintype (AdjoinRoot h)] (m : ℕ) :
    L (vectors h m) = mass h m := by
  rw [vectors,L_v]
  simp only [on_units,one_mul,mass]
  exact Finset.sum_attach _ mangoldt

theorem quotient_totient (hh : h.Monic) :
    phi (AdjoinRoot h) = totient h := by
  let : Fintype (Monics K h.natDegree) := Fintype.ofEquiv _ (monicEquiv _ _).symm
  rw [unit_count hh]
  symm
  apply Fintype.sum_equiv (residues hh)
  intro A
  change _ = starUnit (AdjoinRoot.mk h A.val)
  simp [starUnit,unit_residue]

theorem shifted_count (m n : ℕ) (c : K[X]) (u : (AdjoinRoot h)ˣ)
    (hu : (u:AdjoinRoot h) = AdjoinRoot.mk h c) :
    count (vectors h m) (vectors h n) (perm 1 u 0) =
      pairCount (layer h m) (layer h n) h c mangoldt := by
  rw [vectors,vectors,double_count]
  unfold pairCount
  rw [← sum_attach (layer h m)]
  apply sum_congr rfl
  intro A _
  rw [← sum_attach (layer h n)]
  apply sum_congr rfl
  intro B _
  have eq : AdjoinRoot.mk h B.val = perm 1 u 0 (AdjoinRoot.mk h A.val) ↔
      h ∣ B.val - c * A.val := by
    simp only [perm,Equiv.coe_fn_mk,inv_one,Units.val_one,one_mul,add_zero,hu,
      ← map_mul,AdjoinRoot.mk_eq_mk]
  simp only [on_units,one_mul,eq]

theorem supported (h : K[X]) (m : ℕ) : Supported (vectors h m) := v_supported _ _

theorem centered_count (hh : h.Monic) (m n : ℕ) (c : K[X]) (hc : IsCoprime c h) :
    U (vectors h m) (vectors h n) (perm 1 (unit_residue.mpr hc).unit 0) =
      pairCount (layer h m) (layer h n) h c mangoldt - mass h m*mass h n/totient h := by
  rw [zero_shift _ _ _ _ (supported h m) (supported h n),shifted_count m n c (unit_residue.mpr hc).unit rfl,
    vector_mass,vector_mass,quotient_totient hh]

def diagonalEntry (h : K[X]) [Fintype (AdjoinRoot h)] (a : ℝ) (m : ℕ) :=
  let q : ℝ := Fintype.card K
  strip q a h.natDegree m m *
    ((U (vectors h m) (vectors h m) (perm 1 1 0) -
      ∑ A ∈ layer h m, (mangoldt A)^2) / q^m)

theorem diagonal_formula (hh : h.Monic) (a : ℝ) (m : ℕ) (short : m < h.natDegree) :
    diagonalEntry h a m = strip (Fintype.card K) a h.natDegree m m *
      (-(mass h m)^2/((Fintype.card K:ℝ)^m*totient h)) := by
  have H := shortDiagonal (layer h m) h mangoldt
    (fun A hA => (layer_mem.mp hA).1.2.trans_lt short)
  unfold diagonalEntry
  dsimp only
  rw [zero_shift _ _ _ _ (supported h m) (supported h m),
    shifted_count m m 1 (1 : (AdjoinRoot h)ˣ) (by simp),H,vector_mass,quotient_totient hh]
  ring

theorem diagonal_obstruction (hh : h.Monic) (a : ℝ) (ha : 0 ≤ a)
    (m : ℕ) (hd : h.natDegree = m+1) (hm : 3 ≤ m) :
    let q : ℝ := Fintype.card K
    |diagonalEntry h a m| =
      weight q a m / weight q a (m+1) * ((mass h m)^2 / (q^m*totient h)) ∧
    q^h.natDegree/(4*q*totient h) ≤ |diagonalEntry h a m| ∧
    ordinaryInf h ≤ 4*q*|diagonalEntry h a m| ∧
    1 ≤ 4*q*|diagonalEntry h a m| := by
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by
    unfold q
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hl := mass_lower hh.ne_zero (show 0 < m by omega)
  rw [hd,Nat.cast_add,Nat.cast_one] at hl
  have hphi := totient_pos hh
  have hp : 0 < q := by linarith
  have hb := operatorA q a _ _ hq ha m hm hl hphi
  have he : |diagonalEntry h a m| =
      |strip q a (m+1) m m * (-(mass h m)^2/(q^m*totient h))| := by
    rw [diagonal_formula hh _ _ (by omega),hd,Nat.cast_add,Nat.cast_one]
  have hr : q^h.natDegree/(4*q*totient h) ≤ |diagonalEntry h a m| := by
    rw [he,hd]; exact hb.2
  have scale : q^h.natDegree/totient h ≤ 4*q*|diagonalEntry h a m| := by
    rw [div_le_iff₀ hphi]
    exact ((div_le_iff₀ (by positivity : 0 < 4*q*totient h)).mp hr).trans_eq (by ring)
  have hle : totient h ≤ q^h.natDegree := by
    let : Fintype (Monics K h.natDegree) := Fintype.ofEquiv _ (monicEquiv _ _).symm
    rw [unit_count hh]
    calc
      _ ≤ ∑ _ : Monics K h.natDegree, (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp [monic_card,q]
  exact ⟨he.trans hb.1,hr,(singular_totient hh).trans scale,((one_le_div hphi).mpr hle).trans scale⟩

end Quotient

def centerError (h : K[X]) (a : ℝ) (m n : ℕ) :=
  let q : ℝ := Fintype.card K
  strip q a h.natDegree m n *
    ((q^((m:ℝ)+n)-mass h m*mass h n)*q^(-((m:ℝ)+n)/2)/totient h)

theorem center_diverges (hh : h.Monic) (a : ℝ) (ha : a < 1/2) (m : ℕ)
    (gap : mass h m < (Fintype.card K:ℝ)^m) :
    Tendsto (centerError h a m) atTop atTop := by
  have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have low : 0 ≤ mass h m := sum_nonneg fun i _ => by unfold mangoldt; split <;> positivity
  rw [← Real.rpow_natCast] at gap
  exact textUnbounded _ _ _ _ _ _ hq ha (by positivity) low gap (totient_pos hh) _
    (fun n => by rw [Real.rpow_natCast]; exact mass_le h n)

theorem every_modulus (hh : h.Monic) (hu : ¬ IsUnit h) (a : ℝ) (ha : a < 1/2) :
    ∃ m : ℕ, 0 < m ∧ Tendsto (centerError h a m) atTop atTop := by
  obtain ⟨m,hm,gap⟩ := gap_exists hh.ne_zero hu
  exact ⟨m,hm,center_diverges hh a ha m gap⟩

end
end AffineShiftedStrip.PrimeLayers
