import GraphMatroidUltimateCore.ShearBasic
import GraphMatroidUltimateCore.ShearCount

/-!
Every admissible commuting pair has six independent parameters in addition
to its slopes. Its fixed count with the spread condition is independent
of all parameters. In particular the total is divisible by the tenth power.
-/

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

open Finset

abbrev ShearRecords (p : ℕ) [Fact p.Prime] :=
  {t : FlatRecord p // regularFlag t.1 t.2.1 ∧ flatStable t.2.2 t.1 ∧
    flatStable t.2.2 t.2.1 ∧ spreadPattern (pattern t.2.2)}

def shearFlatten (t : Σ a : ShearData p, ShearMaps a) : ShearRecords p :=
  ⟨(shearFirst t.1,shearSecond t.1,t.2.val),shearRegular t.1,t.2.property⟩

theorem shearFlatten_bij (hp : 5 ≤ p) : Bijective (shearFlatten (p:=p)) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    have ht : shearFirst a = shearFirst b := congrArg (fun z => z.val.1) e
    have hl : shearSecond a = shearSecond b := congrArg (fun z => z.val.2.1) e
    obtain rfl := shearUnique a b ht hl
    have he : x = y := Subtype.ext (congrArg (fun z => z.val.2.2) e)
    rw [he]
  · rintro ⟨⟨i,j,f⟩,⟨hg,hb,hc,hz⟩,hi,hj,hf⟩
    obtain ⟨ht,hl,hd,he,hr,hm⟩ := shearStandard hp f hf i j hg hi hj
    let a : ShearData p := ⟨⟨i.b.1,j.a.2,j.b.2,i.m,j.l,hd,he,hb,hc,hz,hr,hm⟩,
      j.b.1,j.m,i.u,i.w,j.u,j.w⟩
    have et : shearFirst a = i := ht.symm
    have el : shearSecond a = j := hl.symm
    refine ⟨⟨a,⟨f,?_,?_,hf⟩⟩,?_⟩
    · rw [et]; exact hi
    · rw [el]; exact hj
    · exact Subtype.ext (Prod.ext et (Prod.ext el rfl))

theorem regularFlag_total (hp : 5 ≤ p) :
    (flatCount (p:=p) regularFlag : ℤ) =
      (Nat.card (ShearBase p) : ℤ) * (p : ℤ)^6 * regularShearCount (0 : K) := by
  classical
  let := Fintype.ofFinite (ShearData p)
  change (Nat.card (ShearRecords p) : ℤ) = _
  rw [← Nat.card_congr (Equiv.ofBijective _ (shearFlatten_bij hp)),Nat.card_sigma,Nat.cast_sum]
  simp only [shearMaps_count hp,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,shearData_card,Nat.cast_mul,Nat.cast_pow]

theorem regularFlag_tenth (hp : 5 ≤ p) : p^10 ∣ flatCount (p:=p) regularFlag := by
  rw [← Int.natCast_dvd_natCast,Nat.cast_pow,regularFlag_total hp]
  obtain ⟨z,hz⟩ := regularShearFourth hp 0
  exact ⟨Nat.card (ShearBase p) * z,by rw [hz]; ring⟩

theorem regularFlag_dvd (hp : 5 ≤ p) : p^8 ∣ flatCount (p:=p) regularFlag :=
  dvd_trans (pow_dvd_pow p (by decide : 8 ≤ 10)) (regularFlag_tenth hp)

end
end GraphMatroidUltimate
