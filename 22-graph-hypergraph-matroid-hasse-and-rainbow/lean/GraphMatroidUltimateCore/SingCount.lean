import GraphMatroidUltimateCore.SingRebase
import GraphMatroidUltimateCore.FlatFlags

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def verticalFlag (i j : CubeKey K) := shearFlag i j ∧ j.a.2 = 0 ∧ j.b.2 ≠ 0

def horizontalFlag (i j : CubeKey K) := shearFlag i j ∧ j.b.2 = 0 ∧ j.a.2 ≠ 0

def sumFlag (i j : CubeKey K) := shearFlag i j ∧ j.a.2 + j.b.2 = 0 ∧ j.a.2 ≠ 0

abbrev FlatEvents (P : CubeKey K → CubeKey K → Prop) :=
  {t : FlatRecord p // P t.1 t.2.1 ∧ flatStable t.2.2 t.1 ∧
    flatStable t.2.2 t.2.1 ∧ spreadPattern (pattern t.2.2)}

namespace Vertical

def entryTo (hp : 5 ≤ p) (x : Entry p) : FlatEvents (p:=p) verticalFlag :=
  ⟨(x.val.1.val.small,x.val.1.val.large,x.val.2),
    ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,x.val.1.property.2.2⟩,
    x.property.1,x.property.2,x.val.1.val.spread hp x.val.1.property _ x.property⟩

def data (i j : CubeKey K) : Vertical K :=
  ⟨i.b.1,i.u,i.w,j.b.1,j.b.2,j.m,j.u,j.w⟩

theorem entryBij (hp : 5 ≤ p) : Bijective (entryTo hp) := by
  constructor
  · intro x y e
    have hv : x.val.1.val = y.val.1.val :=
      congrArg (fun t : FlatEvents (p:=p) verticalFlag => data t.val.1 t.val.2.1) e
    have hf : x.val.2 = y.val.2 := congrArg (fun t => t.val.2.2) e
    exact Subtype.ext (Prod.ext (Subtype.ext hv) hf)
  rintro ⟨⟨i,j,f⟩,⟨hg,ha,hb⟩,hi,hj,hf⟩
  obtain ⟨hu,hv,hd,hd',hr,he⟩ := shearStandard hp f hf i j hg hi hj
  change j.a.2 = 0 at ha
  change j.b.2 ≠ 0 at hb
  rw [ha,mul_zero] at hr
  rw [hr,zero_add] at he
  have hm := mul_right_cancel₀ hb he
  rw [← hm] at hu
  rw [ha,hr] at hv
  have hu' : i = (data i j).small := hu
  have hv' : j = (data i j).large := hv
  have ht : (data i j).Holds f := ⟨hu' ▸ hi,hv' ▸ hj⟩
  exact ⟨⟨(⟨data i j,hd,hd',hb⟩,f),ht⟩,Subtype.ext (Prod.ext hu'.symm (Prod.ext hv'.symm rfl))⟩

end Vertical

theorem verticalFlag_dvd (hp : 5 ≤ p) : p^8 ∣ flatCount (p:=p) verticalFlag := by
  change p^8 ∣ Nat.card (FlatEvents (p:=p) verticalFlag)
  rw [← Nat.card_congr (Equiv.ofBijective _ (Vertical.entryBij hp))]
  exact Vertical.entryPower hp

end
end GraphMatroidUltimate
