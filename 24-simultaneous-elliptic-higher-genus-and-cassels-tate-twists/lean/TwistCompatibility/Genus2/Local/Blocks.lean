import TwistCompatibility.Genus2.Family.Branch

noncomputable section
namespace TwistCompatibility.Genus2.Local.Edge
open Family Module LinearMap
local notation "𝔹" => ZMod 2
abbrev Site := Pair × Pair
abbrev Space := Submodule 𝔹 Site

/-- In each triple the deeper pair, if any, consists of leaves 1 and 2.
The first leaf is the singleton used for the local coordinate. -/
structure Block where
  pair : Bool
  depth : ℕ
  nonsplit : Bool
  base : Module.End 𝔹 Pair

def Block.n (E : Block) : 𝔹 := if E.pair then (E.depth : 𝔹) else 0

def Block.delta (E : Block) : Module.End 𝔹 Pair where
  toFun v := ![v 0,v 1 + E.n * v 0]
  map_add' := by intros; ext i; fin_cases i <;> simp [mul_add]; abel
  map_smul' := by intros; ext i; fin_cases i <;> simp [mul_add,mul_left_comm]

theorem delta_sq (E : Block) : Function.Involutive E.delta := by
  intro v
  ext i
  fin_cases i <;> simp [Block.delta,add_assoc,CharTwo.add_self_eq_zero]

def vertical : Pair →ₗ[𝔹] Site := LinearMap.inr _ _ _

def pairMap (n : 𝔹) (d : Bool) : Pair →ₗ[𝔹] Site where
  toFun x := if d then (![0,n*x 0],x) else (![0,x 0],![0,x 1])
  map_add' := by
    intro x y
    cases d <;> ext i <;> fin_cases i <;> simp [mul_add]
  map_smul' := by
    intro c x
    cases d <;> ext i <;> fin_cases i <;> simp [mul_left_comm]

def Block.param (E : Block) (t z : Bool) : Pair →ₗ[𝔹] Site :=
  if t then LinearMap.id.prod (E.base + if z then E.delta else 0)
  else if E.pair then pairMap E.n (E.nonsplit ^^ z) else vertical

def Block.L (E : Block) (t z : Bool) : Space := LinearMap.range (E.param t z)

theorem param_inj (E : Block) (t z : Bool) : Function.Injective (E.param t z) := by
  intro x y h
  cases t
  · by_cases hp : E.pair = true
    · cases hd : E.nonsplit ^^ z
      · simp [Block.param,hp,hd,pairMap] at h
        ext i; fin_cases i <;> simp [h]
      · simpa [Block.param,hp,hd,pairMap] using (congrArg Prod.snd h)
    · simpa [Block.param,hp,vertical] using h
  · exact congrArg Prod.fst h

theorem dimension (E : Block) (t z : Bool) : finrank 𝔹 (E.L t z) = 2 := by
  rw [Block.L,LinearMap.finrank_range_of_inj (param_inj _ _ _)]
  simp [Pair]

theorem graph_mem (E : Block) (z : Bool) (v u : Pair) :
    (v,u) ∈ E.L true z ↔ u = E.base v + if z then E.delta v else 0 := by
  cases z <;> simp [Block.L,Block.param,LinearMap.mem_range,eq_comm]

theorem unit_mem (E : Block) (z : Bool) (v u : Pair) :
    (v,u) ∈ E.L false z ↔
      if E.pair then v 0 = 0 ∧
        (if E.nonsplit ^^ z then v 1 = E.n * u 0 else u 0 = 0)
      else v = 0 := by
  by_cases hp : E.pair = true
  · cases hd : E.nonsplit ^^ z
    · simp [Block.L,Block.param,hp,hd,LinearMap.mem_range,pairMap]
      constructor
      · rintro ⟨x,rfl,rfl⟩; exact ⟨rfl,rfl⟩
      · rintro ⟨hv,hu⟩
        refine ⟨![v 1,u 1],?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [hu,hv]
    · simp [Block.L,Block.param,hp,hd,LinearMap.mem_range,pairMap]
      constructor
      · intro h; rw [← h]; exact ⟨rfl,rfl⟩
      · rintro ⟨hv,hw⟩
        ext i; fin_cases i <;> simp [hv,hw]
  · simp [Block.L,Block.param,hp,LinearMap.mem_range,vertical,eq_comm]

def axis : 𝔹 →ₗ[𝔹] Site where
  toFun a := (0,![0,a])
  map_add' := by intros; ext i <;> fin_cases i <;> simp
  map_smul' := by intros; ext i <;> fin_cases i <;> simp

theorem graph_inter (E : Block) : E.L true false ⊓ E.L true true = ⊥ := by
  apply eq_bot_iff.mpr
  rintro ⟨v,u⟩ h
  simp [graph_mem] at h
  have hz : E.delta v = 0 := by rw [h.1] at h; exact (add_eq_left.mp h.2.symm)
  have hv : v = 0 := (delta_sq E).injective (hz.trans (map_zero _).symm)
  simp [hv,h.1]

theorem pair_inter (E : Block) (hp : E.pair = true) :
    E.L false false ⊓ E.L false true = LinearMap.range axis := by
  ext ⟨v,u⟩
  simp only [Submodule.mem_inf,unit_mem,hp,LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨u 1,?_⟩
    cases hd : E.nonsplit <;> simp [hd] at h <;>
      ext i <;> fin_cases i <;> simp [axis] <;> grind
  · rintro ⟨a,h⟩
    have hv : v = 0 := (congrArg Prod.fst h).symm
    have hu : u = ![0,a] := (congrArg Prod.snd h).symm
    cases E.nonsplit <;> simp [hv,hu]

def Block.r (E : Block) (t : Bool) : ℕ := if t then 2 else if E.pair then 1 else 0

theorem block_table (E : Block) (t : Bool) :
    finrank 𝔹 (E.L t false ⊓ E.L t true : Space) + E.r t = 2 := by
  cases t
  · cases hp : E.pair
    · have he : E.L false false = E.L false true := by simp [Block.L,Block.param,hp]
      rw [he,inf_idem,dimension]; simp [Block.r,hp]
    · have hi : Function.Injective axis := fun _ _ h => congrArg (fun v => v.2 1) h
      rw [pair_inter _ hp,finrank_range_of_inj hi]
      simp [Block.r,hp]
  · rw [graph_inter,finrank_bot]; simp [Block.r]

end TwistCompatibility.Genus2.Local.Edge
