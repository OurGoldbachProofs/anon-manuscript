import TwistCompatibility.Genus2.Local.Pencil
import TwistCompatibility.Genus2.Local.StarClassification
import TwistCompatibility.Genus2.Local.BlockRoots

noncomputable section
namespace TwistCompatibility.Genus2.Local
open Family Module
open TwistCompatibility.Genus2.Local.Star
local notation "𝔹" => ZMod 2

theorem nil_squared (d : Bits) : Star.N d ^ 2 = 0 := by
  rw [sq]
  apply LinearMap.ext
  exact Star.N_squared d

theorem star_pencil (d : Bits) (c : RootData) (a : 𝔹) :
    Pencil.graph (A d c a) (Star.N d) 0 = A d c a ∧
      Pencil.graph (A d c a) (Star.N d) 1 = A d c (a+1) := by
  constructor
  · simp [Pencil.graph,Pencil.update]
  · simp only [Pencil.graph,Pencil.update,one_pow,one_smul]
    rw [← Star.delta d c a,add_comm,sub_add_cancel]

theorem star_pencil_iso {d : Bits} {c : RootData} {ε : 𝔹}
    (hc : reversed c ε) (h : ∀ i, d i ≠ 0 → collision c i) (a z : 𝔹) (x y : V) :
    let M := Pencil.graph (A d c a) (Star.N d) z
    oddForm ε (x,M x) (y,M y) = 0 := by
  have hg (x : V) : (x,A d c a x) ∈ ramifiedL d c a := by
    rw [graph_exact,LinearMap.mem_graph_iff]
  have he (v w : V) : Pencil.odd weil ε (v,A d c a v) (w,A d c a w) = 0 := by
    have ht := ramified_isotropic hc h a _ (hg v) _ (hg w)
    rw [oddForm_apply] at ht
    rw [Pencil.odd]
    exact ht
  dsimp only
  rw [oddForm_apply]
  have h₁ := Pencil.isotropic weil ε (A := A d c a) (N := Star.N d)
    he (fun v w => (N_selfAdjoint d v w).symm) z x y
  rw [Pencil.odd] at h₁
  exact h₁

theorem star_transverse (d : Bits) (c : RootData) (a : 𝔹)
    {z w : 𝔹} (hz : z ≠ w) :
    Function.Bijective (Pencil.graph (A d c a) (Star.N d) z -
      Pencil.graph (A d c a) (Star.N d) w) :=
  Pencil.invertible_difference _ (nil_squared d) hz

/-- In the original plane coordinates, a toggled graph has the
same transvection formula as in dimension four. -/
def transvection (E : Edge.Cubic) : Module.End 𝔹 Pair := E.R - LinearMap.id

theorem plane_nil (E : Edge.Cubic) : transvection E ^ 2 = 0 := by
  rw [sq]
  apply LinearMap.ext
  intro x
  funext i
  change transvection E (transvection E x) i = (0 : 𝔹)
  fin_cases i <;> simp [transvection,Edge.Cubic.R]
  exact Or.inr (sub_self _)

theorem plane_endpoints (E : Edge.Cubic) (ε : 𝔹) (z : Bool) :
    (E.block ε).L true z =
      (Pencil.graph (E.block ε).base (transvection E) (if z then 1 else 0)).graph := by
  ext ⟨v,u⟩
  rw [Edge.graph_mem,LinearMap.mem_graph_iff,E.delta]
  cases z <;> simp [Pencil.graph,Pencil.update,transvection]

end TwistCompatibility.Genus2.Local
