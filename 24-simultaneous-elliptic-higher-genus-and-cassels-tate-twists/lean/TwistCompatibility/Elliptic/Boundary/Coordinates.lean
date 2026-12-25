import TwistCompatibility.Elliptic.Boundary.Space
import TwistCompatibility.Elliptic.Ports

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
abbrev Pair := Upstream.Graph.V F

def colE (x : ℕ) : Pair := ![vec x 0 + vec x 6, vec x 3 + vec x 7]
def colF (x : ℕ) : Pair := ![vec x 0 + vec x 1, vec x 3 + vec x 4]
def colH (x : ℕ) : Pair := ![vec x 6,vec x 7]
def colC (x : ℕ) : Pair := ![vec x 2,vec x 5]

def combine (x y : Pair) : Pair →ₗ[F] Pair where
  toFun p := p 0 • x + p 1 • y
  map_add' p q := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' c p := by simp only [RingHom.id_apply,Pi.smul_apply,smul_add,smul_smul,smul_eq_mul]

def planePorts (x y : ℕ) : Ports F 2 where
  E := combine (colE x) (colE y)
  F := combine (colF x) (colF y)
  h := combine (colH x) (colH y)
  c := combine (colC x) (colC y)

end TwistCompatibility.Elliptic.Boundary
