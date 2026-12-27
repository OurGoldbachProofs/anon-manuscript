import Mathlib
import UniformDynamicalOrbits.Scaling
import UniformDynamicalOrbits.HeightInputs
import UniformDynamicalOrbits.InverseLevels
import UniformDynamicalOrbits.PrimitiveMass
import UniformDynamicalOrbits.IntegralSlots
import UniformDynamicalOrbits.GroupCurves
import UniformDynamicalOrbits.GeometryInputs
import UniformDynamicalOrbits.LocalContacts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits

/-- Specialize the moving-mark estimate at eight simple preimages and
deduct both repeated valuations and all previously used places. -/
theorem simplePrimitive {X V : Type*} [DecidableEq V]
    {outside : X → Prop} {logCanonical discr radical ample cost : X → ℝ}
    {eps C B base Y E : ℝ} (hV : HeightInputs.TruncatedVojta outside
      logCanonical discr radical ample eps C)
    (hD : HeightInputs.GeneratedDiscriminant discr cost B) {x : X} (hx : outside x)
    (lower : (8 - 2) * Y ≤ logCanonical x + base)
    (small : eps * ample x ≤ Y + base)
    (T old : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (ord : ℕ → V → ℕ) (n : ℕ)
    (present : ∀ v ∈ T, 0 < ord n v)
    (cover : ∀ v ∈ T, ∀ i < n, 0 < ord i v → v ∈ old)
    (discard : radical x + (B * cost x + 2 * base + C) ≤ PrimitiveMass.mass w T + E)
    (full : (∑ v ∈ T, (ord n v : ℝ) * w v) ≤ 8 * Y + E)
    (past : PrimitiveMass.mass w old ≤ Y + E)
    (scale : 4 * E < Y) :
    ∃ v ∈ T, ord n v = 1 ∧ Obstructions.Fresh (fun i u => 0 < ord i u) n v := by
  have h := HeightInputs.movingMarks (r := 8) hV hD hx lower small
  have rad : 5 * Y - E ≤ PrimitiveMass.mass w T := by linarith
  have pos := PrimitiveMass.simpleSurplus T old (ord n) hw present rad full past
  obtain ⟨v, hv, hv'⟩ := PrimitiveMass.acquirePrime _ old w (fun i u => 0 < ord i u) n
    (fun v hv => present v (Finset.mem_filter.mp hv).1)
    (fun v hv => cover v (Finset.mem_filter.mp hv).1)
    ((sub_pos.mpr scale).trans_le pos)
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hv
  exact ⟨v, a, b, hv'⟩

theorem ordinaryPrimitive {V : Type*} [DecidableEq V] (T old : Finset V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (contact : ℕ → V → Prop) (n : ℕ)
    (present : ∀ v ∈ T, contact n v)
    (cover : ∀ v ∈ T, ∀ i < n, contact i v → v ∈ old)
    {E Y : ℝ} (rad : 5*Y - E ≤ PrimitiveMass.mass w T)
    (past : PrimitiveMass.mass w old ≤ Y+E) (scale : E < 2*Y) :
    ∃ v ∈ T, Obstructions.Fresh contact n v := by
  have pos := PrimitiveMass.ordinarySurplus T old hw rad past
  exact PrimitiveMass.acquirePrime T old w contact n present cover (by linarith)

/-- Counting step for early, intermediate and late visits, allowing a
separation length greater than one for quasi-integral visits. -/
theorem siegelCount {V : Type*} [DecidableEq V] (S : Finset V)
    (hits early late : Finset ℕ) (p : ℕ → V) {L d M : ℕ} {W T b : ℝ}
    (hd : 2 ≤ d) (hW : 0 < W) (hL : 0 < L)
    (hlo : ∀ n ∈ hits \ (early ∪ late), T ≤ (d : ℝ)^n * W)
    (hhi : ∀ n ∈ hits \ (early ∪ late), (d : ℝ)^n * W < (d : ℝ)^M * T)
    (hp : ∀ i ∈ early ∪ late, p i ∈ S) (proximity : ℕ → V → ℝ)
    (chosen : ∀ i ∈ early, b < proximity i (p i))
    (collision : ∀ i ∈ early, ∀ j ∈ early, i < j →
      ∀ v, min (proximity i v) (proximity j v) ≤ b)
    (older : ∀ i ∈ early, ∀ j ∈ late, i < j)
    (disjoint : ∀ i ∈ early, ∀ j ∈ late, p i ≠ p j)
    (lateGap : IntegralSlots.Separated late L p) :
    hits.card ≤ S.card * L + M := by
  have he := IntegralSlots.earlySeparation early p proximity b chosen collision
  have all := IntegralSlots.joinTimes early late p L hL he lateGap older disjoint
  exact IntegralSlots.discardWindow hits _ S hL p hp all
    (IntegralSlots.middleWindow _ hd hW hlo hhi)

/-- A uniform count from rational points on the normalization of one
bounded pullback, including all singular points and both initial strips. -/
theorem intersectionCount {X J Y C : Type*} [DecidableEq X]
    (x y : ℕ → X) (I : Finset (ℕ × ℕ)) (hx : Function.Injective x)
    (hy : Function.Injective y) (meet : CurveCover.Meetings x y I)
    (r s : ℕ) (components : Finset J) (curve : J → C)
    (points : J → Finset Y) (image : J → Y → X × X) (singular : Finset (X × X))
    {genus degree : C → ℕ} {rational : C → Set Y} {G D B : ℕ}
    (hg : GeometryInputs.SmoothCurveBound genus degree rational G D B)
    (good : ∀ j ∈ components, 2 ≤ genus (curve j) ∧ genus (curve j) ≤ G ∧
      degree (curve j) ≤ D ∧ (↑(points j) : Set Y) ⊆ rational (curve j))
    (pull : ∀ t ∈ I, r ≤ t.1 → s ≤ t.2 → (x (t.1-r), y (t.2-s)) ∈
      singular ∪ components.biUnion (fun j => (points j).image (image j))) :
    I.card ≤ r+s + (singular.card + components.card * B) := by
  have bound := GeometryInputs.countComponents hg components curve points image singular good
  exact (CurveCover.pullbackCount x y I hx hy meet r s _ pull).trans
    (Nat.add_le_add_left bound _)

end UniformDynamicalOrbits

#print axioms UniformDynamicalOrbits.simplePrimitive
#print axioms UniformDynamicalOrbits.ordinaryPrimitive
#print axioms UniformDynamicalOrbits.siegelCount
#print axioms UniformDynamicalOrbits.intersectionCount
