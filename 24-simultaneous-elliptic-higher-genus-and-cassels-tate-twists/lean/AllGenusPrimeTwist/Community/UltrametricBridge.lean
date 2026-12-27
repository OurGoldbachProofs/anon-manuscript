import AllGenusPrimeTwist
import Conjectures.Erdos.Ms24AllgenusUltrametricOddClusterSplittingAndEndpoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Standalone ultrametric cluster-tree bridge connecting the harvested
`Ms24AllgenusUltrametricOddClusterSplittingAndEndpoints` theorem directly into
`AllGenusPrimeTwist.Cluster` (isolated from `Ms24AllgenusPadicHilbertSymbolAndTateDuality`
so both unmodified community files preserve their exact verified SHA-256 without helper
namespace collision). -/
noncomputable section
namespace AllGenusPrimeTwist.Community

open AllGenusPrimeTwist

/-- **Bridge 4d-i**: Odd-cardinality ultrametric cluster orthogonal splitting `V = V_H ⊕^⊥ V_F`
and inner/outer Schaefer projection directly from the harvested ultrametric theorem. -/
theorem ultrametric_odd_cluster_orthogonal_splitting
    (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (g : ℕ) (hg : 1 ≤ g)
    (e : Fin (2 * g + 1) → PadicInt p) (he : Function.Injective e)
    (H : Finset (Fin (2 * g + 1)))
    (hH3 : 3 ≤ H.card) (hHodd : Odd H.card) (hHlt : H.card < 2 * g + 1)
    (hcluster : ∀ a ∈ H, ∀ b ∈ H, ∀ c, c ∉ H → a ≠ b →
      PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)) :
    letI := Classical.propDecidable
    let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
      Finset.univ.sum (fun i => u i * v i)
    let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
        LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
    let VH : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ i, i ∉ H → u i = 0}
    let VF : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) {u | u ∈ V ∧ ∀ a ∈ H, ∀ b ∈ H, u a = u b}
    (∀ u ∈ VH, ∀ v ∈ VF, B u v = 0) ∧
    VH ⊓ VF = ⊥ ∧ VH ⊔ VF = V ∧
    Module.finrank (ZMod 2) VH = H.card - 1 ∧
    Module.finrank (ZMod 2) VF = 2 * g + 1 - H.card := by
  have h1 := (Conjectures.Erdos.Ms24AllgenusUltrametricOddClusterSplittingAndEndpoints
    p hp2 g hg e he).1 H hH3 hHodd hHlt hcluster
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩

/-- **Bridge 4d-ii**: In an odd-valuation even-cut ultrametric cluster tree over `PadicInt p`,
the nilpotent operator `N₀` restricts to a square-zero endomorphism of the Weil space `V`,
so `AllGenusPrimeTwist.Cluster.full_meet` directly proves trivial intersection (`u = 0 ∧ v = 0`,
full local rank `2g`) of the two twisted endpoints. -/
theorem ultrametric_odd_val_endpoints_full_meet
    (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (g : ℕ) (hg : 1 ≤ g)
    (e : Fin (2 * g + 1) → PadicInt p) (he : Function.Injective e)
    (hnorm : ∃ i j : Fin (2 * g + 1), i ≠ j ∧ PadicInt.valuation (e i - e j) = 0)
    (heven : ∀ C : Finset (Fin (2 * g + 1)),
      (2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
        ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
          PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)) →
      Even C.card) :
    letI := Classical.propDecidable
    let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
      Finset.univ.sum (fun i => u i * v i)
    let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
        LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
    let IsProperBall : Finset (Fin (2 * g + 1)) → Prop := fun C =>
      2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
      ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
        PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)
    let balls : Finset (Finset (Fin (2 * g + 1))) := Finset.univ.filter IsProperBall
    let depth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
      WithTop.untopD 0 (((Finset.product C C).filter (fun ab => ab.1 ≠ ab.2)).inf
        (fun ab => (PadicInt.valuation (e ab.1 - e ab.2) : WithTop ℕ)))
    let parentDepth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
      (Finset.product C (Finset.univ \ C)).sup (fun ac => PadicInt.valuation (e ac.1 - e ac.2))
    let edgeLen : Finset (Fin (2 * g + 1)) → ℕ := fun C => depth C - parentDepth C
    let bVec : Finset (Fin (2 * g + 1)) → (Fin (2 * g + 1) → ZMod 2) := fun C i =>
      if i ∈ C then 1 else 0
    let N₀ : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) := fun x =>
      balls.sum (fun C => ((edgeLen C : ZMod 2) * B (bVec C) x) • bVec C)
    ∃ Nlin : V →ₗ[ZMod 2] V,
      (∀ x : V, (Nlin x).1 = N₀ x.1) ∧
      (∀ x : V, Nlin (Nlin x) = 0) ∧
      ∀ (G : V →ₗ[ZMod 2] V) (u v : V),
        u = G v → u = G v + (v + Nlin v) → u = 0 ∧ v = 0 := by
  dsimp only
  have h5 := (Conjectures.Erdos.Ms24AllgenusUltrametricOddClusterSplittingAndEndpoints
    p hp2 g hg e he).2 hnorm (fun C hC => heven C (by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hC))
  obtain ⟨_, _, hN0sq, hN0V, _, _, _⟩ := h5
  let _ := Classical.propDecidable
  let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
    Finset.univ.sum (fun i => u i * v i)
  let V : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
    LinearMap.ker (Finset.univ.sum (fun i : Fin (2 * g + 1) =>
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (2 * g + 1) => ZMod 2) i))
  let IsProperBall : Finset (Fin (2 * g + 1)) → Prop := fun C =>
    2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
    ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
      PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)
  let balls : Finset (Finset (Fin (2 * g + 1))) := Finset.univ.filter IsProperBall
  let depth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
    WithTop.untopD 0 (((Finset.product C C).filter (fun ab => ab.1 ≠ ab.2)).inf
      (fun ab => (PadicInt.valuation (e ab.1 - e ab.2) : WithTop ℕ)))
  let parentDepth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
    (Finset.product C (Finset.univ \ C)).sup (fun ac => PadicInt.valuation (e ac.1 - e ac.2))
  let edgeLen : Finset (Fin (2 * g + 1)) → ℕ := fun C => depth C - parentDepth C
  let bVec : Finset (Fin (2 * g + 1)) → (Fin (2 * g + 1) → ZMod 2) := fun C i =>
    if i ∈ C then 1 else 0
  let N₀ : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) := fun x =>
    balls.sum (fun C => ((edgeLen C : ZMod 2) * B (bVec C) x) • bVec C)
  let Nlin : V →ₗ[ZMod 2] V :=
    { toFun := fun x => ⟨N₀ x.1, hN0V x.1 x.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        ext i
        simp only [Submodule.coe_add, Pi.add_apply, N₀, B, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun C _ => ?_)
        have hB : Finset.univ.sum (fun j => bVec C j * (x.1 j + y.1 j)) =
            Finset.univ.sum (fun j => bVec C j * x.1 j) +
            Finset.univ.sum (fun j => bVec C j * y.1 j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hB]; ring
      map_smul' := fun c x => by
        apply Subtype.ext
        ext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, N₀, B,
          Finset.sum_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun C _ => ?_)
        have hB : Finset.univ.sum (fun j => bVec C j * (c * x.1 j)) =
            c * Finset.univ.sum (fun j => bVec C j * x.1 j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hB]; ring }
  have hsq : ∀ x : V, Nlin (Nlin x) = 0 := fun x => Subtype.ext (hN0sq x.1)
  exact ⟨Nlin, fun _ => rfl, hsq, fun G u v h0 h1 => Cluster.full_meet Nlin G hsq u v h0 h1⟩

/-- **Bridge 4d-iii**: Even-valuation even-cut edge-coloring direct sum `U = U_I ⊕ U_J` and
Equation (1) for every `Padic p`-rational curve point `(x, y)` with `y ≠ 0`. -/
theorem ultrametric_even_val_equation_one
    (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (g : ℕ) (hg : 1 ≤ g)
    (e : Fin (2 * g + 1) → PadicInt p) (he : Function.Injective e)
    (hnorm : ∃ i j : Fin (2 * g + 1), i ≠ j ∧ PadicInt.valuation (e i - e j) = 0)
    (heven : ∀ C : Finset (Fin (2 * g + 1)),
      (2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
        ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
          PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)) →
      Even C.card)
    (D : Padic p) (hD0 : D ≠ 0) (hDeven : Even (Padic.valuation D)) :
    letI := Classical.propDecidable
    let uBit : Padic p → ZMod 2 := fun a =>
      if IsSquare (a * (p : Padic p) ^ (-Padic.valuation a)) then 0 else 1
    let vBit : Padic p → ZMod 2 := fun a => (Padic.valuation a : ZMod 2)
    let B : (Fin (2 * g + 1) → ZMod 2) → (Fin (2 * g + 1) → ZMod 2) → ZMod 2 := fun u v =>
      Finset.univ.sum (fun i => u i * v i)
    let IsProperBall : Finset (Fin (2 * g + 1)) → Prop := fun C =>
      2 ≤ C.card ∧ C.card < 2 * g + 1 ∧
      ∀ a ∈ C, ∀ b ∈ C, ∀ c, c ∉ C → a ≠ b →
        PadicInt.valuation (e a - e c) < PadicInt.valuation (e a - e b)
    let balls : Finset (Finset (Fin (2 * g + 1))) := Finset.univ.filter IsProperBall
    let depth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
      WithTop.untopD 0 (((Finset.product C C).filter (fun ab => ab.1 ≠ ab.2)).inf
        (fun ab => (PadicInt.valuation (e ab.1 - e ab.2) : WithTop ℕ)))
    let parentDepth : Finset (Fin (2 * g + 1)) → ℕ := fun C =>
      (Finset.product C (Finset.univ \ C)).sup (fun ac => PadicInt.valuation (e ac.1 - e ac.2))
    let edgeLen : Finset (Fin (2 * g + 1)) → ℕ := fun C => depth C - parentDepth C
    let bVec : Finset (Fin (2 * g + 1)) → (Fin (2 * g + 1) → ZMod 2) := fun C i =>
      if i ∈ C then 1 else 0
    let U : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) {u | ∃ C ∈ balls, u = bVec C}
    let colorAt : Finset (Fin (2 * g + 1)) → Fin (2 * g + 1) → ZMod 2 := fun C a =>
      uBit (D * (Finset.univ \ C).prod (fun c => (e a : Padic p) - (e c : Padic p)))
    let isColorOne : Finset (Fin (2 * g + 1)) → Prop := fun C => ∀ a ∈ C, colorAt C a = 1
    let Iz : Finset (Finset (Fin (2 * g + 1))) := balls.filter (fun C => ¬ isColorOne C)
    let Jz : Finset (Finset (Fin (2 * g + 1))) := balls.filter isColorOne
    let UI : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) {u | ∃ C ∈ Iz, u = bVec C}
    let UJ : Submodule (ZMod 2) (Fin (2 * g + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) {u | ∃ C ∈ Jz, u = bVec C}
    UI ⊓ UJ = ⊥ ∧ UI ⊔ UJ = U ∧
    ∀ x y : Padic p, y ≠ 0 →
      y ^ 2 = D * Finset.univ.prod (fun i => x - (e i : Padic p)) →
      let u : Fin (2 * g + 1) → ZMod 2 := fun i => uBit (D * (x - (e i : Padic p)))
      let v : Fin (2 * g + 1) → ZMod 2 := fun i => vBit (D * (x - (e i : Padic p)))
      (∀ C ∈ Iz, B (bVec C) u = 0) ∧
      v - Jz.sum (fun C => ((edgeLen C : ZMod 2) * B (bVec C) u) • bVec C) ∈ UI := by
  dsimp only
  have h5 := (Conjectures.Erdos.Ms24AllgenusUltrametricOddClusterSplittingAndEndpoints
    p hp2 g hg e he).2 hnorm (fun C hC => heven C (by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hC))
  have h6 := h5.2.2.2.2.2.2 D hD0 hDeven
  exact ⟨h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2⟩

end AllGenusPrimeTwist.Community
end
