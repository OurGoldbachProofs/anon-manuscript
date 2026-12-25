import TwistCompatibility.Elliptic.Endpoint

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open Module Matrix
variable {K F : Type} [Field K] [Field F] [Algebra F K] {k n : ℕ}
  (P : Ports F n) (D : Data F k) (f : Fin k → F)

def extendMap (K : Type) [Field K] [Algebra F K] (L : (Fin n → F) →ₗ[F] V F) :=
  ((LinearMap.toMatrix' L).map (algebraMap F K)).mulVecLin

def extend (K : Type) [Field K] [Algebra F K] : Ports K n where
  E := extendMap K P.E
  F := extendMap K P.F
  c := extendMap K P.c
  h := extendMap K P.h

theorem extend_base (L : (Fin n → F) →ₗ[F] V F) (x : Fin n → F) :
    extendMap K L (algebraMap F K ∘ x) = vecMap (algebraMap F K) (L x) := by
  conv_rhs => rw [← LinearMap.toMatrix'_mulVec L x]
  ext i
  simp [extendMap, vecMap, mulVec, dotProduct]

theorem project (L : (Fin n → F) →ₗ[F] V F) (x : Fin n → K) (u : Dual F K) :
    u ∘ extendMap K L x = L (u ∘ x) := by
  rw [← LinearMap.toMatrix'_mulVec L (u ∘ x)]
  ext i
  simp [extendMap, mulVec, dotProduct, ← Algebra.smul_def]

theorem inject_extend (hi : P.inject) : (P.extend K).inject := by
  intro x h₁ h₂
  ext i
  apply (forall_dual_apply_eq_zero_iff F (x i)).mp
  intro u
  have hx : u ∘ x = 0 := hi _ (by
    rw [← project]
    change u ∘ (P.extend K).E x = _
    rw [h₁]
    ext; simp) (by
    rw [← project]
    change u ∘ (P.extend K).F x = _
    rw [h₂]
    ext; simp)
  exact congrFun hx i

theorem extend_ne {L : (Fin n → F) →ₗ[F] V F} (h : L ≠ 0) : extendMap K L ≠ 0 := by
  intro he
  apply h
  apply LinearMap.ext
  intro x
  funext i
  apply (algebraMap F K).injective
  have e := extend_base (K := K) L x
  rw [he] at e
  simpa [vecMap] using (congrFun e i).symm

theorem isotropic_extend (h : P.Isotropic) : (P.extend K).Isotropic := by
  let Q := P.extend K
  let B (x y : Fin n → K) := pair (Q.E x) (Q.E y) + pair (Q.E x) (Q.h y) +
    pair (Q.h x) (Q.E y) + pair (Q.F x) (Q.c y) + pair (Q.c x) (Q.F y)
  let v (i : Fin n) := algebraMap F K ∘ (Pi.single i 1 : Fin n → F)
  have basis (x : Fin n → K) : x = ∑ i, x i • v i := by
    ext j
    simp [v, Finset.sum_apply, Pi.single_apply]
  have hv (i j) : B (v i) (v j) = 0 := by
    simp only [B, Q, extend, v, extend_base]
    simpa only [map_add, pair, map_mul, map_zero, vecMap] using
      congrArg (algebraMap F K) (h (Pi.single i 1) (Pi.single j 1))
  intro x y
  change B x y = 0
  rw [basis x, basis y]
  have hb : B (∑ i, x i • v i) (∑ j, y j • v j) =
      ∑ i, ∑ j, (x i * y j) * B (v i) (v j) := by
    simp only [B, map_sum, map_smul, pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hb, hv, mul_zero, Finset.sum_const_zero]

variable [CharP K 2]

theorem ready_extend (h : P.Ready D f) :
    (P.extend K).Ready (D.extend (algebraMap F K)) (algebraMap F K ∘ f) := by
  refine ⟨P.isotropic_extend h.1,?_⟩
  rcases h.2 with ⟨hn,hi,he,hf,hs⟩|⟨⟨hn,he,hf,hh,hc⟩,⟨⟨i,hi⟩,hu⟩⟩
  · left
    refine ⟨hn,P.inject_extend hi,extend_ne he,extend_ne hf,?_⟩
    have eq : (P.extend K).E + (P.extend K).F = extendMap K (P.E + P.F) := by
      apply LinearMap.ext
      intro x
      funext i
      simp [extend, extendMap, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
    rw [eq]
    exact extend_ne hs
  right
  have zero : extendMap K (0 : (Fin n → F) →ₗ[F] V F) = 0 := by
    ext; simp [extendMap]
  refine ⟨⟨hn,by simp only [extend,he,zero],by simp only [extend,hf,zero],
    by simp only [extend,hh,zero],?_⟩,⟨⟨i,?_⟩,?_⟩⟩
  · intro x y heq
    ext j
    apply sub_eq_zero.mp
    apply (forall_dual_apply_eq_zero_iff F (x j - y j)).mp
    intro u
    have e : u ∘ x = u ∘ y := hc (by rw [← project, ← project, show extendMap K P.c x =
      extendMap K P.c y from heq])
    rw [map_sub, sub_eq_zero]
    exact congrFun e j
  · simpa using hi
  · intro j hj
    change algebraMap F K (D.e j) = 0 at hj
    simp only [Function.comp_apply, hu j ((map_eq_zero_iff _ (algebraMap F K).injective).mp hj),
      map_zero]

theorem restrictGood {z : Fin k → F}
    (h : (P.extend K).Good (D.extend (algebraMap F K)) (algebraMap F K ∘ f)
      (algebraMap F K ∘ z)) : P.Good D f z := by
  intro p v hv hs
  let g := algebraMap F K
  let u := fun i => vecMap g (v i)
  have ho : (P.extend K).output (D.extend g) (g ∘ f) (g ∘ p) u := by
    simp only [output, extend, Data.extend, Function.comp_def, u, vecMap_row, hv.1, hv.2]
    exact ⟨(extend_base P.E p).symm,(extend_base P.F p).symm⟩
  have ht (i) : (P.extend K).site (D.extend g) (g ∘ f) (g ∘ p) u i (g (z i)) := by
    have e : (P.extend K).input (D.extend g) (g ∘ f) (g ∘ p) u i =
        vecMap g (P.input D f p v i) := by
      change row (fun j => g (D.W i j)) u + g (D.e i) • extendMap K P.h (algebraMap F K ∘ p)
        + g (f i) • extendMap K P.c (algebraMap F K ∘ p) = _
      rw [extend_base, extend_base]
      unfold u
      rw [vecMap_row]
      ext; simp [input,vecMap,g,Algebra.smul_def]
    unfold site
    rw [e]
    change extendEquiv g (D.C i) _ = (A (g _) (g _) (g _)).mulVec
      (extendEquiv g (D.C i) (vecMap g (v i)))
    rw [extend_apply, extend_apply, vecMap_graph]
    exact congrArg (vecMap g) (hs i)
  obtain ⟨a,b⟩ := h _ _ ho ht
  constructor
  · ext i j
    apply g.injective
    simpa [u,vecMap,g] using congrFun (congrFun a i) j
  · ext i
    apply g.injective
    simpa [g] using congrFun b i

end TwistCompatibility.Elliptic.Ports
