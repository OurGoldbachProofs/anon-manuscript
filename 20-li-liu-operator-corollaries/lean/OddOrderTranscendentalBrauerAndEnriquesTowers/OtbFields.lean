import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbResidueFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cycles
open Polynomial
theorem generate {F K : Type} [Field F] [Field K] [Algebra ℚ F] [Algebra F K]
    [Algebra ℚ K] [IsScalarTower ℚ F K] (u : F) (v : K)
    (h : Algebra.adjoin ℚ {u}=⊤) (g : Algebra.adjoin F {v}=⊤) :
    Algebra.adjoin ℚ {algebraMap F K u,v}=⊤ := by
  let S := Algebra.adjoin ℚ {algebraMap F K u,v}
  have a : algebraMap F K u ∈ S := Algebra.subset_adjoin (by simp)
  have b : v ∈ S := Algebra.subset_adjoin (by simp)
  have e (r : F) : algebraMap F K r ∈ S := by
    have i : r ∈ Algebra.adjoin ℚ {u} := by rw [h]; exact Algebra.mem_top
    induction i using Algebra.adjoin_induction with
    | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact a
    | algebraMap t => rw [← IsScalarTower.algebraMap_apply]; exact S.algebraMap_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
  apply top_unique
  intro x hx; clear hx
  have i : x ∈ Algebra.adjoin F {v} := by rw [g]; exact Algebra.mem_top
  induction i using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact b
  | algebraMap t => exact e t
  | add _ _ _ _ hx hy => exact S.add_mem hx hy
  | mul _ _ _ _ hx hy => exact S.mul_mem hx hy

theorem biquadratic (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ∃ (E : Residue) (r s : E.K), E.dim=4 ∧ r^2=p ∧ s^2= -(m:E.K) ∧
      Algebra.adjoin ℚ {r,s}=⊤ := by
  let f : ℚ[X] := X^2-C (p:ℚ)
  have i : Irreducible f := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b e
    have : Fact p.Prime := ⟨hp⟩
    have d := congrArg (padicValRat p) e
    rw [padicValRat.pow,padicValRat.self hp.one_lt] at d
    norm_num at d; omega
  let _ : Fact (Irreducible f) := ⟨i⟩
  let F := AdjoinRoot f
  let u : F := AdjoinRoot.root f
  let _ : Module.Finite ℚ F := (AdjoinRoot.powerBasis i.ne_zero).finite
  have hu : u^2=p := by
    have h : aeval u f = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simpa [f,sub_eq_zero] using h
  let g : F[X] := X^2-C (-(m:F))
  have j : Irreducible g := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b e
    let φ : F →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt p)
      (by simp [f,Real.sq_sqrt])
    have h := congrArg φ e
    rw [map_pow,map_neg,map_natCast] at h
    nlinarith [show 0 < (m:ℝ) by positivity]
  let _ : Fact (Irreducible g) := ⟨j⟩
  let K := AdjoinRoot g
  let v : K := AdjoinRoot.root g
  let _ : Module.Finite F K := (AdjoinRoot.powerBasis j.ne_zero).finite
  let _ : Module.Finite ℚ K := Module.Finite.trans F K
  have hv : v^2= -(m:K) := by
    have h : aeval v g = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simpa [g,add_eq_zero_iff_eq_neg] using h
  refine ⟨⟨K⟩,algebraMap F K u,v,?_,?_,hv,
    generate u v AdjoinRoot.adjoinRoot_eq_top AdjoinRoot.adjoinRoot_eq_top⟩
  · have a : Module.finrank ℚ F=2 := (AdjoinRoot.powerBasis i.ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim i.ne_zero).trans (natDegree_X_pow_sub_C _))
    have b : Module.finrank F K=2 := (AdjoinRoot.powerBasis j.ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim j.ne_zero).trans (natDegree_X_pow_sub_C _))
    change Module.finrank ℚ K=4
    rw [← Module.finrank_mul_finrank ℚ F K,a,b]
  · change (algebraMap F K u)^2=(p:K)
    rw [← map_pow,hu,map_natCast]

/-- A point over a finite extension, counted with its pushforward multiplicity. -/
abbrev Point (P : Residue → Prop) := {E : Residue // P E}
def size {P : Residue → Prop} (x : Point P) := x.val.dim
def Index (P : Residue → Prop) := index (@size P)

theorem minus (P : Residue → Prop) (a : ∃ E : Residue, E.dim=3 ∧ P E)
    (b : ∃ E : Residue, E.dim=4 ∧ P E) : Index P=1 := by
  obtain ⟨F,hF,f⟩ := a
  obtain ⟨G,hG,g⟩ := b
  apply (index_one_iff _).mpr
  refine ⟨Finsupp.single ⟨G,g⟩ 1 - Finsupp.single ⟨F,f⟩ 1,?_⟩
  rw [map_sub,degree_point,degree_point]
  change (G.dim:ℤ)-F.dim=1
  rw [hG,hF]
  norm_num
end Cycles
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
