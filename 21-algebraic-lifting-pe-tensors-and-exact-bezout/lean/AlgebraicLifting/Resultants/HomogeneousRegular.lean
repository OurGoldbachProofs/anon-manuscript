import AlgebraicLifting.Resultants.Macaulay
import AlgebraicLifting.MixedVolume.LocalPoint

/-! Exactness at the middle term by localization at the vertex of the affine cone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial MixedVolume RingTheory.Sequence
open scoped Pointwise

variable {K : Type} [Field K] {d : Fin 3 → ℕ} {f : Fin 3 → Form K}

def projectiveZero (f : Fin 3 → Form K) : Prop :=
  ∃ x : Fin 3 → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0

theorem isolated_vertex [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hz : ¬ projectiveZero f) :
    IsIsolatedZero f 0 := by
  constructor
  · intro i
    rw [eval_zero, constantCoeff_eq]
    exact (hf i).coeff_eq_zero (by simpa using (hd i).ne)
  intro P hP hmem hle
  have hsub : Ideal.span (Set.range f) ≤ P :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hmem i)
  apply le_antisymm hle
  intro p hp
  have hrad : p ∈ (Ideal.span (Set.range f)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),mem_vanishingIdeal_iff,zeroLocus_span]
    intro x hx
    have hx0 : x = 0 := by
      by_contra hn
      apply hz
      exact ⟨x,hn,fun i => by rw [← aeval_eq_eval]; exact hx _ (Set.mem_range_self i)⟩
    rw [hx0,aeval_eq_eval]
    exact hp
  exact (Ideal.radical_mono hsub hrad : p ∈ P.radical) |> fun h => hP.radical ▸ h

abbrev vertexRing (K : Type) [Field K] := pointRing (0 : Fin 3 → K)
abbrev atVertex (K : Type) [Field K] := algebraMap (Form K) (vertexRing K)

theorem vertex_regular (hi : IsIsolatedZero f 0) :
    f 0 ≠ 0 ∧
    IsSMulRegular (vertexRing K ⧸ Ideal.map (atVertex K) (Ideal.span {f 0})) (atVertex K (f 1)) ∧
    IsSMulRegular (vertexRing K ⧸ Ideal.map (atVertex K) (Ideal.span {f 0, f 1}))
      (atVertex K (f 2)) := by
  let φ := atVertex K
  have hp : (Finset.univ : Finset (Fin 3)).toList.Perm [0,1,2] := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr
    intro a
    fin_cases a <;> simp
  have hr := (IsLocalRing.isRegular_of_perm hi.regular
    (hp.map (fun i => φ (f i)))).toIsWeaklyRegular
  change IsWeaklyRegular (vertexRing K) (([φ (f 0)] ++ [φ (f 1)]) ++ [φ (f 2)]) at hr
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
    isWeaklyRegular_singleton_iff, isWeaklyRegular_singleton_iff,
    Ideal.smul_eq_mul,Ideal.mul_top,Ideal.smul_eq_mul,Ideal.mul_top] at hr
  refine ⟨?_,?_,?_⟩
  · intro hz
    have h := hr.1.1
    rw [hz,map_zero] at h
    exact one_ne_zero (h (show (0 : vertexRing K) • (1 : vertexRing K) = 0 • (0 : vertexRing K) by
      simp))
  · rw [Ideal.map_span,Set.image_singleton]
    rw [Ideal.ofList_singleton] at hr
    exact hr.1.2
  · rw [Ideal.map_span,Set.image_insert_eq, Set.image_singleton, Ideal.span_insert]
    rw [← Ideal.ofList_singleton (atVertex K (f 1)),← Ideal.ofList_cons]
    exact hr.2

/-- Clear the denominator, retaining constant coefficient one. -/
theorem clear_at_vertex {I : Ideal (Form K)} {p q : Form K}
    (hr : IsSMulRegular (vertexRing K ⧸ I.map (atVertex K)) (atVertex K p))
    (hp : p*q ∈ I) :
    ∃ u : Form K, eval 0 u = 1 ∧ u*q ∈ I := by
  let J := I.map (atVertex K)
  have hmem : atVertex K q ∈ J := by
    apply (Submodule.Quotient.mk_eq_zero J).mp
    apply hr
    change atVertex K p • J.mkQ (atVertex K q) = atVertex K p • (0 : vertexRing K ⧸ J)
    rw [smul_zero, ← map_smul]
    apply (Submodule.Quotient.mk_eq_zero J).mpr
    rw [smul_eq_mul, ← map_mul]
    exact Ideal.mem_map_of_mem _ hp
  obtain ⟨m,hm,h⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (pointIdeal (0 : Fin 3 → K)).primeCompl (vertexRing K) I q).mp hmem
  have hn : eval 0 m ≠ 0 := hm
  refine ⟨C (eval 0 m)⁻¹ * m, by rw [map_mul,eval_C,inv_mul_cancel₀ hn], ?_⟩
  rw [mul_assoc]
  exact I.mul_mem_left _ h

theorem clip_unit {D a : ℕ} {p u : Form K} (hp : clip D a p = p)
    (hu : eval 0 u = 1) : clip D a (u*p) = p := by
  rw [mul_comm]
  by_cases h : a ≤ D
  · have hh : p.IsHomogeneous (D-a) := by
      rw [← hp, clip, ite_eq_left h]
      exact homogeneousComponent_isHomogeneous _ _
    rw [clip_mul hh, Nat.add_sub_of_le h,clip, ite_eq_left le_rfl,Nat.sub_self,
      homogeneousComponent_zero,← constantCoeff_eq,← eval_zero,hu,map_one,mul_one]
  · simp only [clip, h, ↓reduceIte] at hp ⊢
    exact hp

theorem koszul_solve {D : ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hi : IsIsolatedZero f 0) {x y z : Form K}
    (hy : clip D (d 1) y = y) (hz : clip D (d 2) z = z)
    (he : f 0 * x + (f 1 * y + f 2 * z) = 0) :
    ∃ a b c : Form K,
      clip D (d 0+d 1) a = a ∧ clip D (d 0+d 2) b = b ∧ clip D (d 1+d 2) c = c ∧
      x = -(f 1*a) + -(f 2*b) ∧ y = f 0*a + -(f 2*c) ∧ z = f 0*b + f 1*c := by
  obtain ⟨h₀,h₁,h₂⟩ := vertex_regular hi
  have hmem : f 2*z ∈ Ideal.span {f 0,f 1} := by
    apply Ideal.mem_span_pair.mpr
    exact ⟨-x,-y,by linear_combination -he⟩
  obtain ⟨u,hu,hm⟩ := clear_at_vertex h₂ hmem
  obtain ⟨b',c',he'⟩ := Ideal.mem_span_pair.mp hm
  let b := clip D (d 0+d 2) b'
  let c := clip D (d 1+d 2) c'
  have hez : z = f 0*b + f 1*c := by
    rw [← clip_unit hz hu,← he',clip_add,mul_comm b',mul_comm c',clip_mul (hf 0),
      clip_mul (hf 1),add_comm (d 2) (d 0),add_comm (d 2) (d 1)]
  rw [hez] at he
  have hmem' : f 1*(y+f 2*c) ∈ Ideal.span {f 0} := by
    apply Ideal.mem_span_singleton.mpr
    exact ⟨-x-f 2*b,by linear_combination he⟩
  obtain ⟨w,hw,hm'⟩ := clear_at_vertex h₁ hmem'
  obtain ⟨a',ha'⟩ := Ideal.mem_span_singleton.mp hm'
  let a := clip D (d 0+d 1) a'
  have hi' (n : ℕ) (p : Form K) : clip D n (clip D n p) = clip D n p := by
    rw [← expandLayer_clip D n p, clip_expandLayer]
  have hy' : clip D (d 1) (y+f 2*c) = y+f 2*c := by
    rw [clip_add,hy,clip_mul (hf 2), show clip D (d 1+d 2) c = c from hi' _ _]
  have hey : y = f 0*a + -(f 2*c) := by
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq,← clip_unit hy' hw,ha',clip_mul (hf 0),
      add_comm (d 1) (d 0)]
  refine ⟨a,b,c,hi' _ _,hi' _ _,hi' _ _,?_,hey,hez⟩
  apply mul_left_cancel₀ h₀
  rw [hey] at he
  linear_combination he

end AlgebraicLifting.Resultants
