import TwistCompatibility.Elliptic.Extension

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open Module Matrix
open scoped Classical

variable {K : Type} [Field K] {k n : ℕ}
  (P : Ports K n) (D : Data K k) (f : Fin k → K) (S : Finset (Fin k))

def Supported (v : Fin k → V K) := ∀ i, i ∉ S → v i = 0

def trunc (a : Fin k → K) : ↥S → K := fun i => a i

theorem restrict_row (g : Fin k → K) {v : Fin k → V K} (h : Supported S v) (a : Fin 2) :
    row g v a = trunc S g ⬝ᵥ (fun i => v i.val a) := by
  simp only [TwistCompatibility.Upstream.Graph.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change _ = ∑ i ∈ S.attach, g i * v i a
  rw [Finset.sum_attach S (fun i => g i * v i a)]
  exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [h i hi]; simp).symm

theorem zero_row {g : Fin k → K} {v : Fin k → V K} (h : Supported S v)
    (z : trunc S g = 0) : row g v = 0 := by
  ext a
  rw [restrict_row S _ h a,z,zero_dotProduct]
  rfl

structure Frame where
  o : ℕ
  R : Matrix (Fin o) ↥S K
  indep : LinearIndependent K R.row
  small : o ≤ 2
  U : Submodule K (Fin n → K)
  dim : finrank K U ≤ o
  target : (Fin n → K) → Fin o → V K
  covers : ∀ p v, Supported S v → P.output D f p v →
    p ∈ U ∧ ∀ a, R *ᵥ (fun i => v i.val a) = (fun j => target p j a)

variable {P D f S}

theorem dim_bound (h : P.Ready D f) : n ≤ 2 := by
  rcases h.2 with a|a
  · exact a.1.le
  · rw [a.1.1]; decide

theorem one_bound (h : P.Ready D f) {g : (Fin n → K) →ₗ[K] V K}
    (hg : P.regular → g ≠ 0) : finrank K (LinearMap.ker g) ≤ 1 := by
  rcases h.2 with a|a
  · have hm := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp (hg a))
    rw [finrank_pi, Fintype.card_fin] at hm
    exact Nat.le_of_lt_succ (hm.trans_eq a.1)
  have hm := (LinearMap.ker g).finrank_le
  rw [finrank_pi, Fintype.card_fin] at hm
  exact hm.trans_eq a.1.1

def singleFrame (a : Fin k → K) (W : (Fin n → K) →ₗ[K] V K)
    (ha : trunc S a ≠ 0) (U : Submodule K (Fin n → K)) (hu : finrank K U ≤ 1)
    (hh : ∀ p v, Supported S v → P.output D f p v → p ∈ U ∧ row a v = W p) :
    P.Frame D f S where
  o := 1
  R := Matrix.of fun _ => trunc S a
  indep := linearIndependent_unique_iff.mpr ha
  small := by decide
  U := U
  dim := hu
  target p _ := W p
  covers p v hs hv := by
    obtain ⟨h1,h2⟩ := hh p v hs hv
    refine ⟨h1,fun i => ?_⟩
    funext j
    exact (restrict_row S a hs i).symm.trans (congrFun h2 i)

theorem frames [CharP K 2] (h : P.Ready D f)
    (he : ∀ i, D.e i = 0 ∨ D.e i = 1) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (active : P.regular ∨ trunc S D.e ≠ 0) : Nonempty (P.Frame D f S) := by
  by_cases a : trunc S D.e = 0
  · by_cases b : trunc S f = 0
    · have inj := (active.resolve_right (not_not.mpr a)).2.1
      exact ⟨⟨0,0,linearIndependent_empty_type,by decide,⊥,by simp,0,by
        intro p v hs hv
        have hp := inj p (hv.1.symm.trans (zero_row S hs a)) (hv.2.symm.trans (zero_row S hs b))
        exact ⟨by simp [hp], fun _ => funext fun j => Fin.elim0 j⟩⟩⟩
    exact ⟨singleFrame f P.F b _ (one_bound (g := P.E) h fun r => r.2.2.1) fun _ _ hs hv =>
      ⟨hv.1.symm.trans (zero_row S hs a),hv.2⟩⟩
  by_cases b : trunc S f = 0
  · exact ⟨singleFrame D.e P.E a _ (one_bound (g := P.F) h fun r => r.2.2.2.1)
      fun _ _ hs hv => ⟨hv.2.symm.trans (zero_row S hs b),hv.1⟩⟩
  by_cases ab : trunc S D.e = trunc S f
  · refine ⟨singleFrame D.e P.E a _ (one_bound (g := P.E + P.F) h fun r => r.2.2.2.2) ?_⟩
    intro p v hs hv
    refine ⟨?_,hv.1⟩
    rw [LinearMap.mem_ker, LinearMap.add_apply, ← hv.1, ← hv.2]
    ext j
    rw [Pi.add_apply, restrict_row S _ hs j, restrict_row S _ hs j, ab, CharTwo.add_self_eq_zero]
    rfl
  let R : Matrix (Fin 2) ↥S K := Matrix.of ![trunc S D.e,trunc S f]
  have li : LinearIndependent K R.row := by
    refine linearIndependent_fin2.mpr ⟨b,?_⟩
    intro t ht
    change t • trunc S f = trunc S D.e at ht
    obtain ⟨i,hi⟩ : ∃ i : ↥S, f i.val ≠ 0 := by
      by_contra! hz
      exact b (funext hz)
    have e := congrFun ht i
    change t * f i.val = D.e i.val at e
    rw [(hf i).resolve_left hi,mul_one] at e
    rcases he i with l|l
    · rw [e,l,zero_smul] at ht
      exact a ht.symm
    rw [e,l,one_smul] at ht
    exact ab ht.symm
  refine ⟨⟨2,R,li,le_rfl,⊤,by simpa using dim_bound h,fun p => ![P.E p,P.F p],?_⟩⟩
  intro p v hs hv
  refine ⟨Submodule.mem_top,fun i => ?_⟩
  funext j
  fin_cases j
  · exact (restrict_row S D.e hs i).symm.trans (congrFun hv.1 i)
  exact (restrict_row S f hs i).symm.trans (congrFun hv.2 i)

end TwistCompatibility.Elliptic.Ports
