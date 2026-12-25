import TwistCompatibility.Elliptic.Ports

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph

variable {K : Type} [Field K] {k n : ℕ}
  (P : Ports K n) (D : Data K k) (f : Fin k → K)

theorem output_linear {p q : Fin n → K} {v w : Fin k → V K}
    (a b : K) (hp : P.output D f p v) (hq : P.output D f q w) :
    P.output D f (a • p + b • q) (a • v + b • w) := by
  simp only [output, row_linear, hp.1, hq.1, hp.2, hq.2, map_add, map_smul, and_self]

theorem input_linear (p q : Fin n → K) (v w : Fin k → V K) (i : Fin k) (a b : K) :
    P.input D f (a • p + b • q) (a • v + b • w) i =
      a • P.input D f p v i + b • P.input D f q w i := by
  simp only [input, row_linear, map_add, map_smul, smul_add, smul_comm (D.e i) a,
    smul_comm (D.e i) b, smul_comm (f i) a, smul_comm (f i) b]
  abel

theorem site_linear {p q : Fin n → K} {v w : Fin k → V K} {i : Fin k} {t : K}
    (a b : K) (hp : P.site D f p v i t) (hq : P.site D f q w i t) :
    P.site D f (a • p + b • q) (a • v + b • w) i t := by
  unfold site at *
  rw [input_linear, map_add, map_smul, map_smul, hp, hq]
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul]

def contribution (p q : Fin n → K) (v w : Fin k → V K) (i : Fin k) :=
  pair (D.C i (v i)) (D.C i (P.input D f q w i)) +
  pair (D.C i (P.input D f p v i)) (D.C i (w i)) +
  D.e i * pair (D.C i (v i)) (D.C i (w i))

variable [CharP K 2]

theorem reciprocity (iso : P.Isotropic) {p q : Fin n → K} {v w : Fin k → V K}
    (hp : P.output D f p v) (hq : P.output D f q w) :
    ∑ i, P.contribution D f p q v w i = 0 := by
  have h := iso p q
  rw [← hp.1, ← hp.2, ← hq.1, ← hq.2, ← D.totalPair] at h
  rw [pair_row_left, pair_row_right, pair_row_left, pair_row_right] at h
  simp only [← Finset.sum_add_distrib, Data.contribution, D.symp] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  simp only [contribution, D.symp]
  simp only [input, pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [CharP K 2] in
theorem witness {z : Fin k → K} (hz : P.Good D f z) {i : Fin k} {t : K}
    (bad : ¬ P.Good D f (Function.update z i t)) :
    ∃ p v, P.output D f p v ∧ (∀ j, j ≠ i → P.site D f p v j (z j)) ∧
      P.site D f p v i t ∧ D.C i (v i) ≠ 0 := by
  unfold Good at bad
  push Not at bad
  obtain ⟨p,v,hp,he,hn⟩ := bad
  have ho : ∀ j, j ≠ i → P.site D f p v j (z j) := by
    intro j hj
    simpa [Function.update_of_ne hj] using he j
  have hi : P.site D f p v i t := by simpa using he i
  refine ⟨p,v,hp,ho,hi,?_⟩
  intro he'
  have eq : v = 0 ∧ p = 0 := hz p v hp fun j => by
    by_cases hji : j = i
    · subst j
      simpa [site, he'] using hi
    exact ho j hji
  exact hn eq.1 eq.2

theorem select (iso : P.Isotropic) {z : Fin k → K} (hz : P.Good D f z) (i : Fin k) :
    P.Good D f (Function.update z i 0) ∨ P.Good D f (Function.update z i 1) := by
  by_contra! h
  obtain ⟨p,v,hp,hv,hv0,av⟩ := P.witness D f hz h.1
  obtain ⟨q,w,hq,hw,hw1,bw⟩ := P.witness D f hz h.2
  have ht := P.reciprocity D f iso hp hq
  rw [Finset.sum_eq_single i] at ht
  · unfold contribution at ht
    unfold site at hv0 hw1
    rw [hv0, hw1, endpointPair] at ht
    obtain ⟨c,hc⟩ := rescale bw ht
    let u := (1 + z i) • v + (z i * c) • w
    have hu : D.C i (u i) = mix (z i) (D.C i (v i)) := by
      simp only [u, Pi.add_apply, Pi.smul_apply, map_add, map_smul, mul_smul, hc, mix]
    have hm : u = 0 := by
      refine (hz _ u (P.output_linear D f _ _ hp hq) ?_).1
      intro j
      by_cases hj : j = i
      · subst j
        unfold site
        rw [hu, input_linear, map_add, map_smul, map_smul, hv0, hw1, mul_smul,
          ← graphInterpolate, ← hc, Matrix.mulVec_smul]
      exact P.site_linear D f _ _ (hv j hj) (hw j hj)
    apply mix_ne_zero _ av
    rw [← hu, hm]
    simp
  · intro j _ hji
    unfold contribution
    rw [show D.C j _ = _ from hv j hji, show D.C j _ = _ from hw j hji]
    exact samePair _ _ _ _ _
  simp

theorem binary (iso : P.Isotropic) (h : P.Avoid D f) :
    ∃ b : Fin k → ZMod 2, P.Good D f (fun i => if b i = 0 then 0 else 1) := by
  have choose (S : Finset (Fin k)) :
      ∃ z : Fin k → K, P.Good D f z ∧ ∀ i ∈ S, z i = 0 ∨ z i = 1 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨z,hz⟩ := h
      exact ⟨z,hz,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨z,hz,hb⟩ := ih
      obtain ⟨t,ht,ht'⟩ : ∃ t : K, P.Good D f (Function.update z i t) ∧ (t = 0 ∨ t = 1) := by
        rcases P.select D f iso hz i with h0|h1
        · exact ⟨0,h0,Or.inl rfl⟩
        · exact ⟨1,h1,Or.inr rfl⟩
      refine ⟨_,ht,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with hj|hj
      · subst j; simpa using ht'
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hb j hj
  obtain ⟨z,hz,hb⟩ := choose Finset.univ
  classical
  let b := fun i => if z i = 0 then (0 : ZMod 2) else 1
  have he : (fun i => if b i = 0 then (0 : K) else 1) = z := by
    funext i
    rcases hb i (Finset.mem_univ _) with h0|h1
    · simp [b,h0]
    · simp [b,h1]
  exact ⟨b,he.symm ▸ hz⟩

end TwistCompatibility.Elliptic.Ports
