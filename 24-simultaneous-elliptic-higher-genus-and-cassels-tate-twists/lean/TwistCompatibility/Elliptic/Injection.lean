import TwistCompatibility.Elliptic.Counting

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {k n : ℕ}
    {P : Ports K n} {D : Data K k} {f : Fin k → K} {S : Finset (Fin k)}

theorem input_nonzero (h : Normal D) {z : Fin k → Kˣ}
    {p : Fin n → K} {v : Fin k → V K} {i : Fin k}
    (hv : P.site D f p v i (z i)) (hi : D.e i = 0) (hn : v i ≠ 0) :
    P.input D f p v i ≠ 0 := by
  intro hz
  apply hn
  apply (D.C i).injective
  rw [map_zero]
  apply graphDisjoint (s := D.s i) (e := D.e i) (z i).ne_zero
  unfold site at hv
  rw [← hv, hz, map_zero, hi, h.1]
  ext j
  fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit [CharP K 2] in
theorem no_empty (hr : P.Ready D f) {z : Fin k → K}
    {p : Fin n → K} {v : Fin k → V K} (ho : P.output D f p v)
    (hv : ∀ i, P.site D f p v i (z i)) (hn : ¬(v = 0 ∧ p = 0)) : v ≠ 0 := by
  rintro rfl
  apply hn
  refine ⟨rfl,?_⟩
  rcases hr.2 with h|⟨h,⟨i,hi⟩,_⟩
  · exact h.2.1 p (by simpa [row] using ho.1.symm) (by simpa [row] using ho.2.symm)
  have he := hv i
  simp only [site, input, h.2.2.2.1, LinearMap.zero_apply, row, Pi.zero_apply, smul_zero,
    Finset.sum_const_zero, add_zero, zero_add, map_zero, Matrix.mulVec_zero] at he
  exact h.2.2.2.2 (by rw [map_zero]; exact (smul_eq_zero.mp ((D.C i).map_eq_zero_iff.mp he)).resolve_left hi)

theorem activeRows (hr : P.Ready D f) (h : Normal D) {z : Fin k → Kˣ}
    {p : Fin n → K} {v : Fin k → V K} (hv : ∀ i, P.site D f p v i (z i))
    (hn : v ≠ 0) (hs : ∀ i, i ∈ S ↔ v i ≠ 0) :
    P.regular ∨ trunc S D.e ≠ 0 := by
  rcases hr.2 with a|⟨a,_,hu⟩
  · exact Or.inl a
  right
  intro hz
  have top (i : Fin k) (hi : v i ≠ 0) : D.e i = 0 := congrFun hz ⟨i,(hs i).mpr hi⟩
  apply hn
  funext i
  by_contra hi
  have he := top i hi
  apply input_nonzero h (hv i) he hi
  have zero : row (D.W i) v = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : v j = 0
    · rw [hj,smul_zero]
    rw [h.2 i j he (top j hj),zero_smul]
  simp [input,zero,he,hu i he]

omit [CharP K 2] in
theorem scaledSites {p : Fin n → K} {v : Fin k → V K} {z : Fin k → Kˣ}
    (hv : ∀ i, P.site D f p v i (z i)) (t : K) :
    ∀ i, P.site D f (t • p) (t • v) i (z i) := by
  intro i
  simpa using P.site_linear D f t 0 (hv i) (hv i)

theorem scaledLocus (h : Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1)
    {p : Fin n → K} {v : Fin k → V K} {z : Fin k → Kˣ} (ho : P.output D f p v)
    (hv : ∀ i, P.site D f p v i (z i)) (hs : ∀ i, i ∈ S ↔ v i ≠ 0)
    (c : Kˣ) : P.Locus D f S (c.val • p) (c.val • v) := by
  have ho' : P.output D f (c.val • p) (c.val • v) := by
    simpa using P.output_linear D f c.val 0 ho ho
  have hs' (i) : i ∈ S ↔ (c.val • v) i ≠ 0 := by simp [hs,c.ne_zero]
  refine ⟨fun i hi => not_ne_iff.mp (mt (hs' i).mpr hi),ho',?_⟩
  intro i hi
  have hc := scaledSites hv c.val i
  refine ⟨?_, fun hi' => input_nonzero h hc hi' ((hs' i).mp hi)⟩
  unfold site at hc
  rw [hc]
  exact graphQuadric _ _ _ _ (by rcases he i with e|e <;> simp [e])

variable [Fintype K]

/-- Record the outside parameters and the scaled boundary along with the scaled
support vector. The latter alone need not determine the vertical boundary. -/
theorem injection (h : Normal D) (he : ∀ i, D.e i = 0 ∨ D.e i = 1)
    (Z : Finset (Fin k → Kˣ)) (p : Z → Fin n → K) (v : Z → Fin k → V K)
    (hn : ∀ z, v z ≠ 0) (ho : ∀ z, P.output D f (p z) (v z))
    (hv : ∀ z : Z, ∀ i, P.site D f (p z) (v z) i (z.val i))
    (hs : ∀ z i, i ∈ S ↔ v z i ≠ 0) :
    Z.card * (Fintype.card K - 1) ≤
      Fintype.card K ^ (k-S.card) * Nat.card (P.solutions D f S) := by
  let enc : Z × Kˣ → (↥(Sᶜ) → K) × P.solutions D f S := fun x =>
    ⟨Data.outside S x.1, ⟨(x.2.val • p x.1,x.2.val • v x.1),
      scaledLocus h he (ho x.1) (hv x.1) (hs x.1) x.2⟩⟩
  have hinj : Function.Injective enc := by
    rintro ⟨z,c⟩ ⟨w,d⟩ eq
    have out : Data.outside S z.val = Data.outside S w.val := congrArg Prod.fst eq
    have ep : c.val • p z = d.val • p w := congrArg (fun t => t.2.val.1) eq
    have ev : c.val • v z = d.val • v w := congrArg (fun t => t.2.val.2) eq
    have ez : z = w := by
      apply Subtype.ext
      funext i
      apply Units.ext
      by_cases hi : i ∈ S
      · by_contra hne
        have h₀ := scaledSites (hv z) c.val i
        have h₁ := scaledSites (hv w) d.val i
        rw [← ep,← ev] at h₁
        have hx := graphDisjoint hne (h₀.symm.trans h₁)
        exact smul_ne_zero c.ne_zero ((hs z i).mp hi) ((D.C i).map_eq_zero_iff.mp hx)
      exact congrFun out ⟨i,Finset.mem_compl.mpr hi⟩
    subst w
    exact Prod.ext rfl (Units.ext (smul_left_injective K (hn z) ev))
  have t := Fintype.card_le_of_injective enc hinj
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_units,Fintype.card_fun,
    Finset.card_compl,Fintype.card_fin] using t

end TwistCompatibility.Elliptic.Ports
