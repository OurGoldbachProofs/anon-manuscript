import AlgebraicLifting.OddTensor.SylowCancellation
import AlgebraicLifting.OddTensor.Bridge

/-!
An exceptional two-color orbit gives a homogeneous linear tensor pencil.
Letters `u` and `v` index the independent rows, while the row at `z` is their
sum. All other letters support ordinary diagonal terms.
-/
noncomputable section
namespace AlgebraicLifting.OddTensor

open MvPolynomial Finset
open scoped Classical
variable {d p : ℕ} {A K : Type} [Field K] {G : Subgroup (Equiv.Perm (Fin (d+1)))}

/-- A tensor product of vectors supported on the pairs of letters
`{z, u}` and `{z, v}`, with the choice at each position given by the color. -/
def colorTerm (u v z : A) (b : Fin (d+1) → Bool) (a : Fin (d+1) → A)
    (P : MvPolynomial A K) :=
  if ∀ j, a j = z ∨ a j = (if b j then u else v) then P else 0

theorem colorTerm_linear (u v z : A) (b : Fin (d+1) → Bool) (a : Fin (d+1) → A)
    {P : MvPolynomial A K} (h : P.IsHomogeneous 1) :
    (colorTerm u v z b a P).IsHomogeneous 1 := by
  unfold colorTerm
  split
  · exact h
  · exact isHomogeneous_zero A K _

theorem colorTerm_comp (u v z : A) (b : Fin (d+1) → Bool) (a : Fin (d+1) → A)
    (P : MvPolynomial A K) (g : Equiv.Perm (Fin (d+1))) :
    colorTerm u v z (b ∘ g) (a ∘ g) P = colorTerm u v z b a P := by
  unfold colorTerm
  simp only [Function.comp_apply, ← g.surjective.forall (p := fun j => a j = z ∨ a j = (if b j then u else v))]

theorem colorTerm_mixed {u v z : A} (huv : u ≠ v) (b : Fin (d+1) → Bool)
    (hb : ¬ Pure b) (i : A) (hi : i ≠ z) (P : MvPolynomial A K) :
    colorTerm u v z b (fun _ => i) P = 0 := by
  unfold colorTerm
  apply ite_eq_right
  intro h
  apply hb
  refine ⟨b 0, funext fun j => ?_⟩
  have e := ((h j).resolve_left hi).symm.trans ((h 0).resolve_left hi)
  cases hj : b j <;> cases hz : b 0 <;> simp_all

theorem colorTerm_row {u v z : A} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (b : Fin (d+1) → Bool) (a : Fin d → A) (P : MvPolynomial A K) :
    colorTerm u v z b (Fin.cons z a) P =
      colorTerm u v z b (Fin.cons u a) P + colorTerm u v z b (Fin.cons v a) P := by
  cases h : b 0 <;>
    simp [colorTerm, Fin.forall_fin_succ, h, huv, huv.symm, huz, hvz]

theorem colorTerm_zero {u v z i : A} (hu : i ≠ u) (hv : i ≠ v) (hz : i ≠ z)
    (b : Fin (d+1) → Bool) (a : Fin d → A) (P : MvPolynomial A K) :
    colorTerm u v z b (Fin.cons i a) P = 0 := by
  cases h : b 0 <;> simp [colorTerm, Fin.forall_fin_succ, h, hu, hv, hz]

def remainderTerm (u v z : A) (a : Fin (d+1) → A) : MvPolynomial A K :=
  if Pure a ∧ a 0 ≠ u ∧ a 0 ≠ v ∧ a 0 ≠ z then X (a 0) else 0

theorem remainderTerm_comp (u v z : A) (a : Fin (d+1) → A)
    (g : G) : remainderTerm u v z (a ∘ g.val) = (remainderTerm u v z a : MvPolynomial A K) := by
  by_cases ha : Pure a
  · obtain ⟨i, rfl⟩ := ha
    rfl
  have hn : ¬ Pure (a ∘ g.val) :=
    fun h => ha (pure_of_mem_wordOrbit (mem_wordOrbit.mpr ⟨g, rfl⟩) h)
  simp [remainderTerm, ha, hn]

def orbitCorrection (G : Subgroup (Equiv.Perm (Fin (d+1)))) (u v z : A)
    (b : Fin (d+1) → Bool) : MvPolynomial A K :=
  C ((wordOrbit G b).ncard : K)⁻¹ * (X z - X u - X v)

/-- Outside the three distinguished letters the original diagonal is retained. -/
def orbitPencil (G : Subgroup (Equiv.Perm (Fin (d+1)))) (u v z : A)
    (b : Fin (d+1) → Bool) (a : Fin (d+1) → A) : MvPolynomial A K :=
  colorTerm u v z (fun _ => true) a (X u) + colorTerm u v z (fun _ => false) a (X v) +
    (∑ k ∈ (wordOrbit G b).toFinset, colorTerm u v z k a (orbitCorrection G u v z b)) +
    remainderTerm u v z a

theorem orbitPencil_linear (u v z : A) (b : Fin (d+1) → Bool) (a : Fin (d+1) → A) :
    (orbitPencil G u v z b a : MvPolynomial A K).IsHomogeneous 1 := by
  unfold orbitPencil
  refine .add (.add (.add (colorTerm_linear _ _ _ _ _ (isHomogeneous_X K _))
    (colorTerm_linear _ _ _ _ _ (isHomogeneous_X K _))) (.sum _ _ _ ?_)) ?_
  · intro k _
    apply colorTerm_linear
    exact (((isHomogeneous_X K z).sub (isHomogeneous_X K u)).sub (isHomogeneous_X K v)).C_mul _
  · unfold remainderTerm
    split
    · exact isHomogeneous_X K _
    · exact isHomogeneous_zero A K _

theorem orbitPencil_invariant (u v z : A) (b : Fin (d+1) → Bool) :
    PositionInvariant G (orbitPencil G u v z b : _ → MvPolynomial A K) := by
  intro a g
  have h (i : Bool) (P : MvPolynomial A K) :
      colorTerm u v z (fun _ => i) (a ∘ g.val) P = colorTerm u v z (fun _ => i) a P :=
    colorTerm_comp u v z (fun _ => i) a P g.val
  simp only [orbitPencil, h, remainderTerm_comp, add_left_inj, add_right_inj]
  symm
  apply sum_bij' (fun k _ => k ∘ g.val) (fun k _ => k ∘ g.val.symm)
  · intro k hk
    simpa only [Set.mem_toFinset, comp_mem_wordOrbit_iff] using hk
  · intro k hk
    change k ∘ (g⁻¹ : G).val ∈ _
    simpa only [Set.mem_toFinset, comp_mem_wordOrbit_iff] using hk
  · intro k _
    ext j
    simp
  · intro k _
    ext j
    simp
  · exact fun k _ => (colorTerm_comp _ _ _ k _ _ _).symm

theorem orbitPencil_diagonal [CharP K p] {u v z : A} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    {b : Fin (d+1) → Bool} (hb : ¬ Pure b) (hbad : ¬p ∣ (wordOrbit G b).ncard) (i : A) :
    orbitPencil G u v z b (fun _ => i) = (X i : MvPolynomial A K) := by
  unfold orbitPencil
  by_cases hi : i = z
  · subst i
    have hn : ((wordOrbit G b).ncard : K) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff K p _).mp hbad
    simp only [colorTerm, true_or, implies_true, ↓reduceIte, sum_const, nsmul_eq_mul,
      orbitCorrection, ← Set.ncard_eq_toFinset_card', ← mul_assoc, ← map_natCast C, ← map_mul,
      mul_inv_cancel₀ hn, map_one, one_mul]
    simp [remainderTerm]
  have hz : ∀ k ∈ (wordOrbit G b).toFinset, ¬ Pure k :=
    fun _ hk h => hb (pure_of_mem_wordOrbit (Set.mem_toFinset.mp hk) h)
  rw [sum_eq_zero (fun k hk => colorTerm_mixed huv k (hz k hk) i hi _)]
  have hp : Pure (fun _ : Fin (d+1) => i) := ⟨i, rfl⟩
  by_cases hu : i = u
  · subst i
    simp [colorTerm, remainderTerm, huv, huz]
  by_cases hv : i = v
  · subst i
    simp [colorTerm, remainderTerm, hu, hvz]
  simp [colorTerm, remainderTerm, hi, hu, hv, hp]


theorem orbitPencil_row {u v z : A} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (b : Fin (d+1) → Bool) (a : Fin d → A) :
    (orbitPencil G u v z b (Fin.cons z a) : MvPolynomial A K) =
      orbitPencil G u v z b (Fin.cons u a) + orbitPencil G u v z b (Fin.cons v a) := by
  simp only [orbitPencil, colorTerm_row huv huz hvz, sum_add_distrib]
  simp [remainderTerm]
  abel

theorem orbitPencil_off {u v z i : A} (hu : i ≠ u) (hv : i ≠ v) (hz : i ≠ z)
    (b : Fin (d+1) → Bool) (a : Fin d → A) :
    (orbitPencil G u v z b (Fin.cons i a) : MvPolynomial A K) =
      if Pure (Fin.cons i a) then X i else 0 := by
  simp [orbitPencil, colorTerm_zero hu hv hz, remainderTerm, hu, hv, hz]

variable {E : Type} [Field E] [Algebra K E] [Fintype A]

/-- The whole coordinate subspace on `insert z s` lies in the rank-`≤ s.card` locus. -/
theorem orbitPencil_rank {u v z : A} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (b : Fin (d+1) → Bool) (s : Finset A) (hu : u ∈ s) (hv : v ∈ s)
    (t : A → E) (ht : ∀ i, i ∉ s → i ≠ z → t i = 0) :
    (flat (aeval t ∘ (orbitPencil G u v z b : _ → MvPolynomial A K))).rank ≤ s.card := by
  let M := flat (aeval t ∘ (orbitPencil G u v z b : _ → MvPolynomial A K))
  let V := Submodule.span E (↑(s.image M.row) : Set ((Fin d → A) → E))
  have mem (i : A) (hi : i ∈ s) : M.row i ∈ V :=
    Submodule.subset_span (show M.row i ∈ s.image M.row from mem_image_of_mem _ hi)
  have le : Submodule.span E (Set.range M.row) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact mem i hi
    by_cases hz : i = z
    · subst i
      have he : M.row z = M.row u + M.row v := by
        funext a
        simp only [M, Matrix.row_apply, flat, Matrix.of_apply, Function.comp_apply, Pi.add_apply,
          orbitPencil_row huv huz hvz, map_add]
      rw [he]
      exact V.add_mem (mem _ hu) (mem _ hv)
    have he : M.row i = 0 := by
      funext a
      have hiu : i ≠ u := fun h => hi (h.symm ▸ hu)
      have hiv : i ≠ v := fun h => hi (h.symm ▸ hv)
      simp only [M, Matrix.row_apply, flat, Matrix.of_apply, Function.comp_apply, Pi.zero_apply,
        orbitPencil_off hiu hiv hz]
      split <;> simp [ht i hi hz]
    rw [he]
    exact V.zero_mem
  change M.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono le).trans ((finrank_span_finset_le_card _).trans card_image_le)

end AlgebraicLifting.OddTensor
