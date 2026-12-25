import TensorRigidity.Stratum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Sharp
open Minor Separate Chart Finset Matrix
open scoped Classical

variable {K E ι τ : Type} [Field K] {s b d : ℕ}

theorem chart_full [Fintype K] [Fintype E] (y : ι → E → K)
    (hy : Function.Injective fun t => fun i => y i t)
    (Y : ι → Fin s → E → K) (u : Fin s) (hu : u.val = 0) (hc : ∀ i, Y i u = y i)
    (hY : ∀ i a, Y i a ∈ stage y)
    (B : Fin b → Matrix (Fin s) (Fin s) K)
    (hB : ∀ x, (∀ k, B k *ᵥ x = 0) → x = 0)
    (hp : MvPolynomial.X u ^ d ∈ Ideal.span (Set.range (quad ∘ B)))
    (hb : ∀ k i j, pair (algebraMap K (E → K)) (B k) (Y i) (Y j) ∈ stage y) :
    stage y ^ powerBound K s b = ⊤ := by
  apply stage_full y hy
  apply drop
  have e : (fun i => grid y Y hY i u) =
      (fun i => symbol y (tag y (y i) (coord_stage y i))) := by
    funext i
    exact congrArg (symbol y) (Subtype.ext (congrArg (fun v => Polynomial.C v * Polynomial.X) (hc i)))
  rw [← e]
  exact uniform_nil _ B u hB hp hu _ (fun k i j => quadratic_drop y Y hY _ i j (hb k i j))

variable [Fintype K] [Fintype ι] [Fintype τ] [Fintype E]

/-- Simultaneous left and right projections on a large subfamily with
full interpolation. The distinguished column already fixes the twist. -/
theorem extract (y : ι → E → K) (hy : Function.Injective fun t => fun i => y i t)
    (g : K ≃+* K) (hn : ∀ t, (fun i => g (y i t)) ≠ 0)
    (M : E → Matrix ι (ι × τ) K) (ha : ∀ i j, (fun t => M t i j) ∈ stage y)
    (u : Fin s) (hu : u.val = 0)
    (hs : ∀ t, (M t).rank = s) (hb : ∀ t, (flattenTwo (M t)).rank = b)
    (he : ∀ t, LinearMap.range (swapFirst (M t)).mulVecLin = LinearMap.range (M t).mulVecLin)
    (f : τ → MvPolynomial ι K) (hf : ∀ t, Form (M t) f (fun i => g (y i t)) d) :
    ∃ (S : Finset E) (P : Matrix (Fin s) ι K) (D : Matrix (ι × τ) (Fin s) K)
        (v : Fin s → K),
      Fintype.card E ≤ S.card * (cost (Fintype.card K) s b * Fintype.card K ^ (s*s)) ∧
      (stage (fun i (t : S) => y i t) ^ powerBound K s b = ⊤) ∧
      (∀ t ∈ S, P * (M t * D) = 1) ∧ (∀ t ∈ S, M t * D * P * M t = M t) ∧
      (∀ t ∈ S, (P.map g.symm.toRingHom) *ᵥ (fun i => y i t) = v) := by
  have hw (t : E) : (fun i => g (y i t)) ∈ LinearMap.range (M t).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact form_support _ _ _ _ (hf t)
  choose Y D Z B _ hcol hY hD hM hZ hB hk _ using fun t =>
    factor_tensor (M t) _ u (hs t) (hb t) (hw t) (hn t) (he t)
  obtain ⟨U,S,hS,hU⟩ := choose_right_projection D hD
  obtain ⟨V,T,hT,hV⟩ := choose_right_projection (fun e : S => Z e) (fun e => hZ e)
  let A := Fin b → Matrix (Fin s) (Fin s) K
  obtain ⟨B₀,R,hR,hr⟩ := choose_fiber (fun _ : T => AddMonoidHom.id A)
    (fun _ => Function.surjective_id) (fun t => B t.val.val)
  let r := fun t : R => t.val.val.val
  have inj : Function.Injective r :=
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))
  obtain ⟨P,Q,hQ,hP⟩ := choose_projection (fun t : R => Y (r t)) (fun t => hY _)
  let S₀ := Q.image r
  have keep (t : E) (ht : t ∈ S₀) : D t * U = 1 ∧ Z t * V = 1 ∧ B₀ = B t ∧ P * Y t = 1 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact ⟨hU _ a.val.val.property, hV _ a.val.property, hr _ a.property, hP _ ha⟩
  have fixB (t : S₀) : B₀ = B t.val := (keep _ t.property).2.2.1
  let x := fun i (t : S₀) => y i t.val
  let w := fun i t => g (x i t)
  let W := fun i a (t : S₀) => Y t.val i a
  have hi : Function.Injective fun t => fun i => w i t :=
    fun _ _ h => Subtype.ext (hy (funext fun i => g.injective (congrFun h i)))
  have hw' (i : ι) : W i u = w i := funext fun t => congrFun (hcol t.val) i
  have hm : ∀ i j, (fun t => M t.val i j) ∈ stage x :=
    fun i j => restrict_stage y Subtype.val _ (ha i j)
  have hW (i a) : W i a ∈ stage x := by
    have ee : W i a = fun t => (M t.val * U) i a := by
      funext t
      rw [hM, Matrix.mul_assoc, (keep _ t.property).1, Matrix.mul_one]
    rw [ee]
    exact comb_stage x _ hm U i a
  have hst : stage x = stage w := stage_eq x g (fun i => by change w i ∈ stage x; rw [← hw']; exact hW i u)
  have hpair (k i j) : pair (algebraMap K (↥S₀ → K)) (B₀ k) (W i) (W j) ∈ stage w := by
    rw [← hst]
    let L := fun t : S₀ => Matrix.of fun i v => M t.val i (j,v)
    have eq : pair (algebraMap K (↥S₀ → K)) (B₀ k) (W i) (W j) = fun t => (L t * V) i k := by
      funext t
      rw [fixB t, pair_entry (fun a => Y a.val) _ i j t]
      exact read_pair _ _ _ _ (hB t.val) _ ((keep _ t.property).2.1) i j k
    rw [eq]
    exact comb_stage x L (fun i v => hm i (j,v)) V i k

  let v := g.symm.toRingHom ∘ (1 : Matrix (Fin s) (Fin s) K).col u
  refine ⟨S₀, P, U, v, ?_, ?_, ?_, ?_, ?_⟩
  · have card : S₀.card = Q.card := card_image_of_injective Q inj
    rw [card]
    have hc : Fintype.card A = Fintype.card K ^ (s*s*b) := by
      unfold A
      rw [Fintype.card_fun, ← Fintype.card_congr Matrix.of, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, pow_mul, pow_mul]
    rw [hc, Fintype.card_coe] at hR
    rw [Fintype.card_coe, Fintype.card_fin] at hT
    rw [Fintype.card_fin] at hS
    rw [Fintype.card_coe, Fintype.card_fin] at hQ
    refine hS.trans ((Nat.mul_le_mul_right _ hT).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)).trans ?_))
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ))).trans ?_
    unfold cost
    exact le_of_eq (by ac_rfl)
  · change stage x ^ _ = ⊤
    rw [hst]
    cases isEmpty_or_nonempty S₀ with
    | inl h =>
      apply Submodule.eq_top_iff'.mpr
      intro v
      rw [Subsingleton.elim v 0]
      exact Submodule.zero_mem _
    | inr h =>
      obtain ⟨t⟩ := h
      apply chart_full (d := d) w hi W u hu hw' (fun i a => hst ▸ hW i a) B₀ _ _ hpair
      · rw [fixB t]
        exact hk _
      · rw [fixB t]
        exact core_power _ _ _ _ (hf t.val) _ u (hY _) (hcol _) _ _ (hB _)
  · intro t ht
    rw [hM, Matrix.mul_assoc (Y t), (keep t ht).1, Matrix.mul_one, (keep t ht).2.2.2]
  · intro t ht
    have eq : M t * U = Y t := by
      rw [hM, Matrix.mul_assoc, (keep t ht).1, Matrix.mul_one]
    rw [eq, hM t, Matrix.mul_assoc (Y t) P, ← Matrix.mul_assoc P,
      (keep t ht).2.2.2, Matrix.one_mul]
  · intro t ht
    have ey : (fun i => y i t) = g.symm.toRingHom ∘ (Y t).col u := by
      rw [hcol t]
      funext i
      exact (g.symm_apply_apply _).symm
    funext i
    rw [ey, ← g.symm.toRingHom.map_mulVec]
    have ec : P *ᵥ (Y t).col u = (P * Y t).col u := rfl
    rw [ec, (keep t ht).2.2.2]
    rfl

end TensorRigidity.Sharp
