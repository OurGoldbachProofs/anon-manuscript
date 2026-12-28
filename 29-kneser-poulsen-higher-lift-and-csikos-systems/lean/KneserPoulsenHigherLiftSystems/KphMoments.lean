import KneserPoulsenHigherLiftSystems.KphClassical
import KneserPoulsenHigherLiftSystems.KphBridge
import KneserPoulsenHigherLiftSystems.KphDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Graded

abbrev SumSpace (d k : ℕ) := WithLp 2 (Space d × Space k)

def flat (d k : ℕ) : SumSpace d k ≃ₗᵢ[ℝ] Space (d+k) :=
  (stdOrthonormalBasis ℝ (SumSpace d k)).equiv (stdOrthonormalBasis ℝ (Space (d+k)))
    (finCongr (by
      rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space k)).toLinearEquiv.finrank_eq,
        Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]))

variable {d : ℕ} {ι : Type} [Fintype ι]

def pad (k : ℕ) (x : Space d) : Space (d+k) :=
  flat d k (WithLp.toLp 2 (x,0))

omit [Fintype ι] in
theorem pad_table (k : ℕ) (p : ι → Space d) : edm (pad k ∘ p) = edm p := by
  funext i j
  simp only [edm,Function.comp_apply,pad,← map_sub,LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_fst,WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,
    sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]

theorem pad_mass [Nonempty ι] (k : ℕ) (p : ι → Space d) (w : ι → ℝ)
    (meet : Bool) (s : ℝ) :
    baseMass meet (pad k ∘ p) (fun i => w i+s) 0 = liftedMass k meet p w s := by
  let g (z : Space d × Space k) := flat d k (WithLp.toLp 2 z)
  have hg : MeasureTheory.MeasurePreserving g MeasureTheory.volume MeasureTheory.volume :=
    (flat d k).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  let A := locus meet (pad k ∘ p) (fun i => w i+s) 0
  have hA : MeasurableSet A := (locus_compact _ _ _ _).measurableSet
  have eq : g ⁻¹' A = tube k meet p w s := by
    ext z
    simp only [Set.mem_preimage,A,locus,tube,g,Set.mem_ofPred_eq,Function.comp_apply,pad,
      ← map_sub,LinearIsometryEquiv.norm_map,WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_fst,
      WithLp.sub_snd,WithLp.toLp_fst,WithLp.toLp_snd,sub_zero,add_zero]
  change MeasureTheory.volume.real A = MeasureTheory.volume.real (tube k meet p w s)
  rw [← eq,MeasureTheory.measureReal_def,MeasureTheory.measureReal_def,
    hg.measure_preimage hA.nullMeasurableSet]

variable [NeZero d] {p q : ι → Space d}

/-- Exact all-shift gain in any dimension leaving two extra motion coordinates. -/
theorem lifted (k : ℕ) (o : ι) (hr : joint o p q ≤ d+k+2)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (w : ι → ℝ) (meet : Bool) (s : ℝ) :
    0 ≤ liftGain k meet p q w s := by
  let : Nonempty ι := ⟨o⟩
  let : NeZero (d+k) := ⟨by have := NeZero.ne d; omega⟩
  have hj : joint o (pad k ∘ p) (pad k ∘ q) ≤ d+k+2 := by
    rw [joint,pad_table,pad_table]
    exact hr
  have hp (i j) : dist ((pad k ∘ q) i) ((pad k ∘ q) j) ≤
      dist ((pad k ∘ p) i) ((pad k ∘ p) j) := by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simp only [dist_eq_norm]
    change edm (pad k ∘ q) i j ≤ edm (pad k ∘ p) i j
    rw [pad_table,pad_table]
    simp only [edm,← dist_eq_norm]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hc i j)
  have he := Soft.via_joint o hj hp (fun i => w i+s) meet
  rw [pad_mass,pad_mass] at he
  cases meet <;> simpa only [Soft.orient,liftGain,oriented,Bool.false_eq_true,↓reduceIte,
    neg_mul,one_mul,neg_le_neg_iff,sub_nonneg] using he

theorem all_families (k : ℕ) (o : ι) (hk : d ≤ k+2 ∨ Fintype.card ι ≤ d+k+3)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (w : ι → ℝ) (meet : Bool) (s : ℝ) :
    0 ≤ liftGain k meet p q w s := by
  apply lifted k o _ hc
  have h₁ := Soft.joint_span_bound_aux o p q
  have h₂ := joint_card_bound o p q
  unfold joint at *
  omega

theorem moments (m : ℕ) (o : ι) (hr : joint o p q ≤ d+2*(m+1)+2)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    {w : ι → ℝ} {b s : ℝ} (hw : ∀ i, w i+b ≤ 0) (hs : b < s) (meet : Bool) :
    0 ≤ oriented meet (moment m b (baseMass meet p w) s)
      (moment m b (baseMass meet q w) s) := by
  let : Nonempty ι := ⟨o⟩
  have hl := lifted _ o hr hc w meet s
  rw [liftGain,even_slice m hw hs,even_slice m hw hs] at hl
  have hp : 0 < Real.pi^(m+1) / (m.factorial:ℝ) := by positivity
  cases meet <;> simp only [oriented,Bool.false_eq_true,↓reduceIte,← mul_sub] at hl ⊢ <;>
    exact nonneg_of_mul_nonneg_right hl hp

end Graded

end KneserPoulsenHigherLiftSystems
