import AlgebraicLifting.Intersection.FaceLeading

/-! # Homogeneous parts for a real weight threshold

The projection onto one weight is linear. It is multiplicative on
lowest parts whenever the thresholds are lower bounds on the supports.
The thresholds need not be attained by the polynomials.
-/

noncomputable section
namespace AlgebraicLifting.Intersection
open MvPolynomial MixedVolume Finset

variable {ι K : Type} [Fintype ι] [Field K]

def faceTerms (w : ι → ℤ) (t : ℝ) (p : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ e ∈ p.support.filter (fun e : ι →₀ ℕ => heightAt w (embed e) = t), monomial e (p.coeff e)

theorem coeff_faceTerms (w : ι → ℤ) (t : ℝ) (p : MvPolynomial ι K) (e : ι →₀ ℕ) :
    (faceTerms w t p).coeff e = if heightAt w (embed e) = t then p.coeff e else 0 := by
  classical
  rw [faceTerms,coeff_sum]
  by_cases he : e ∈ p.support
  · simp [coeff_monomial,he]
  simp [coeff_monomial,he,notMem_support_iff.mp he]

def facePart (w : ι → ℤ) (t : ℝ) : MvPolynomial ι K →ₗ[K] MvPolynomial ι K where
  toFun := faceTerms w t
  map_add' := by
    intro p q
    ext e
    simp only [coeff_faceTerms,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    split <;> simp
  map_smul' := by
    intro c p
    ext e
    simp only [RingHom.id_apply,coeff_faceTerms,coeff_smul]
    split <;> simp

theorem coeff_facePart (w : ι → ℤ) (t : ℝ) (p : MvPolynomial ι K) (e : ι →₀ ℕ) :
    (facePart w t p).coeff e = if heightAt w (embed e) = t then p.coeff e else 0 :=
  coeff_faceTerms w t p e

theorem facePart_atom (K : Type) [Field K] (w : ι → ℤ) (u : ι → ℕ) :
    facePart w (heightAt w (embed u)) (atom K u) = atom K u := by
  classical
  ext e
  rw [coeff_facePart,atom,Core.term,coeff_monomial]
  by_cases h : Finsupp.equivFunOnFinite.symm u = e
  · subst e
    simp [show ⇑(Finsupp.equivFunOnFinite.symm u) = u from
      Finsupp.equivFunOnFinite.apply_symm_apply u]
  simp [h]

theorem facePart_zero (w : ι → ℤ) (t : ℝ) (p : MvPolynomial ι K)
    (hp : ∀ e ∈ p.support, t < heightAt w (embed e)) : facePart w t p = 0 := by
  ext e
  rw [coeff_facePart,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  split
  · next he => exact notMem_support_iff.mp fun h => (hp e h).ne he.symm
  · rfl

theorem facePart_initial (w : ι → ℤ) (t : ℝ) (P : MixedVolume.Poly ι)
    (p : MvPolynomial ι K) (hp : p ∈ MixedVolume.slice K P.body)
    (hu : ∃ u : ι → ℕ, embed u ∈ P.body ∧ heightAt w (embed u) = t)
    (hle : ∀ x ∈ P.body, t ≤ heightAt w x) :
    facePart w t p = initialForm P w p := by
  classical
  obtain ⟨u,hu,he⟩ := hu
  ext e
  rw [coeff_facePart,coeff_initialForm]
  by_cases hm : e ∈ p.support
  · have hv := mem_slice.mp hp e hm
    have h : embed e ∈ lowerFace P w ↔ heightAt w (embed e) = t :=
      ⟨fun h => le_antisymm ((h.2 _ hu).trans_eq he) (hle _ hv),
       fun h => ⟨hv, fun x hx => h.trans_le (hle x hx)⟩⟩
    simp only [h]
  simp [notMem_support_iff.mp hm]


theorem facePart_mul (w : ι → ℤ) (t s : ℝ) (p q : MvPolynomial ι K)
    (hp : ∀ e ∈ p.support, t ≤ heightAt w (embed e))
    (hq : ∀ e ∈ q.support, s ≤ heightAt w (embed e)) :
    facePart w (t+s) (p*q) = facePart w t p * facePart w s q := by
  classical
  ext e
  rw [coeff_facePart,coeff_mul,coeff_mul]
  have h (a b : ι →₀ ℕ) (he : a+b = e) :
      heightAt w (embed e) = heightAt w (embed a) + heightAt w (embed b) := by
    rw [← he,Finsupp.coe_add,embed_add,(heightAt_linear w).map_add]
  by_cases he : heightAt w (embed e) = t+s
  · rw [ite_eq_left_iff.mpr (by intro hn; exact (hn he).elim)]
    refine sum_congr rfl ?_
    rintro ⟨a,b⟩ hab
    rw [coeff_facePart,coeff_facePart]
    by_cases ha : a ∈ p.support
    · by_cases hb : b ∈ q.support
      · have hsum := (h a b (mem_antidiagonal.mp hab)).symm.trans he
        have ha' : heightAt w (embed a) = t := by linarith only [hp a ha,hq b hb,hsum]
        have hb' : heightAt w (embed b) = s := by linarith only [hp a ha,hq b hb,hsum]
        simp [ha',hb']
      simp [notMem_support_iff.mp hb]
    simp [notMem_support_iff.mp ha]
  rw [ite_eq_right he]
  symm
  apply sum_eq_zero
  rintro ⟨a,b⟩ hab
  rw [coeff_facePart,coeff_facePart]
  split
  · next ha =>
    split
    · next hb =>
      exact (he ((h a b (mem_antidiagonal.mp hab)).trans (congrArg₂ (· + ·) ha hb))).elim
    · exact mul_zero _
  · exact zero_mul _

end AlgebraicLifting.Intersection
