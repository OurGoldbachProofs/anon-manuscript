import ZariskiCancellationCharZeroDimThree.ZczQExistence
import ZariskiCancellationCharZeroDimThree.ZczISpecialize
import ZariskiCancellationCharZeroDimThree.ZczHTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k : Type} [Field k]
variable {φ : A k →ₐ[k] Polynomial (A k)} {N e r s : ℕ} {a : A k}

variable [CharP k 2] [Infinite k]

theorem fixed_limit (hφ : IsExpMap φ) (hN : 0 < N) (hg : Good φ N e)
    (a : A k) (i : ℕ) :
    ∃ p : Polynomial (A k),
      (∀ u : kˣ, p.eval (sc u) = (curve φ N e u a).coeff i) ∧
      p.eval 0 = (Polynomial.C a).coeff i := by
  let : IsDomain (A k) := domain k
  unfold Good Danielewski.Extends at hg
  choose H hH using hg
  obtain ⟨f,hf,h0,hd⟩ := specialize_involution (curve φ N e)
    (fun u => scaled_involution hφ (dilation (u^N)) ((u:k)^e))
    (fun u => scaled_zero hφ _ _) H (fun u b => hH b u)
  have hy : f (y k) = Polynomial.C (y k) := by
    apply hd
    apply divides_poly
    intro j
    obtain ⟨q,hq,hq0⟩ := take_coeff (H (y k)) j
    rw [hf, ← hq0]
    apply front_y (a := (φ (y k)).coeff j) hN (e*j)
    intro u
    have he := curve_formula φ (track_y k N) e u j
    rw [pow_zero, one_mul] at he
    exact (hq u).trans ((congrArg (fun p : Polynomial (A k) => p.coeff j)
      (hH (y k) u)).trans he)
  have hc := y_fixed f h0 hy a
  obtain ⟨p,hp,hp0⟩ := take_coeff (H a) i
  refine ⟨p,fun u => (hp u).trans (congrArg (fun q : Polynomial (A k) => q.coeff i)
    (hH a u)), ?_⟩
  rw [hp0, ← hf, hc]

omit [CharP k 2] [Infinite k] in
theorem curve_succ (φ : A k →ₐ[k] Polynomial (A k)) (ha : Track N r s a)
    (e : ℕ) (u : kˣ) (i : ℕ) :
    (curve φ N (e+1) u a).coeff i = sc u ^ i * (curve φ N e u a).coeff i := by
  apply ((Danielewski.scalar_unit (A k) u).pow r).mul_right_inj.mp
  rw [curve_formula φ ha, mul_left_comm (sc u ^ r), curve_formula φ ha, add_mul, one_mul,
    ← add_assoc, add_comm (s+e*i), pow_add, mul_assoc]

end

end ZariskiCancellationCharZeroDimThree.Asanuma
