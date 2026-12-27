import TranscendentalK3AndEtaleBrauerObstructions.TkeCovariant
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceRamified

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic

/-- Homogeneous coordinates on the unramified double cover of the elliptic quotient. -/
def twist {K : Type*} [Field K] (d : K) : Prop :=
  ∃ x z y w, (x ≠ 0 ∨ z ≠ 0) ∧ d*y^2=x^2+z^2 ∧ d*w^2=x^2+2*z^2

theorem sign {d : ℤ} (h : twist (d:ℝ)) : 0 < d := by
  obtain ⟨x,z,y,w,n,e,_⟩ := h
  have hx : 0 < x^2+z^2 := by rcases n with h|h <;> positivity
  by_contra! g
  have hd : (d:ℝ) ≤ 0 := by exact_mod_cast g
  exact hx.not_ge (e ▸ mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg y))

variable {p : ℕ} [Fact p.Prime]

theorem exclude {d x z y w : ℤ_[p]} (hd : d.valuation = 1)
    (e : d*y^2 = x^2+z^2) (f : d*w^2 = x^2+2*z^2) :
    PadicInt.toZMod x = 0 ∧ PadicInt.toZMod z = 0 ∧
    PadicInt.toZMod y = 0 ∧ PadicInt.toZMod w = 0 := by
  have hd' : PadicInt.toZMod d = 0 := by
    by_contra a
    rw [Surface.val_unit a] at hd
    contradiction
  have b : PadicInt.toZMod z = 0 := by
    have a : z^2=d*(w^2-y^2) := by linear_combination e-f
    have k := congrArg PadicInt.toZMod a
    simpa [hd'] using k
  have a : PadicInt.toZMod x = 0 := by
    have k := congrArg PadicInt.toZMod e.symm
    simpa [hd',b] using k
  have u := pow_dvd_pow_of_dvd (Surface.div_red.mp a) 2
  have v := pow_dvd_pow_of_dvd (Surface.div_red.mp b) 2
  exact ⟨a,b,Surface.ramified_cancel hd (by rw [e]; exact dvd_add u v),
    Surface.ramified_cancel hd (by rw [f]; exact dvd_add u (dvd_mul_of_dvd_right v _))⟩

theorem obstruction {d : ℤ_[p]} (hd : d.valuation = 1) : ¬twist (d:ℚ_[p]) := by
  classical
  rintro ⟨x,z,y,w,n,e,f⟩
  let S : Finset ℚ_[p] := {x,z,y,w}
  obtain ⟨r,hr,mx⟩ := S.exists_max_image (fun a => ‖a‖) ⟨x,by simp [S]⟩
  have nr : r ≠ 0 := by
    intro t
    have g (a : ℚ_[p]) (ha : a ∈ S) : a = 0 := by
      simpa [t] using mx a ha
    exact n.elim (· (g x (by simp [S]))) (· (g z (by simp [S])))
  let U (a : ℚ_[p]) (ha : a ∈ S) : ℤ_[p] :=
    ⟨r⁻¹*a,by change ‖r⁻¹ * a‖ ≤ 1
              rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr nr),mul_one]
              exact mx _ ha⟩
  have h := exclude (x := U x (by simp [S])) (z := U z (by simp [S]))
    (y := U y (by simp [S])) (w := U w (by simp [S])) hd
  have a : d*(U y (by simp [S]))^2=(U x (by simp [S]))^2+(U z (by simp [S]))^2 := by
    apply PadicInt.ext
    push_cast
    unfold U
    dsimp
    linear_combination r⁻¹^2*e
  have b : d*(U w (by simp [S]))^2=(U x (by simp [S]))^2+2*(U z (by simp [S]))^2 := by
    apply PadicInt.ext
    push_cast
    rw [show ((2:ℤ_[p]):ℚ_[p]) = 2 by simpa using PadicInt.coe_natCast (p := p) 2]
    unfold U
    dsimp
    linear_combination r⁻¹^2*f
  obtain ⟨i,j,k,l⟩ := h a b
  have t (s : ℚ_[p]) (hs : s ∈ S) (e : s=r) : PadicInt.toZMod (U s hs) ≠ 0 := by
    intro g
    apply Ternary.mod_zero.mp g
    rw [PadicInt.isUnit_iff,← PadicInt.norm_coe]
    change ‖r⁻¹*s‖ = 1
    rw [e,inv_mul_cancel₀ nr,norm_one]
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with eq|eq|eq|eq
  · exact t x (by simp [S]) eq.symm i
  · exact t z (by simp [S]) eq.symm j
  · exact t y (by simp [S]) eq.symm k
  · exact t w (by simp [S]) eq.symm l

def everywhereTwist (d : ℤ) : Prop :=
  Squarefree d.natAbs ∧ twist (d:ℝ) ∧ ∀ p : ℕ, ∀ [Fact p.Prime], twist (d:ℚ_[p])

theorem unique {d : ℤ} (h : everywhereTwist d) : d = 1 := by
  have pos := sign h.2.1
  by_contra e
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (n := d.natAbs) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have m := (Surface.int_val (p := p) d).trans (Nat.factorization_eq_one_of_squarefree h.1 hp dvd)
  apply obstruction m
  rw [PadicInt.coe_intCast]
  exact h.2.2 p

end Bielliptic
end TranscendentalK3AndEtaleBrauerObstructions
