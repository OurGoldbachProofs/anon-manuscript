import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbAvoid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Tower
open Polynomial Multi
variable {K : Type*} [Field K] [CharZero K]
def poly (t a : K) := a^3-(2*t+1)*a^2+t^2*a-1

theorem discriminant (a t : K) (f : poly t a=0)
    (h : 3*a^2-2*(2*t+1)*a+t^2=0) : aeval t disc=0 := by
  simp only [disc,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
  unfold poly at f
  linear_combination
    (2*t^3-6*t^2*a+33*t^2-24*t*a+24*t-6*a+31)*f +
    (-2*t^3*a+4*t^3+2*t^2*a^2-17*t^2*a+t^2+8*t*a^2-12*t*a+6*t+2*a^2-11*a+3)*h

theorem recover (a t : K) (f : poly t a=0) :
    (a*(t-a))^2=a^3+a ∧ a ≠ 0 := by
  unfold poly at f
  exact ⟨by linear_combination a*f,by intro v; simp [v] at f⟩

theorem unbranched (n : ℕ) : aeval (n:K) disc ≠ 0 := by
  intro h
  simp only [disc,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] at h
  have e : 4*(n:ℤ)^5+n^4+4*(n:ℤ)^3-30*(n:ℤ)^2-24*n-31=0 := by exact_mod_cast h
  have b := congrArg (Int.castRingHom (ZMod 3)) e
  exact (by decide +kernel : ∀ i : ZMod 3, 4*i^5+i^4+4*i^3-30*i^2-24*i-31 ≠ 0)
    n (by simpa using b)

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Family.Data ℓ) (L : List ℕ)
def image (x : Option K) : Prop :=
  x=some 1 ∨ ∃ a t : K, poly t a=0 ∧ (s x-Multi.t x)*t=(s x+Multi.t x)*shift D L

theorem rational {x : Option ℚ} (e : image D L x) : x=some 1 := by
  rcases e with e|⟨a,t,f,_⟩
  · exact e
  obtain ⟨h,n⟩ := recover a t f
  exact (n (Descent.affine _ _ h).1).elim

theorem criticalValue {x : Option K} {a t : K} (f : poly t a=0)
    (q : (s x-Multi.t x)*t=(s x+Multi.t x)*shift D L)
    (h : 3*a^2-2*(2*t+1)*a+t^2=0) : ∃ b : K, x=some b ∧ extra D L b := by
  have E := discriminant a t f h
  cases x with
  | none =>
    have v : t=shift D L := by simpa [s,Multi.t] using q
    exact (unbranched (K:=K) _ (v ▸ E)).elim
  | some b => exact ⟨b,rfl,t,E,q⟩

theorem commonThree : ∃ (E : Residue) (a : E.K),
    E.dim=3 ∧ poly 0 a=0 ∧ Algebra.adjoin ℚ {a}=⊤ := by
  let F : ℚ[X] := C 1*X^3+C (-1)*X^2+C 0*X+C (-1)
  have d : F.natDegree=3 := natDegree_cubic one_ne_zero
  have h : Irreducible F := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; decide)
    intro a e
    have v : poly 0 a=0 := by
      simp [F,IsRoot.def] at e
      unfold poly
      linear_combination e
    obtain ⟨r,n⟩ := recover _ _ v
    exact n (Descent.affine _ _ r).1
  obtain ⟨E,u,l,k,g⟩ := residue_root h
  refine ⟨E,u,l.trans d,?_,g⟩
  simp [F] at k
  unfold poly
  linear_combination k

theorem commonFour : ∃ E : Residue, E.dim=4 ∧ occurs (some (-1:E.K)) := by
  obtain ⟨E,a,b,h,e,n,q,_⟩ := Cycles.special 7 16 6 (by decide) (by decide) (by decide) (by decide)
  push_cast at q
  refine ⟨E,h,some (-6),⟨a,b,e,n,by linear_combination -q⟩,?_⟩
  norm_num [change]
end Tower
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
