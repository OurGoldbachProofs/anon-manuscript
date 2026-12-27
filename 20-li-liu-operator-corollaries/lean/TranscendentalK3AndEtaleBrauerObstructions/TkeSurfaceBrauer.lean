import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionAtlas
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceWindow
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceNorm
import TranscendentalK3AndEtaleBrauerObstructions.TkeQuaternionNorm
import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


variable {L : List ℕ} {p : ℕ} [Fact p.Prime] {u v x y z t : ℚ_[p]}

theorem square_away (f : Factors L) (nd : L.Nodup) (s : IsSquare (L.prod:ℚ_[p])) :
    p ∉ L := by
  rintro hp
  obtain ⟨r,hr⟩ := s
  have pr := (f p hp).1
  have h := congrArg Padic.valuation hr
  rw [Padic.valuation_natCast,← Nat.factorization_def _ pr,
    Nat.factorization_eq_one_of_squarefree (f.squarefree nd) pr (List.dvd_prod hp),
    ← sq,Padic.valuation_pow] at h
  norm_num at h
  omega

theorem chart_split (f : Factors L) (nd : L.Nodup) (h : On (L.prod:ℚ_[p]) u v x y z)
    (nz : Nonzero u v x y z) (ct : Chart u v t) :
    Nonempty (QAlg (L.prod:ℚ_[p]) t ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) ↔ p ∉ L := by
  rw [split_iff_norm (Nat.cast_ne_zero.mpr f.nonzero) ct.unit.ne_zero]
  obtain ⟨c,A,B,D,E,G,nc,ea,eb,_,_,_,eq,prim⟩ := projective h nz
  obtain ⟨n,d,hn,hd,_,dn,et⟩ := ct
  have l : ∃ a : ℤ_[p], (a = A ∨ a = B) ∧ ↑a = c*d := by
    rcases hd with rfl|rfl
    · exact ⟨_,.inl rfl,ea⟩
    · exact ⟨_,.inr rfl,eb⟩
  have r : ∃ b : ℤ_[p], (b = A+B ∨ b = A+2*B) ∧ ↑b = c*n := by
    rcases hn with rfl|rfl
    · exact ⟨_,.inl rfl,by rw [PadicInt.coe_add,ea,eb,mul_add]⟩
    · refine ⟨_,.inr rfl,?_⟩
      rw [PadicInt.coe_add,PadicInt.coe_mul,ea,eb,
        show ((2:ℤ_[p]):ℚ_[p]) = 2 by simpa using PadicInt.coe_natCast (p := p) 2]
      ring
  obtain ⟨a,ha,ac⟩ := l
  obtain ⟨b,hb,bc⟩ := r
  have na := PadicInt.coe_ne_zero.mp (ac.trans_ne (mul_ne_zero nc dn.ne_zero))
  have g := chart_norm_iff f nd eq prim ha hb na
  rw [ac,bc,← et,mul_div_mul_left _ _ nc,mul_div_cancel_right₀ _ dn.ne_zero] at g
  simpa only [NormValue,eq_comm] using g

/-- Actual matrix-algebra test for every local point in every unit chart. -/
theorem atlas_split_iff (f : Factors L) (nd : L.Nodup) (h : On (L.prod:ℚ_[p]) u v x y z)
    (nz : Nonzero u v x y z) (ct : Atlas (L.prod:ℚ_[p]) u v x y z t) :
    Nonempty (QAlg (L.prod:ℚ_[p]) t ≃ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) ↔ p ∉ L := by
  by_cases hs : IsSquare (L.prod:ℚ_[p])
  · exact iff_of_true (atlas_split (Nat.cast_ne_zero.mpr f.nonzero) hs ct) (square_away f nd hs)
  obtain ⟨w,hw⟩ := has_chart hs h nz
  obtain ⟨e⟩ := atlas_chart_equiv h ct hw
  rw [← chart_split f nd h nz hw]
  exact ⟨fun ⟨g⟩ => ⟨e.symm.trans g⟩,fun ⟨g⟩ => ⟨e.trans g⟩⟩

/-- Invariant of a quaternion algebra, lifted to zero or one half. -/
noncomputable def invariant {F : Type*} [Field F] (m b : F) : ℚ := by
  classical
  exact if Nonempty (QAlg m b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) then 0 else 1/2

def Realizes {F : Type*} [Field F] (m : F) (a : ℚ) : Prop :=
  ∃ u v x y z t, On m u v x y z ∧ Nonzero u v x y z ∧ Atlas m u v x y z t ∧
    invariant m t = a

theorem at_infinity (f : Factors L) (a : ℚ) : Realizes (L.prod:ℝ) a ↔ a = 0 := by
  have m : (L.prod:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr f.nonzero
  have sq : IsSquare (L.prod:ℝ) := ⟨Real.sqrt L.prod,by rw [← sq,Real.sq_sqrt (by positivity)]⟩
  have inv {u v x y z t : ℝ} (e : Atlas (L.prod:ℝ) u v x y z t) :
      invariant (L.prod:ℝ) t = 0 := by
    unfold invariant
    exact ite_eq_left (atlas_split m sq e)
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,e,rfl⟩
    exact inv e
  · rintro rfl
    obtain ⟨u,v,x,y,z,h,nz⟩ := real_place L.prod
    obtain ⟨t,e⟩ := atlas_exists (RingHom.id ℝ) (fun _ => isUnit_iff_ne_zero.symm)
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr m) h nz
    exact ⟨u,v,x,y,z,t,h,nz,e,inv e⟩

theorem at_finite (f : Factors L) (nd : L.Nodup) (a : ℚ) :
    Realizes (L.prod:ℚ_[p]) a ↔ a = if p ∈ L then 1/2 else 0 := by
  have inv {u v x y z t : ℚ_[p]} (h : On (L.prod:ℚ_[p]) u v x y z)
      (nz : Nonzero u v x y z) (e : Atlas (L.prod:ℚ_[p]) u v x y z t) :
      invariant (L.prod:ℚ_[p]) t = if p ∈ L then 1/2 else 0 := by
    unfold invariant
    by_cases g : p ∈ L <;> simp [atlas_split_iff f nd h nz e,g]
  constructor
  · rintro ⟨_,_,_,_,_,_,h,nz,e,rfl⟩
    exact inv h nz e
  · rintro rfl
    obtain ⟨u,v,x,y,z,h,nz⟩ := padic_place f p
    obtain ⟨t,e⟩ := atlas_exists (RingHom.id ℚ_[p]) (fun _ => isUnit_iff_ne_zero.symm)
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr f.nonzero)) h nz
    exact ⟨u,v,x,y,z,t,h,nz,e,inv h nz e⟩

def AdelicInvariants (M : ℕ) (a : ℕ → ℚ) : Prop :=
  Realizes (M:ℝ) (a 0) ∧ ∀ p : ℕ, ∀ [Fact p.Prime], Realizes (M:ℚ_[p]) (a p)

theorem values (f : Factors L) (nd : L.Nodup) :
    AdelicInvariants L.prod (fun p => if p ∈ L then 1/2 else 0) := by
  refine ⟨(at_infinity f _).mpr (ite_eq_right (fun t => (f 0 t).1.ne_zero rfl)),?_⟩
  intro p hp
  exact (at_finite f nd _).mpr rfl

theorem brauer_manin (f : Factors L) (nd : L.Nodup) (od : Odd L.length) :
    (∃ a, AdelicInvariants L.prod a) ∧ ¬ ∃ a, AdelicInvariants L.prod a ∧
      ((∑ p ∈ L.toFinset, a p : ℚ) : AddCircle (1:ℚ)) = 0 := by
  refine ⟨⟨_,values f nd⟩,?_⟩
  rintro ⟨a,ha,h⟩
  apply (odd_family f nd od).2.2
  refine ⟨_,adelic f nd,?_⟩
  have e : (∑ p ∈ L.toFinset, liftInv (if p ∈ L then -1 else 1)) = ∑ p ∈ L.toFinset, a p := by
    apply Finset.sum_congr rfl
    intro p hp
    have g := List.mem_toFinset.mp hp
    have : Fact p.Prime := ⟨(f p g).1⟩
    rw [(at_finite f nd _).mp (ha.2 p),ite_eq_left g,ite_eq_left g]
    exact ite_eq_left rfl
  rw [e]
  exact h

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
