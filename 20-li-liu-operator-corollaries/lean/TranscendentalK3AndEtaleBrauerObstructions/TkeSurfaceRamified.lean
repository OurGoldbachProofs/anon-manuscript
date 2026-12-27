import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


theorem Factors.nonzero {L : List ℕ} (h : Factors L) : L.prod ≠ 0 :=
  List.prod_ne_zero fun t => (h 0 t).1.ne_zero rfl

theorem Factors.squarefree {L : List ℕ} (h : Factors L) (hn : L.Nodup) :
    Squarefree L.prod :=
  (Nat.squarefree_iff_nodup_primeFactorsList h.nonzero).mpr
    ((Nat.primeFactorsList_unique rfl (fun p t => (h p t).1)).nodup_iff.mp hn)

variable {p : ℕ} [Fact p.Prime]

theorem div_red {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem int_val (x : ℤ) : (x : ℤ_[p]).valuation = x.natAbs.factorization p := by
  apply Nat.cast_injective (R := ℤ)
  rw [← PadicInt.valuation_coe,PadicInt.coe_intCast,Padic.valuation_intCast,
    Nat.factorization_def _ (Fact.out : p.Prime)]
  rfl

theorem nat_val (x : ℕ) : (x : ℤ_[p]).valuation = x.factorization p := by
  simpa using int_val (p := p) (x : ℤ)

theorem val_unit {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : x.valuation = 0 := by
  by_contra e
  have ne : x ≠ 0 := by rintro rfl; exact h (map_zero _)
  have t := (PadicInt.mem_span_pow_iff_le_valuation x ne 1).mpr (by omega)
  rw [pow_one,Ideal.mem_span_singleton,← div_red] at t
  exact h t

theorem ramified_cancel {M w : ℤ_[p]} (hm : M.valuation = 1)
    (h : (p : ℤ_[p])^2 ∣ M*w^2) : PadicInt.toZMod w = 0 := by
  by_contra e
  have hw : w ≠ 0 := by rintro rfl; exact e (map_zero _)
  have hn : M ≠ 0 := by rintro rfl; simp at hm
  rw [← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero hn (pow_ne_zero 2 hw)),
    PadicInt.valuation_mul hn (pow_ne_zero 2 hw),hm,PadicInt.valuation_pow,val_unit e] at h
  omega

def Primitive (u v x y z : ℤ_[p]) : Prop :=
  Nonzero (PadicInt.toZMod u) (PadicInt.toZMod v) (PadicInt.toZMod x)
    (PadicInt.toZMod y) (PadicInt.toZMod z)

theorem ramified_edge {M u v x y z : ℤ_[p]} (hm : M.valuation = 1)
    (h : On M u v x y z) (nz : Primitive u v x y z)
    (hu : PadicInt.toZMod u = 0) (hv : PadicInt.toZMod v = 0) : False := by
  have dz : PadicInt.toZMod M = 0 := by
    by_contra g
    rw [val_unit g] at hm
    contradiction
  have hx : PadicInt.toZMod x = 0 := by
    simpa [hu,dz] using (h.map PadicInt.toZMod).1.symm
  have du := div_red.mp hu
  have dv := div_red.mp hv
  have dx := pow_dvd_pow_of_dvd (div_red.mp hx) 2
  have hy := ramified_cancel (w := y) hm (by
    rw [show M*y^2 = x^2-u*v by linear_combination h.1]
    exact dvd_sub dx (by rw [sq]; exact mul_dvd_mul du dv))
  have hz := ramified_cancel (w := z) hm (by
    rw [show M*z^2 = x^2-(u+v)*(u+2*v) by linear_combination h.2]
    exact dvd_sub dx (by rw [sq]; exact mul_dvd_mul (dvd_add du dv) (dvd_add du (dvd_mul_of_dvd_right dv _))))
  exact nz ⟨hu,hv,hx,hy,hz⟩

theorem flip {a b t x : ZMod p} (h : a*b = x^2) (hx : x ≠ 0) (ns : ¬ IsSquare (a*t)) :
    ¬ IsSquare (b*t) := by
  intro g
  have ha : a ≠ 0 := by rintro rfl; exact ns ⟨0,by ring⟩
  have hb : b ≠ 0 := right_ne_zero_of_mul (h.symm ▸ pow_ne_zero 2 hx)
  apply ns
  have e := g.mul (show IsSquare (a^2) from ⟨_,sq _⟩)
  have w := e.div (show IsSquare (x^2) from ⟨_,sq _⟩)
  rwa [show b*t*a^2 / x^2 = a*t by rw [← h]; field_simp] at w

theorem branch {u v x : ZMod p} (hp : p % 8 = 5) (h : u*v = x^2)
    (k : (u+v)*(u+2*v) = x^2) (nz : u = 0 → v = 0 → False) :
    ¬ IsSquare (u*(u+v)) ∧ ¬ IsSquare (u*(u+2*v)) ∧
    ¬ IsSquare (v*(u+v)) ∧ ¬ IsSquare (v*(u+2*v)) := by
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro e
    exact two_nonsquare hp ⟨0,by rw [e,mul_zero]⟩
  have hv : v ≠ 0 := by
    intro hv
    exact nz (sq_eq_zero_iff.mp (by rw [hv] at h k; linear_combination k - h)) hv
  have hu : u ≠ 0 := by
    intro hu
    rw [hu] at h k
    exact (mul_ne_zero h₂ (pow_ne_zero 2 hv)) (by linear_combination k-h)
  have hx : x ≠ 0 := by
    intro e
    exact mul_ne_zero hu hv (by simp [h,e])
  have hw : u+v ≠ 0 := left_ne_zero_of_mul (k.trans_ne (pow_ne_zero 2 hx))
  have b : ¬ IsSquare (v*(u+v)) := by
    rintro ⟨s,hs⟩
    have sn : s ≠ 0 := left_ne_zero_of_mul (hs.symm.trans_ne (mul_ne_zero hv hw))
    apply two_nonsquare hp
    refine ⟨(u+2*v)/s,?_⟩
    field_simp
    linear_combination h-k-2*hs
  have a := flip (a := v) (by rw [mul_comm]; exact h) hx b
  have c := flip k hx (t := u) (by rwa [mul_comm])
  have d := flip k hx (t := v) (by rwa [mul_comm])
  rw [mul_comm] at c d
  exact ⟨a,c,b,d⟩

theorem ramified {M u v x y z : ℤ_[p]} (hp : p % 8 = 5) (hm : M.valuation = 1)
    (h : On M u v x y z) (nz : Primitive u v x y z) :
    ∀ a b, (a = u ∨ a = v) → (b = u+v ∨ b = u+2*v) →
      ¬ IsSquare (PadicInt.toZMod (a*b)) := by
  have dz : PadicInt.toZMod M = 0 := by
    by_contra g
    rw [val_unit g] at hm
    contradiction
  have e := h.map PadicInt.toZMod
  simp only [On,dz,zero_mul,sub_zero] at e
  obtain ⟨a,b,c,d⟩ := branch hp e.1 e.2 (ramified_edge hm h nz)
  rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp only [map_mul,map_add,map_ofNat] <;> assumption

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
