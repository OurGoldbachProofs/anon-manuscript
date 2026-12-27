import TranscendentalK3AndEtaleBrauerObstructions.TkeSurfaceUnramified

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Surface


def Integral (M : ℕ) (u v x y z : ℤ) : Prop :=
  On (M:ℤ) u v x y z ∧ Nonzero u v x y z ∧
  ∀ p : ℕ, ∀ [Fact p.Prime], Primitive (p := p) u v x y z

theorem integral_of_rational {M : ℕ} (h : Soluble (M:ℚ)) : Soluble (M:ℤ) := by
  obtain ⟨u,v,x,y,z,h,hz⟩ := h
  let d := u.den*v.den*x.den*y.den*z.den
  have nd : (d:ℚ) ≠ 0 := by unfold d; positivity
  have clear (a : ℚ) (ha : a.den ∣ d) : ∃ n : ℤ, (d:ℚ)*a = n := by
    obtain ⟨r,e⟩ := ha
    refine ⟨(r:ℤ)*a.num,?_⟩
    rw [e]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  obtain ⟨a,ea⟩ := clear u (by unfold d; simp [mul_assoc])
  obtain ⟨b,eb⟩ := clear v (by unfold d; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  obtain ⟨c,ec⟩ := clear x (by unfold d; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨e,ee⟩ := clear y (by unfold d; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨f,ef⟩ := clear z (dvd_mul_left _ _)
  have w := h.scale d
  rw [ea,eb,ec,ee,ef] at w
  refine ⟨a,b,c,e,f,?_,?_⟩
  · unfold On at w ⊢
    exact_mod_cast w
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp [nd] at ea eb ec ee ef
    exact hz ⟨ea,eb,ec,ee,ef⟩

theorem primitive_exists {M : ℕ} (h : Soluble (M:ℤ)) :
    ∃ u v x y z, Integral M u v x y z := by
  classical
  let P := fun n => ∃ u v x y z, On (M:ℤ) u v x y z ∧ Nonzero u v x y z ∧
    u.natAbs + v.natAbs + x.natAbs + y.natAbs + z.natAbs = n
  have ex : ∃ n, P n := by
    obtain ⟨u,v,x,y,z,h,hz⟩ := h
    exact ⟨_,u,v,x,y,z,h,hz,rfl⟩
  obtain ⟨u,v,x,y,z,eq,nz,size⟩ := Nat.find_spec ex
  refine ⟨u,v,x,y,z,eq,nz,?_⟩
  intro p hp
  by_contra he
  simp only [Primitive,Nonzero,map_intCast,not_not,ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨e,rfl⟩,⟨f,rfl⟩⟩ := he
  have pp : p.Prime := Fact.out
  have pn : (p:ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast pp.ne_zero)
  have sm : On (M:ℤ) a b c e f := by
    constructor
    · apply mul_left_cancel₀ pn
      linear_combination eq.1
    · apply mul_left_cancel₀ pn
      linear_combination eq.2
  have nv : Nonzero a b c e f := by
    rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp [Nonzero] at nz
  have bound := Nat.find_min' ex (m := a.natAbs+b.natAbs+c.natAbs+e.natAbs+f.natAbs)
    ⟨a,b,c,e,f,sm,nv,rfl⟩
  simp only [Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_add] at size
  have pos : 0 < a.natAbs+b.natAbs+c.natAbs+e.natAbs+f.natAbs := by
    unfold Nonzero at nv
    omega
  have lt := Nat.mul_lt_mul_of_pos_right pp.one_lt pos
  omega

theorem mod_eight {L : List ℕ} (h : Factors L) (odd : Odd L.length) :
    L.prod % 8 = 5 := by
  have aux : L.prod % 8 = 5^L.length % 8 := by
    clear odd
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.prod_cons,List.length_cons,pow_succ',Nat.mul_mod,(h _ List.mem_cons_self).2,
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),Nat.mul_mod 5 (5^L.length)]
  obtain ⟨n,e⟩ := odd
  rw [aux,e,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
  norm_num

theorem ramified_jacobi {M : ℕ} {u v x y z : ℤ} (h : Integral M u v x y z)
    (sf : Squarefree M) {p : ℕ} (pr : p.Prime) (hp : p % 8 = 5) (hd : p ∣ M) :
    jacobiSym (u*(u+v)) p = -1 := by
  have : Fact p.Prime := ⟨pr⟩
  rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  have e := h.1.map (Int.castRingHom ℤ_[p])
  simp only [Int.coe_castRingHom,Int.cast_natCast] at e
  have t := ramified hp ((nat_val (p := p) M).trans
    (Nat.factorization_eq_one_of_squarefree sf pr hd)) e (h.2.2 p) _ _ (.inl rfl) (.inl rfl)
  simpa only [map_mul,map_add,map_intCast,Int.cast_mul,Int.cast_add] using t

theorem other_jacobi {M : ℕ} {u v x y z : ℤ} (h : Integral M u v x y z)
    (r : M % 8 = 5) {p : ℕ} (pr : p.Prime) (hp : ¬ p ∣ M) :
    jacobiSym (p:ℤ) M ^ (u*(u+v)).natAbs.factorization p = 1 := by
  have : Fact p.Prime := ⟨pr⟩
  have e := h.1.map (Int.castRingHom ℤ_[p])
  simp only [Int.coe_castRingHom,Int.cast_natCast] at e
  by_cases h₂ : p = 2
  · subst p
    have hm : eight (M:ℤ_[2]) = 5 := by
      rw [map_natCast,show (↑M : ZMod (2^3)) = ↑(M%8) by simp,r]
      decide
    have t := dyadic hm e (h.2.2 2) _ _ (.inl rfl) (.inl rfl)
    rw [← int_val (p := 2),Int.cast_mul,Int.cast_add,Nat.cast_ofNat,
      jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight,r]
    simpa [show M % 2 ≠ 0 by omega] using (t.neg_one_pow (α := ℤ))
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega : M%4=1)
    (pr.odd_of_ne_two h₂),← jacobiSym.legendreSym.to_jacobiSym]
  have m : ((M:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]; exact hp
  rcases legendreSym.eq_one_or_neg_one p m with g | g
  · rw [g,one_pow]
  · have ns := (legendreSym.eq_neg_one_iff' (p := p) (a := M)).mp g
    have t := inert (M := (M:ℤ_[p])) (by rwa [map_natCast]) e (h.2.2 p) _ _ (.inl rfl) (.inl rfl)
    rw [g,← int_val (p := p),Int.cast_mul,Int.cast_add]
    exact t.neg_one_pow

theorem ramified_product {L : List ℕ} (f : Factors L) (nd : L.Nodup)
    {u v x y z : ℤ} (h : Integral L.prod u v x y z) :
    jacobiSym (u*(u+v)) L.prod = (-1)^L.length := by
  rw [jacobiSym.list_prod_right (fun p hp => (f p hp).1.ne_zero)]
  have e : L.map (fun p => jacobiSym (u*(u+v)) p) = L.map (fun _ => (-1:ℤ)) := by
    apply List.map_congr_left
    intro p hp
    exact ramified_jacobi h (f.squarefree nd) (f p hp).1 (f p hp).2 (List.dvd_prod hp)
  rw [e,List.map_const',List.prod_replicate]

theorem reciprocal_product {L : List ℕ} (f : Factors L) (nd : L.Nodup)
    (od : Odd L.length) {u v x y z : ℤ} (h : Integral L.prod u v x y z) :
    jacobiSym (u*(u+v)) L.prod = 1 := by
  let D := u*(u+v)
  have r := mod_eight f od
  have cop (p : ℕ) (pp : p.Prime) (hd : p ∣ D.natAbs) : ¬ p ∣ L.prod := by
    intro dv
    have : Fact p.Prime := ⟨pp⟩
    have t := ramified_jacobi h (f.squarefree nd) pp (f _ (f.mem pp dv)).2 dv
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one] at t
    apply t
    have zero : (D:ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hd)
    exact ⟨0,by rw [mul_zero]; exact zero⟩
  have d : D.natAbs ≠ 0 := by
    intro e
    have nl : L ≠ [] := by intro t; simp [t] at od
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil L nl
    exact cop p (f p hp).1 (e ▸ dvd_zero p) (List.dvd_prod hp)
  let J : ℕ →* ℤ :=
    { toFun := fun n => jacobiSym n L.prod
      map_one' := by simp [jacobiSym.one_left]
      map_mul' := fun a b => by rw [Nat.cast_mul,jacobiSym.mul_left] }
  have a : J D.natAbs = 1 := by
    rw [Nat.prod_primeFactors_pow_factorization d,map_prod]
    apply Finset.prod_eq_one
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    rw [map_pow]
    exact other_jacobi h r pp (cop p pp (Nat.dvd_of_mem_primeFactors hp))
  change jacobiSym (D.natAbs:ℤ) L.prod = 1 at a
  rw [Int.natCast_natAbs] at a
  rcases le_total 0 D with g|g
  · rw [abs_of_nonneg g] at a
    exact a
  · rw [abs_of_nonpos g,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_eq_if_mod_four,ite_eq_right (by omega),ite_eq_left (by omega),one_mul] at a
    exact a

theorem obstruction {L : List ℕ} (f : Factors L) (nd : L.Nodup) (od : Odd L.length) :
    ¬ Soluble (L.prod:ℚ) := by
  intro t
  obtain ⟨u,v,x,y,z,h⟩ := primitive_exists (integral_of_rational t)
  have e := ramified_product f nd h
  rw [reciprocal_product f nd od h,od.neg_one_pow] at e
  norm_num at e

end Surface
end TranscendentalK3AndEtaleBrauerObstructions
