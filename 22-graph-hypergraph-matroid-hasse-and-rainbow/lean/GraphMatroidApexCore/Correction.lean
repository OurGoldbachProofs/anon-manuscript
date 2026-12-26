import GraphMatroidApexCore.Thin

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem centerBounds {d : ℕ} (n : Nat.card Q = p^d) (hd : 0 < d)
    (nc : ¬IsMulCommutative Q) :
    ∃ j k : ℕ, 0 < j ∧ 2 ≤ k ∧ j+k=d ∧ Nat.card (center Q) = p^j ∧
      Nat.card (Q ⧸ center Q) = p^k := by
  obtain ⟨j,hj,h⟩ := IsPGroup.card_center_eq_prime_pow n hd
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    ((center Q).card_quotient_dvd_card.trans (dvd_of_eq n))
  have t := (center Q).card_eq_card_quotient_mul_card_subgroup
  rw [n,h,e,mul_comm,← pow_add] at t
  refine ⟨j,k,hj,?_,Nat.pow_right_injective (Fact.out : p.Prime).two_le t.symm,h,e⟩
  by_contra! lt
  have := isCyclic_of_card_dvd_prime (α := Q ⧸ center Q) (p:=p) (by
    rw [e]; simpa using pow_dvd_pow p (show k ≤ 1 by omega))
  exact nc (isMulCommutative_of_isCyclic_quotient_center_self Q)

theorem centerThree (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q) :
    Nat.card (center Q) = p ∧ Nat.card (Q ⧸ center Q) = p^2 := by
  obtain ⟨j,k,h,l,u,a,b⟩ := centerBounds n (by decide) nc
  rw [show j = 1 by omega,pow_one] at a
  rw [show k = 2 by omega] at b
  exact ⟨a,b⟩

theorem properBound [Finite Q] (n : Nat.card Q = p^3) (H : Subgroup Q) (e : H ≠ ⊤) :
    Nat.card H ≤ p^2 := by
  obtain ⟨j,hj,a⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (H.card_subgroup_dvd_card.trans (dvd_of_eq n))
  have h : j ≠ 3 := fun t => e (H.eq_top_of_card_eq (by rw [a,t,n]))
  rw [a]
  exact Nat.pow_le_pow_right (NeZero.pos p) (by omega)

theorem centCom (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q) (a b : Q) :
    a*b/(b*a) ∈ center Q := by
  apply QuotientGroup.eq_iff_div_mem.mp
  rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul]
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (centerThree n nc).2).is_comm.comm _ _

variable {S : Support Q}
theorem twoProj (h : Rigid S) (x y : St S) (a : x.val.1 = y.val.1) (b : x.val.2.1 = y.val.2.1) :
    x = y := by
  have e := (St S).div_mem x.property y.property
  have d : (1,1,x.val.2.2/y.val.2.2) ∈ St S := by
    simpa [Prod.div_def,a,b] using e
  have z := h _ (fun _ _ t => by simpa using stab d t :
    ∀ u v, S u v → S u (v*(x.val.2.2/y.val.2.2)⁻¹))
  exact Subtype.ext (Prod.ext a (Prod.ext b (div_eq_one.mp (inv_eq_one.mp z))))

variable [Finite Q]
theorem fiberLimit {X : Type*} [Finite X] (a b : X → Q)
    (hi : ∀ u v, a u = a v → b u = b v → u = v)
    (h : ∀ u v, a u = a v → (b v)⁻¹*b u ∈ center Q) :
    Nat.card X ≤ Nat.card Q * Nat.card (center Q) := by
  classical
  let _ := Fintype.ofFinite Q
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv a),Nat.card_sigma]
  have bound (q : Q) : Nat.card {x // a x = q} ≤ Nat.card (center Q) := by
    by_cases e : ∃ v, a v = q
    · obtain ⟨v,rfl⟩ := e
      apply Nat.card_le_card_of_injective (fun u => (⟨_,h u.val v u.property⟩ : center Q))
      intro u w hw
      exact Subtype.ext (hi _ _ (u.property.trans w.property.symm)
        (mul_left_cancel (congrArg Subtype.val hw)))
    · let _ : IsEmpty {x // a x = q} := ⟨fun x => e ⟨_,x.property⟩⟩
      simp
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun q _ => bound q)

variable (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q) (h : Rigid S)
    (big : p^4 < Nat.card (St S))
include n nc h big

theorem diagonal : ∃ b c : Q, b ∉ center Q ∧ (b,b,c) ∈ St S := by
  by_contra! no
  have b := fiberLimit (fun u : St S => u.val.1/u.val.2.1) (fun u => u.val.2.1)
    (by
      intro u v e t
      rw [t] at e
      exact twoProj h u v (by simpa [div_eq_mul_inv] using e) t)
    (by
      intro u v e
      have z : v.val.1⁻¹*u.val.1 = v.val.2.1⁻¹*u.val.2.1 := by
        rw [inv_mul_eq_iff_eq_mul]
        rw [← div_mul_cancel u.val.1 u.val.2.1,e,div_eq_mul_inv,mul_assoc]
      by_contra d
      apply no _ (v.val.2.2⁻¹*u.val.2.2) d
      have g := (St S).mul_mem ((St S).inv_mem v.property) u.property
      simpa [Prod.mul_def,z] using g)
  rw [n,(centerThree n nc).1,← pow_succ] at b
  exact big.not_ge b

theorem repair : ∃ u v w : Q, (u,v,w) ∈ St S ∧ u ∈ center Q ∧
    v ∈ center Q ∧ w ∈ center Q ∧ u ≠ v := by
  by_contra! no
  have same (x y : St S) :
      x.val.1*y.val.1/(y.val.1*x.val.1) =
      x.val.2.1*y.val.2.1/(y.val.2.1*x.val.2.1) := by
    exact no _ _ _ ((St S).div_mem ((St S).mul_mem x.property y.property)
      ((St S).mul_mem y.property x.property)) (centCom n nc _ _) (centCom n nc _ _) (centCom n nc _ _)
  let a : Tri Q →* Q := MonoidHom.fst _ _
  let b : Tri Q →* Q := (MonoidHom.fst _ _).comp (MonoidHom.snd _ _)
  have small (r t : Tri Q →* Q) (ht : (St S).map t = ⊤)
      (hi : ∀ x y : St S, r x.val = r y.val → t x.val = t y.val → x = y)
      (he : ∀ x y : St S, r x.val = 1 → t x.val*t y.val = t y.val*t x.val) : False := by
    have d := fiberLimit (fun x : St S => r x.val) (fun x => t x.val) hi (by
      intro u v e
      apply mem_center_iff.mpr
      intro z
      obtain ⟨y,hy,rfl⟩ := mem_map.mp (show z ∈ (St S).map t by rw [ht]; trivial)
      have hv := he (v⁻¹*u) ⟨y,hy⟩ (by simp [e])
      simpa using hv.symm)
    rw [n,(centerThree n nc).1,← pow_succ] at d
    exact big.not_ge d
  by_cases ha : (St S).map a = ⊤
  · exact small b a ha (fun x y u v => twoProj h x y v u) (by
      intro x y e
      change x.val.2.1 = 1 at e
      apply div_eq_one.mp
      exact (same x y).trans (by simp [e]))
  by_cases hb : (St S).map b = ⊤
  · exact small a b hb (twoProj h) (by
      intro x y e
      change x.val.1 = 1 at e
      apply div_eq_one.mp
      exact (same x y).symm.trans (by simp [e]))
  let g : St S → (St S).map a × (St S).map b :=
    fun x => (⟨_,mem_map_of_mem a x.property⟩,⟨_,mem_map_of_mem b x.property⟩)
  have d := Nat.card_le_card_of_injective g (fun x y e => twoProj h x y
    (congrArg (fun v => v.1.val) e) (congrArg (fun v => v.2.val) e))
  rw [Nat.card_prod] at d
  exact big.not_ge (d.trans ((Nat.mul_le_mul (properBound n _ ha) (properBound n _ hb)).trans
    (by rw [← pow_add])))

end
end GraphMatroidApex
