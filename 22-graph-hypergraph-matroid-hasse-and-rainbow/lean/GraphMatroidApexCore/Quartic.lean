import GraphMatroidApexCore.Center

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ}
local notation "K" => ZMod p

theorem classPower (x y : G) (h : x*y/(y*x) ∈ center G) (e : (x*y/(y*x))^p = 1) :
    x^p*y=y*x^p := by
  let c := x*y/(y*x)
  have eq : x*y=c*(y*x) := (div_mul_cancel _ _).symm
  have he (i : ℕ) : x^i*y=c^i*(y*x^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc,eq,← mul_assoc,mem_center_iff.mp h,mul_assoc,← mul_assoc (x^i),ih,
        pow_succ' c]
      simp [mul_assoc,c]
  rw [he,show c^p=1 from e,one_mul]

theorem quotientOrder [NeZero p] (n : Nat.card G = p^4) (z : G) (h : orderOf z=p) :
    Nat.card (G ⧸ zpowers z) = p^3 := by
  have e := (zpowers z).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_zpowers,h,n] at e
  exact mul_right_cancel₀ (NeZero.ne p) (by rw [← pow_succ,e])

variable [Fact p.Prime]
theorem nonabelianQuartic (hp2 : p ≠ 2) (n : Nat.card G = p^4)
    (nc : ¬IsMulCommutative G) : p^9 ∣ Total G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [n]; exact pow_ne_zero 4 (Fact.out : p.Prime).ne_zero)
  have hp : 3 ≤ p := by have h := (Fact.out : p.Prime).two_le; omega
  by_contra bad
  have all (z : G) (hz : orderOf z=p) (hc : z ∈ center G) (x y : G) :
      x*y/(y*x) ∈ zpowers z := by
    let _ := normal_of_le_center (zpowers_le.mpr hc)
    obtain ⟨C,_⟩ := zline z hz hc
    have comm : IsMulCommutative (G ⧸ zpowers z) :=
      Classical.byContradiction fun h => bad (noncommutativeBase hp C (quotientOrder n z hz) h)
    apply QuotientGroup.eq_iff_div_mem.mp
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul]
    exact comm.is_comm.comm _ _
  obtain ⟨k,hk,m⟩ := IsPGroup.card_center_eq_prime_pow n (by decide)
  obtain ⟨z',hz'⟩ := exists_prime_orderOf_dvd_card' (G:=center G) p (by
    rw [m]; exact dvd_pow_self _ (by omega))
  let z := z'.val
  have hz : orderOf z = p := (orderOf_coe z').trans hz'
  let Z := zpowers z
  have hc : Z ≤ center G := zpowers_le.mpr z'.property
  have zn : Nat.card Z = p := (Nat.card_zpowers z).trans hz
  let _ := normal_of_le_center hc
  obtain ⟨C,eq⟩ := zline z hz z'.property
  have kill (t : G) : C.π t = 1 ↔ t ∈ Z := by rw [eq]; exact QuotientGroup.eq_one_iff t
  have inside (i : K) : C.z i ∈ Z := (kill _).mp (C.kill _)
  have com (x y : G) : x*y/(y*x) ∈ Z := all z hz z'.property x y
  have c2 := classTwo n nc (fun x y => hc (com x y))
  have pow (x : G) : x^p ∈ center G := mem_center_iff.mpr fun y =>
    (classPower x y (hc (com x y)) (orderOf_dvd_iff_pow_eq_one.mp
      ((Z.orderOf_dvd_natCard (com x y)).trans (dvd_of_eq zn)))).symm
  obtain ⟨r,s,ne⟩ : ∃ r s : G, r*s ≠ s*r := by
    by_contra! h
    exact nc ⟨⟨h⟩⟩
  have line (x : G) (hx : x ∈ center G) (e : x^p=1) : C.π x=1 := by
    by_cases t : x=1
    · rw [t,map_one]
    have o := orderOf_eq_prime e t
    have l := genPrime Z zn (com r s) (div_ne_one.mpr ne)
    have v := genPrime (zpowers x) ((Nat.card_zpowers x).trans o) (all x o hx r s) (div_ne_one.mpr ne)
    apply (kill _).mpr
    rw [← l,v]
    exact mem_zpowers x
  have qn := quotientOrder n z hz
  by_cases e : ∀ x : G, (x^p)^p=1
  · have comm : IsMulCommutative (G ⧸ Z) := by
      refine ⟨⟨?_⟩⟩
      intro x y
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_mul,← QuotientGroup.mk_mul]
      exact QuotientGroup.eq_iff_div_mem.mpr (com a b)
    obtain ⟨A,_,_,size,⟨D⟩⟩ := characters (p:=p) (MonoidHom.id (G ⧸ Z)) surjective_id comm
      (by
        intro t
        obtain ⟨u,rfl⟩ := C.onto t
        rw [← map_pow]; exact line _ (pow u) (e u))
    apply bad
    exact freeCycle D qn n hp (center G) (fun i => hc (inside i)) line (by
      rw [size,c2,show Nat.card (G ⧸ Z) = p^3 from qn,← pow_add])
  push Not at e
  obtain ⟨x,hx⟩ := e
  have ox : orderOf x = p^3 := by
    obtain ⟨d,hd,t⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      ((orderOf_dvd_natCard x).trans (dvd_of_eq n))
    have ne4 : d ≠ 4 := by
      intro a
      have := isCyclic_of_orderOf_eq_card x (by rw [n,t,a])
      exact nc IsCyclic.isMulCommutative
    have nd : ¬d ≤ 2 := by
      intro a
      apply hx
      rw [← pow_mul,← sq]
      exact orderOf_dvd_iff_pow_eq_one.mp (by rw [t]; exact pow_dvd_pow _ a)
    rw [t,show d=3 by omega]
  have cen : zpowers (x^p) = center G := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr (pow x))
    rw [c2,Nat.card_zpowers,orderOf_pow' _ (NeZero.ne p),ox,
      Nat.gcd_eq_right (dvd_pow_self _ (by decide)),pow_succ p 2,Nat.mul_div_cancel _ (NeZero.pos p)]
  have full : center G ≤ zpowers x := by rw [← cen];exact zpowers_le.mpr (pow_mem (mem_zpowers x) _)
  have small (u : G) (hu : u ∈ zpowers x) (up : u^p=1) : C.π u=1 := by
    apply line _ _ up
    obtain ⟨i,rfl⟩ := cyclicRep x hu
    rw [← pow_mul] at up
    have a := orderOf_dvd_iff_pow_eq_one.mpr up
    rw [ox,pow_succ p 2,Nat.mul_dvd_mul_iff_right (NeZero.pos p)] at a
    obtain ⟨j,rfl⟩ := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) a
    rw [pow_mul];exact pow_mem (pow x) _
  let q := QuotientGroup.map Z (center G) (MonoidHom.id G) hc
  have qs : Surjective q := QuotientGroup.map_surjective_of_surjective _ _ _
    QuotientGroup.mk_surjective _
  have cn : Nat.card (G ⧸ center G) = p^2 := by
    have a := (center G).card_eq_card_quotient_mul_card_subgroup
    rw [n,c2] at a
    exact mul_right_cancel₀ (pow_ne_zero 2 (NeZero.ne p)) (by rw [← pow_add,a])
  obtain ⟨A,_,_,size,⟨D⟩⟩ := characters q qs (IsPGroup.isMulCommutative_of_card_eq_prime_sq cn)
    (expCenter cn nc)
  exact bad (freeCycle D qn n hp (zpowers x) (fun i => full (hc (inside i))) small
    (by rw [size,cn,Nat.card_zpowers,ox,← pow_add]))

end
end GraphMatroidApex
