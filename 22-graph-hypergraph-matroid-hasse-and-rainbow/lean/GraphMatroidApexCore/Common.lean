import GraphMatroidApexCore.Correction

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem genPrime [Finite Q] (H : Subgroup Q) (n : Nat.card H = p) {a : Q}
    (ha : a ∈ H) (ne : a ≠ 1) : zpowers a = H := by
  apply eq_of_le_of_card_ge (zpowers_le.mpr ha)
  have e := H.orderOf_dvd_natCard ha
  rw [n] at e
  rw [Nat.card_zpowers,n,orderOf_eq_prime (orderOf_dvd_iff_pow_eq_one.mp e) ne]

variable {S : Support Q}

theorem correctionAt [Finite Q] (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q) (h : Rigid S)
    (big : p^4 < Nat.card (St S)) :
    ∃ b c : Q, b ∉ center Q ∧ ∀ x, ∃ v w : Q, v ∈ center Q ∧ w ∈ center Q ∧
      ∀ y, S x y → S x ((v*b)*y*(w*c)⁻¹) := by
  obtain ⟨b,c,hb,g⟩ := diagonal n nc h big
  obtain ⟨u,v,w,d,a,e,l,t⟩ := repair n nc h big
  refine ⟨b,c,hb,fun x => ?_⟩
  have hb' := centCom n nc x b
  rw [← genPrime _ (centerThree n nc).1 ((center Q).div_mem a e) (div_ne_one.mpr t)] at hb'
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hb'
  rw [Commute.div_zpow (show Commute u v from mem_center_iff.mp e u)] at hk
  have ev := (center Q).zpow_mem e k
  refine ⟨v^k,w^k,ev,(center Q).zpow_mem l k,fun y hy => ?_⟩
  have r : u^k*b*x*(v^k*b)⁻¹ = x := by
    have eq : u^k = x*b/(b*x)*v^k := (div_eq_iff_eq_mul.mp hk)
    rw [mul_inv_eq_iff_eq_mul,eq,← mul_assoc x,mem_center_iff.mp ev x]
    rw [mem_center_iff.mp ev (x*b/(b*x)),mul_assoc,mul_assoc (v^k), div_mul_cancel,mul_assoc]
  have z : (u^k*b,v^k*b,w^k*c) ∈ St S := (St S).mul_mem ((St S).zpow_mem d k) g
  simpa only [r] using stab z hy

open scoped Classical
theorem sameCoset (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q)
    {b c v w t : Q} (hv : v ∈ center Q) (hw : w ∈ center Q)
    (ht : (b/c ∈ center Q ∧ t=b) ∨ t=b/c) (y : Q) :
    Commute (y*((v*b)*y*(w*c)⁻¹)⁻¹) t := by
  let q := QuotientGroup.mk' (center Q)
  have h (x z : Q) : q x * q z = q z * q x :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (centerThree n nc).2).is_comm.comm _ _
  have ha : q v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
  have hd : q w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
  let r := y*((v*b)*y*(w*c)⁻¹)⁻¹
  have e : q r = (q (b/c))⁻¹ := by
    simp only [r,map_mul,map_inv,ha,hd,one_mul,map_div]
    rw [show q b * q y * (q c)⁻¹ = q b / q c * q y by
      rw [div_eq_mul_inv,mul_assoc,mul_assoc,(show Commute (q y) (q c) from h y c).inv_right.eq]]
    group
  rcases ht with ⟨a,et⟩|rfl
  · subst t
    have he : q (b/c) = 1 := (QuotientGroup.eq_one_iff _).mpr a
    have m : r ∈ center Q := (QuotientGroup.eq_one_iff _).mp (show q r = 1 by rw [e,he,inv_one])
    exact (show Commute b r from mem_center_iff.mp m b).symm
  · have m : r * (b/c) ∈ center Q := (QuotientGroup.eq_one_iff _).mp
      (show q _ = 1 by rw [map_mul,e,inv_mul_cancel])
    have a := mem_center_iff.mp m (b/c)
    exact mul_right_cancel (b:=b/c) (by rw [← a,← mul_assoc (b/c) r])

theorem fixedCoset (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q)
    {b c v w t y z : Q} (hv : v ∈ center Q) (hw : w ∈ center Q)
    (ht : if b/c ∈ center Q then t=b else t=b/c)
    (hy : (v*b)*y*(w*c)⁻¹ = y) (hz : (v*b)*z*(w*c)⁻¹ = z) :
    Commute (y*z⁻¹) t := by
  rw [mul_inv_eq_iff_eq_mul] at hy hz
  have a : b/c ∈ center Q := by
    let q := QuotientGroup.mk' (center Q)
    have ha : q v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
    have hd : q w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
    have e := congrArg q hy
    simp only [map_mul,ha,hd,one_mul] at e
    have h : q y * q c = q c * q y :=
      (IsPGroup.isMulCommutative_of_card_eq_prime_sq (centerThree n nc).2).is_comm.comm _ _
    exact QuotientGroup.eq_iff_div_mem.mp (mul_right_cancel (e.trans h))
  rw [ite_eq_left a] at ht
  subst t
  have e : (v*b)*(y*z⁻¹) = y*z⁻¹*(v*b) := by
    rw [← mul_assoc,hy,mul_assoc y (w*c),mul_assoc y z⁻¹]
    have h : w*c*z⁻¹ = z⁻¹*(v*b) := by rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← hz,mul_inv_cancel_right]
    rw [h]
  rw [mul_assoc,← mul_assoc _ v,mem_center_iff.mp hv, mul_assoc v (y*z⁻¹)] at e
  exact (mul_left_cancel e).symm

theorem common [Finite G] [Finite Q] (n : Nat.card Q = p^3) (nc : ¬IsMulCommutative Q)
    (h : Rigid S) (big : p^4 < Nat.card (St S)) {C : Cover p G Q} (f : Layer C S) :
    ∃ t : Q, t ∉ center Q ∧ Nonempty (Classes S (Q ⧸ centralizer {t})) := by
  classical
  obtain ⟨b,c,hb,q⟩ := correctionAt n nc h big
  let t := if b/c ∈ center Q then b else b/c
  have hn : t ∉ center Q := by unfold t; split <;> assumption
  let D (y : Q) : Q ⧸ centralizer {t} := QuotientGroup.mk (y⁻¹)
  have eq (y z : Q) : D y = D z ↔ Commute (y*z⁻¹) t := by
    unfold D
    rw [QuotientGroup.eq,inv_inv,mem_centralizer_singleton_iff]
  refine ⟨t,hn,colClass f D (by intro a; obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective a; exact ⟨u⁻¹,by simp [D]⟩) ?_⟩
  intro x
  obtain ⟨v,w,hv,hw,step⟩ := q x
  by_cases hfix : ∀ y, S x y → v*b*y*(w*c)⁻¹ = y
  · intro y z hy hz
    exact (eq _ _).mpr (fixedCoset n nc hv hw (by unfold t; split <;> rfl)
      (hfix y hy) (hfix z hz))
  push Not at hfix
  obtain ⟨r,hr,move⟩ := hfix
  have e (y : Q) (hy : S x y) : D y = D r := by
    obtain ⟨i,rfl⟩ := swept n f x _ _ r step hr move y hy
    clear hy
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ',mul_inv_rev]
      refine Eq.trans ?_ ih
      symm
      have d := (eq _ _).mpr (sameCoset (b:=b) (c:=c) n nc hv hw
        (show (b/c ∈ center Q ∧ t=b) ∨ t=b/c by unfold t; split <;> simp_all) ((v*b)^i*r*((w*c)^i)⁻¹))
      simpa only [mul_assoc] using d
  exact fun y z a d => (e y a).trans (e z d).symm

end
end GraphMatroidApex
