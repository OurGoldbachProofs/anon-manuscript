import GraphMatroidFrontierCore.Seventh
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Choose.Dvd

namespace GraphMatroidFrontier
open Subgroup Function
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem smallCenter (n : Nat.card G = p^3) (nc : ¬IsMulCommutative G) :
    Nat.card (center G) = p ∧ Nat.card (G ⧸ center G) = p^2 := by
  have h := (center G).card_eq_card_quotient_mul_card_subgroup
  obtain ⟨k,hk,he⟩ := IsPGroup.card_center_eq_prime_pow n (by decide)
  rw [n,he] at h
  by_cases h1 : k = 1
  · rw [h1,pow_one] at h he
    exact ⟨he, mul_right_cancel₀ (NeZero.ne p) (by rw [← h,← pow_succ])⟩
  have hd : Nat.card (G ⧸ center G) ∣ p := by
    apply (mul_dvd_mul_iff_left (show p^2 ≠ 0 from pow_ne_zero _ (NeZero.ne p))).mp
    rw [← pow_succ,h,mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow p (by omega))
  have := isCyclic_of_card_dvd_prime hd
  exact (nc (isMulCommutative_of_isCyclic_quotient_center_self G)).elim

theorem powersCentral [Finite G] (n : Nat.card G = p^3) (nc : ¬IsMulCommutative G)
    (x : G) : x^p ∈ center G := by
  have h := (smallCenter n nc).2
  let a : G ⧸ center G := x
  have hd := orderOf_dvd_natCard a
  rw [h] at hd
  obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  have hl : k ≤ 1 := by
    by_contra! he
    have := isCyclic_of_orderOf_eq_card a (by rw [h,e,show k=2 by omega])
    exact nc (isMulCommutative_of_isCyclic_quotient_center_self G)
  have ha : a^p=1 := orderOf_dvd_iff_pow_eq_one.mp (by
    rw [e]; simpa using pow_dvd_pow p hl)
  exact (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow]; exact ha)

structure PairData (p : ℕ) (G : Type*) [Group G] where
  x : G
  y : G
  z : G
  central : ∀ a, Commute z a
  ord : orderOf z = p
  swap : x*y = y*x*z

namespace PairData
variable (D : PairData p G)

def Z (a : K) := D.z ^ a.val

theorem zmodPower {p : ℕ} (D : PairData p G) (n : ℕ) : D.z^(n%p) = D.z^n := by
  have h := pow_mod_orderOf D.z n
  rwa [D.ord] at h

theorem zcast (n : ℕ) : D.Z (n : K) = D.z^n := by
  unfold Z
  rw [ZMod.val_natCast,D.zmodPower]

theorem za (a b : K) : D.Z (a+b) = D.Z a * D.Z b := by
  unfold Z
  rw [ZMod.val_add,D.zmodPower,pow_add]

theorem zi : Injective D.Z := by
  intro a b e
  have h := pow_inj_mod.mp e
  rw [D.ord,Nat.mod_eq_of_lt a.val_lt,Nat.mod_eq_of_lt b.val_lt] at h
  exact ZMod.val_injective _ h

theorem zc {p : ℕ} (D : PairData p G) (a : ZMod p) (x : G) : Commute (D.Z a) x := (D.central x).pow_left _

theorem zsur [Finite G] (sz : Nat.card (center G) = p) {a : G} (ha : a ∈ center G) :
    ∃ t, D.Z t = a := by
  let f : K → center G := fun i => ⟨D.Z i,mem_center_iff.mpr fun x => (D.zc i x).symm⟩
  have hi : Injective f := fun _ _ e => D.zi (congrArg Subtype.val e)
  obtain ⟨i,h⟩ := (hi.bijective_of_nat_card_le (by rw [sz,Nat.card_zmod])).surjective ⟨a,ha⟩
  exact ⟨i,congrArg Subtype.val h⟩

theorem pass {p : ℕ} (D : PairData p G) (i j : ℕ) : D.x^i*D.y^j = D.y^j * D.x^i * D.z^(i*j) := by
  have h (b : ℕ) : D.x*D.y^b = D.y^b*D.x*D.z^b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ,← mul_assoc,ih,((D.central D.y).pow_left b).right_comm,
        mul_assoc (D.y^b) D.x,D.swap,pow_succ,← ((D.central (D.z^b)).eq)]
      simp only [mul_assoc]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_assoc,h,← mul_assoc,← mul_assoc,ih,
      ((D.central D.x).pow_left (i*j)).right_comm,Nat.succ_mul,pow_add]
    simp only [mul_assoc]

theorem oddPower (hp : 3 ≤ p) (b : ℕ) : (D.y^b*D.x)^p = (D.y^p)^b * D.x^p := by
  have h (m : ℕ) : (D.y^b*D.x)^m = D.y^(b*m) * D.x^m * D.z^(b*(m.choose 2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,ih,((D.central (D.y^b * D.x)).pow_left _).right_comm,
        ← mul_assoc,mul_assoc (D.y^(b*m)) (D.x^m),D.pass m b,
        ← mul_assoc,← mul_assoc,((D.central D.x).pow_left (m*b)).right_comm,
        Nat.choose_succ_succ,Nat.choose_one_right,mul_add b m (m.choose 2),
        Nat.mul_succ, mul_comm b m, pow_add D.z,pow_add D.y,pow_succ]
      simp only [mul_assoc]
  have hd : p ∣ p.choose 2 := (Fact.out : p.Prime).dvd_choose_self (by decide) hp
  have he := orderOf_dvd_iff_pow_eq_one.mp (show orderOf D.z ∣ b*p.choose 2 by
    rw [D.ord]; exact dvd_mul_of_dvd_right hd _)
  rw [h,he,mul_one,mul_comm b p,pow_mul]

include D in
theorem normalize [Finite G] (n : Nat.card G = p^3) (nc : ¬IsMulCommutative G)
    (hp : 3 ≤ p) : ∃ E : PairData p G, E.x^p = 1 := by
  by_cases hx : D.x^p = 1
  · exact ⟨D,hx⟩
  have sy : D.y^p ≠ 1 ∨ D.y^p = 1 := ne_or_eq _ _
  rcases sy with hy|hy
  · obtain ⟨i,hi⟩ := D.zsur (smallCenter n nc).1 (powersCentral n nc D.x)
    obtain ⟨j,hj⟩ := D.zsur (smallCenter n nc).1 (powersCentral n nc D.y)
    have nz : j ≠ 0 := by
      intro e
      apply hy
      rw [← hj,e]
      simp [Z]
    let a : K := -i/j
    refine ⟨⟨D.y^a.val*D.x,D.y,D.z,D.central,D.ord,?_⟩,?_⟩
    · rw [mul_assoc,D.swap,← mul_assoc,← mul_assoc,
        (Commute.self_pow D.y a.val).symm.eq,mul_assoc D.y]
    · change (D.y^a.val*D.x)^p = 1
      rw [D.oddPower hp,← hj,← hi]
      have he : (D.Z j)^a.val = D.Z (a*j) := by
        unfold Z
        rw [← pow_mul,ZMod.val_mul,D.zmodPower,mul_comm]
      rw [he,← D.za,show a*j = -i by exact div_mul_cancel₀ _ nz,neg_add_cancel]
      simp [Z]
  · refine ⟨⟨D.y,D.x,D.z⁻¹,fun a => (D.central a).inv_left,by rw [orderOf_inv,D.ord],?_⟩,hy⟩
    rw [D.swap,mul_inv_cancel_right]

end PairData

theorem pairExists (n : Nat.card G = p^3) (nc : ¬IsMulCommutative G) :
    Nonempty (PairData p G) := by
  obtain ⟨x,y,hn⟩ : ∃ x y : G, x*y ≠ y*x := by
    by_contra! h
    exact nc ⟨⟨h⟩⟩
  let z := x*y/(y*x)
  obtain ⟨hs,hq⟩ := smallCenter n nc
  have hz : z ∈ center G := by
    apply QuotientGroup.eq_iff_div_mem.mp
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul]
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq hq).is_comm.comm _ _
  have e : z^p=1 := orderOf_dvd_iff_pow_eq_one.mp (by
    rw [← hs]; exact (center G).orderOf_dvd_natCard hz)
  have h : ∀ a, Commute z a := fun a => (mem_center_iff.mp hz a).symm
  refine ⟨x,y,z,h,orderOf_eq_prime e (fun he => hn (div_eq_one.mp he)),?_⟩
  rw [← (h _).eq]
  exact (div_mul_cancel _ _).symm
end GraphMatroidFrontier
