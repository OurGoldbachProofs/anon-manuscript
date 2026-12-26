import GraphMatroidUltimateCore.RankFamily

namespace GraphMatroidUltimate
open GraphMatroidApex Function Subgroup
noncomputable section

variable {G Q : Type*} [CommGroup G] [CommGroup Q] {p : ℕ}

theorem rankAffineExpansion (g : Equiv.Perm G) (L : G →* G) (a : G)
    (e : ∀ x, g x = x * L x * a)
    (x : G) (m : ℕ) (w : G) (hw : w = (L x * a)^m) (hd : L (L w) = 1)
    (n : ℕ) : ((g^n) x / x)^m = w^n * L w ^ (n.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r (y : G) : (g y / x)^m = (y/x)^m * L ((y/x)^m) * w := by
      rw [e,map_pow,← mul_pow,hw,← mul_pow,map_div]
      congr 1
      simp only [div_eq_mul_inv]
      simp [mul_comm,mul_left_comm,mul_assoc]
    rw [pow_succ' g,Equiv.Perm.mul_apply,r,ih,map_mul,map_pow,map_pow,hd,one_pow,mul_one,
      Nat.choose_succ_succ,Nat.choose_one_right,pow_add (L w),pow_succ w n]
    ac_rfl

variable [Fact p.Prime] {C : Cover p G Q} {H : Subgroup G} (t : RankTower C H)
include t in
theorem rankDisplacement (hp : 3 ≤ p) (g : Equiv.Perm G) (hg : g^p = 1)
    (l : Q →* H) (a : H) (e : ∀ x, g x = x * (l (C.π x) : G) * a.val)
    (x : G) : C.π ((l (C.π x) : G) * a.val) = 1 := by
  let L := H.subtype.comp (l.comp C.π)
  let d := L x * a.val
  have sub (m : ℕ) : d^m ∈ H := pow_mem (H.mul_mem (l _).property a.property) m
  have kill (w : G) (h : C.π w = 1) : L w = 1 := by simp [L,h]
  have step (m : ℕ) (he : C.π ((d^m)^p) = 1) : C.π (d^m) = 1 := by
    have hpw : L (d^m)^p = 1 := by rw [← map_pow,kill _ he]
    have hd : L (L (d^m)) = 1 := kill _ (t.small _ (l _).property hpw)
    have a' := rankAffineExpansion g L a.val e x m (d^m) rfl hd p
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide : 2 ≠ 0) hp
    rw [hg,Equiv.Perm.one_apply,div_self',one_pow,hk,pow_mul,hpw,one_pow,mul_one] at a'
    exact t.small _ (sub m) a'.symm
  obtain ⟨n,hn⟩ := t.power d
  change C.π d = 1
  have recu (k : ℕ) (h : C.π (d^(p^k)) = 1) : C.π d = 1 := by
    induction k with
    | zero => simpa using h
    | succ k ik =>
      rw [pow_succ,pow_mul] at h
      exact ik (step _ h)
  exact recu n (by rw [hn,map_one])

end
end GraphMatroidUltimate
