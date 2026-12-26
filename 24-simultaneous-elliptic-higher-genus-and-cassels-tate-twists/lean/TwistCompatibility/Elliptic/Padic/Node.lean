import TwistCompatibility.Elliptic.Padic.Depth

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

variable {h k x : ℚ_[p]} {a b c : Class}

structure Node (h k : ℚ_[p]) : Prop where
  left : h ≠ 0
  small : ‖h‖ < 1
  right : ‖k‖ = 1

theorem Node.distinct (s : Node h k) : Distinct h k :=
  ⟨s.left,nonzero_norm s.right,ne_norm (s.small.trans_eq s.right.symm)⟩

def Allowed (d t : 𝔽) (a b : Class) : Prop :=
  (a = b ∧ (a.1 = 0 ∨ t = 0)) ∨ (a.1 = d ∧ b = a+(0,t))

theorem node_upper (hp : p ≠ 2) (s : Node h k) {t : 𝔽} (hc : cl (-k) = (0,t))
    (m : Hit h k a b c) : Allowed (cl h).1 t a b := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,m⟩
  · exact Or.inl ⟨rfl,Or.inl rfl⟩
  rcases lt_trichotomy ‖x‖ 1 with hx|hx|hx
  · have hh := hx.trans_eq s.right.symm
    have he := (m.2.2.2 (ne_norm hh)).trans ((small_left hp hh).trans hc)
    have hb := (second_eq m.1).trans (congrArg (a+·) he)
    by_cases hn : a = b
    · have hu : (0,t) = (0 : Class) := by
        apply add_left_cancel (a := a)
        rw [← hb,add_zero,hn]
      exact Or.inl ⟨hn,Or.inr (congrArg Prod.snd hu)⟩
    refine Or.inr ⟨?_,hb⟩
    rcases pair_depth hp s.left m.2.1 m.2.2.1 hn with ha|hv|hw
    · rw [ha]
    · have eq : b.1 = a.1 := by rw [hb,Prod.fst_add,add_zero]
      rw [← eq,hv,parity_same (norm_neg h)]
    exact hw.1
  · have hh := s.small.trans_eq hx.symm
    rw [m.2.1 (nonzero_norm hx),m.2.2.1 (ne_norm hh).symm,dominates hp hh]
    exact Or.inl ⟨rfl,Or.inl (parity_zero hx)⟩
  · have he := outside hp (s.small.trans hx) (s.right.trans_lt hx) m
    exact Or.inl ⟨he.1.trans he.2.1.symm,Or.inl (by rw [he.1]; rfl)⟩

theorem diagonal_unit (hp : p ≠ 2) (s : Node h k) : Hit h k (0,1) (0,1) 0 := by
  let u : ℤ_[p] := ⟨k,s.right.le⟩
  have hn := residue_ne (a := u) s.right
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  obtain ⟨z,hz⟩ := nonsquare_translate ha hn
  let x : ℤ_[p] := u + (z.val : ℤ_[p])^2
  have he : PadicInt.toZMod x = PadicInt.toZMod u + z^2 := by simp [x]
  have ht : ¬ IsSquare (PadicInt.toZMod x) := he ▸ hz
  have hu := nz_of_ns ht
  have hx : cl (x : ℚ_[p]) = (0,1) := by rw [cl_unit hu,bit_one ht]
  refine Or.inr ⟨x,by rw [twice,add_zero],fun _ => hx.symm,?_,?_⟩
  · intro _
    rw [dominates hp (s.small.trans_eq (unit_norm hu).symm),hx]
  intro hne
  apply Eq.symm
  apply cl_square (sub_ne_zero.mpr hne)
  change IsSquare (((u + (z.val : ℤ_[p])^2 : ℤ_[p]) : ℚ_[p]) - (u : ℚ_[p]))
  rw [PadicInt.coe_add,add_sub_cancel_left,PadicInt.coe_pow]
  exact IsSquare.sq _

theorem diagonal_prime (hp : p ≠ 2) (s : Node h k)
    (hd : (cl h).1 = 0) (hk : cl (-k) = 0) : Hit h k (1,0) (1,0) 0 := by
  have hl := depth_gap s.left s.small hd
  have hr : ‖(p : ℚ_[p])‖ < ‖k‖ := Padic.norm_p_lt_one.trans_eq s.right.symm
  refine Or.inr ⟨p,by rw [twice,add_zero],fun _ => cl_prime.symm,?_,?_⟩
  · intro _
    rw [dominates hp hl,cl_prime]
  · intro _
    rw [small_left hp hr,hk]

theorem toggle (hp : p ≠ 2) (s : Node h k) (m : Hit h k a b c) {w : Class}
    (hv : w.1 = a.1) : Hit h k w (w+c) c := by
  have ha : w = a ∨ w = a + (0,1) := by
    clear m
    revert a w
    decide +kernel
  have hm := second_eq (trace_zero m)
  rcases ha with rfl|rfl
  · rwa [← hm]
  have hh := add_hit hp s.distinct m (diagonal_unit hp s)
  rwa [add_zero,hm,add_right_comm a c] at hh

theorem node_image (hp : p ≠ 2) (s : Node h k) {t : 𝔽} (hc : cl (-k) = (0,t)) :
    Hit h k a b c ↔ a+b+c = 0 ∧ Allowed (cl h).1 t a b := by
  refine ⟨fun m => ⟨trace_zero m,node_upper hp s hc m⟩,?_⟩
  have hu := root_left h k
  rw [small_left hp (s.small.trans_eq s.right.symm),hc] at hu
  rintro ⟨ht,⟨rfl,ha|rfl⟩|⟨ha,hb⟩⟩
  · rw [last_eq ht,twice]
    simpa only [add_zero] using toggle hp s (zero_hit h k) ha
  · rw [last_eq ht,twice]
    by_cases hd : (cl h).1 = 0
    · by_cases he : a.1 = 0
      · simpa only [add_zero] using toggle hp s (zero_hit h k) he
      have ho : a.1 = 1 := by revert he; generalize a.1 = u; revert u; decide +kernel
      simpa only [add_zero] using toggle hp s (diagonal_prime hp s hd hc) ho
    by_cases he : a.1 = 0
    · simpa only [add_zero] using toggle hp s (zero_hit h k) he
    have ho : a.1 = (cl h).1 := by
      revert hd he
      generalize a.1 = u
      generalize (cl h).1 = v
      revert u v
      decide +kernel
    have ht' := toggle hp s hu ho
    rw [show ((0,0) : Class) = 0 by rfl,add_zero] at ht'
    exact ht'
  · rw [last_eq ht,hb,← add_assoc,twice,zero_add]
    exact toggle hp s hu ha

end TwistCompatibility.Elliptic.Odd
