import SerreConjectureIITrialityAndExceptional.SctChamberWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

variable (F : Frame)

theorem connected (s : List (Fin 8)) (i : Fin 8) (L T : List Vec)
    (hl : ∀ x ∈ L, Reach F s i x) (hc : cover (candidates F s i) L T = true) :
    ∀ y ∈ candidates F s i, Reach F s i y := by
  have extend (M : List Vec) (hm : ∀ x ∈ M, Reach F s i x)
      (a : Vec) (ha : a ∈ candidates F s i) (h : linked M a = true) : Reach F s i a := by
    obtain ⟨x,hx,e⟩ := List.any_eq_true.mp h
    exact advance F (hm x hx) ha (beq_iff_eq.mp e)
  induction T generalizing L with
  | nil =>
    rw [cover,List.all_eq_true] at hc
    intro y hy
    have v := hc y hy
    rw [Bool.or_eq_true] at v
    rcases v with h|h
    · exact extend L hl y hy h
    · exact hl y (of_decide_eq_true h)
  | cons a T ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply ih (a::L) _ hc.2
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact extend L hl _ hc.1.1 hc.1.2
    · exact hl x h

theorem orbitSize (s : List (Fin 8)) (i : Fin 8) (T : List Vec)
    (hc : cover (candidates F s i) [F.v i] T = true) :
    Nat.card (stabilizer F s) = (candidates F s i).length * Nat.card (stabilizer F (i::s)) := by
  let C := (candidates F s i).toFinset
  have real (y : ↥C) : Reach F s i y.val := by
    apply connected F s i [F.v i] T _ hc _ (List.mem_toFinset.mp y.property)
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨1,(stabilizer F s).one_mem,rfl⟩
  choose r hr eq using real
  let f : ↥C × stabilizer F (i::s) → stabilizer F s :=
    fun u => ⟨r u.1 * u.2.val,(stabilizer F s).mul_mem (hr _) ⟨u.2.property.1,
      fun j hj => u.2.property.2 j (List.mem_cons_of_mem _ hj)⟩⟩
  have e (y : ↥C) (g : stabilizer F (i::s)) : ((f (y,g)).val (base F i)).val = y.val := by
    change ((r y * g.val) (base F i)).val = _
    rw [Equiv.Perm.mul_apply,g.property.2 i List.mem_cons_self,eq]
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨y,g⟩ ⟨z,h⟩ p
      have a : y = z := Subtype.ext (by rw [← e y g,p,e])
      subst z
      have b : r y * g.val = r y * h.val := congrArg Subtype.val p
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel b))
    · intro g
      let y : ↥C := ⟨_,List.mem_toFinset.mpr (necessary F g.property i)⟩
      have h : (r y)⁻¹ * g.val ∈ stabilizer F (i::s) := by
        have k := (stabilizer F s).mul_mem ((stabilizer F s).inv_mem (hr y)) g.property
        refine ⟨k.1,fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl|l
        · rw [Equiv.Perm.mul_apply]
          apply (r y).symm_apply_eq.mpr
          exact Subtype.ext (eq y).symm
        exact k.2 j l
      exact ⟨(y,⟨_,h⟩),Subtype.ext (mul_inv_cancel_left (r y) g.val)⟩
  have nd : roots.Nodup := by
    rw [roots, List.nodup_append]
    refine ⟨unique _ _ _ _,unique _ _ _ _,?_⟩
    rintro x hx y hy rfl
    have a := ((mem_enum _ _ _ _ (by decide) x).mp hx).1 0
    have b := ((mem_enum _ _ _ _ (by decide) x).mp hy).1 0
    simp at a b
    omega
  have ct : Nat.card ↥C = (candidates F s i).length := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact List.toFinset_card_of_nodup (nd.filter _)
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,ct]


theorem step (F : Frame) (s : List (Fin 8)) (i : Fin 8) (T : List Vec) (n : ℕ)
    (h : (cover (candidates F s i) [F.v i] T && ((candidates F s i).length == n)) = true) :
    Nat.card (stabilizer F s) = n * Nat.card (stabilizer F (i::s)) := by
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [orbitSize F s i T h.1, h.2]

theorem start (F : Frame) : regularGroup F.w F.m = stabilizer F [] := by
  ext g
  exact ⟨fun e => ⟨e, by simp⟩, fun e => e.1⟩

end SerreConjectureIITrialityAndExceptional.E8
