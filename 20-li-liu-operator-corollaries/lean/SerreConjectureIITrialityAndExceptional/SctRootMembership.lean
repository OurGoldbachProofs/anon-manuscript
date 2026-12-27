import SerreConjectureIITrialityAndExceptional.SctRootEnumeration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def valid {n : ℕ} (p : Bool) (e s : ℤ) (x : Point n) : Prop :=
  (∀ i, x i % 2 = (if p then 1 else 0)) ∧ (∑ i, x i * x i) = e ∧ (s + ∑ i, x i) % 4 = 0

theorem mem_enum (p : Bool) (n : ℕ) (e s : ℤ) (he : e ≤ 8) (x : Point n) :
    x ∈ enum p n e s ↔ valid p e s x := by
  induction n generalizing e s with
  | zero =>
    have hx : x = 0 := Subsingleton.elim _ _
    rw [enum,hx]
    simp [valid, eq_comm]
  | succ n ih =>
    rw [enum, List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,h⟩
      split at h
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        obtain ⟨hp,hq,hs⟩ := (ih _ _ (by nlinarith [sq_nonneg a]) y).mp hy
        refine ⟨?_,?_,?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · cases p <;> simp [letters] at ha <;> simp [cons] <;> omega
          · simpa [cons] using hp j
        · simp [Fin.sum_univ_succ, cons, hq]
        · simpa [Fin.sum_univ_succ,cons,add_assoc] using hs
      · contradiction
    · rintro ⟨hp,hq,hs⟩
      rw [Fin.sum_univ_succ] at hq hs
      have pos : 0 ≤ ∑ i : Fin n, x i.succ * x i.succ :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      have bound : -2 ≤ x 0 ∧ x 0 ≤ 2 := by
        constructor <;> by_contra! h <;> nlinarith
      refine ⟨x 0,?_,?_⟩
      · have h0 := hp 0
        cases p <;> simp [letters] at h0 ⊢ <;> omega
      simp only [show x 0 * x 0 ≤ e by omega, ↓reduceIte]
      refine List.mem_map.mpr ⟨Fin.tail x,(ih _ _ (by nlinarith [sq_nonneg (x 0)]) _).mpr ?_,
        Fin.cons_self_tail x⟩
      exact ⟨fun j => hp j.succ, by simp only [Fin.tail]; omega,
        by simpa only [Fin.tail, add_assoc] using hs⟩

def IsRoot (x : Point 8) : Prop := valid false 8 0 x ∨ valid true 8 0 x

theorem membership (x : Point 8) : x ∈ roots ↔ IsRoot x := by
  rw [roots,List.mem_append,mem_enum _ _ _ _ (by decide),mem_enum _ _ _ _ (by decide)]
  rfl

end SerreConjectureIITrialityAndExceptional.E8
