import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.PowerLists

def totalPower (k : ℕ) (l : List ℕ) : ℕ := (l.map (fun x => x^k)).sum

def represents (k s n : ℕ) : Prop := ∃ l : List ℕ, l.length ≤ s ∧ totalPower k l = n

def universal (k s : ℕ) : Prop := ∀ n, represents k s n

def eventual (k s : ℕ) : Prop := ∃ N, ∀ n ≥ N, represents k s n

def whole (k : ℕ) := 3^k / 2^k

def residue (k : ℕ) := 3^k % 2^k

def idealCount (k : ℕ) := 2^k + whole k - 2

theorem sumHead (a k : ℕ) (l : List ℕ) :
    totalPower k (a :: l) = a^k + totalPower k l := by simp [totalPower]

theorem divisionData {k : ℕ} (hk : 1 ≤ k) :
    0 < whole k ∧ 0 < residue k ∧ residue k < 2^k ∧
      2^k * whole k + residue k = 3^k := by
  have hp : 0 < 2^k := by positivity
  refine ⟨Nat.div_pos (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k) hp, ?_,
    Nat.mod_lt _ hp, Nat.div_add_mod _ _⟩
  by_contra! h
  have hd : 2^k ∣ (3:ℕ)^k := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
  have ho := (show Nat.Coprime 2 3 by decide).pow k k
  have hh : 2^k ∣ 1 := ho.gcd_eq_one ▸ (show 2^k ∣ Nat.gcd (2^k) (3^k) from
    Nat.dvd_gcd dvd_rfl hd)
  exact (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2)).ne
    (Nat.eq_one_of_dvd_one hh).symm

theorem twoCoins (k : ℕ) (l : List ℕ) (h : totalPower k l < 3^k) :
    ∃ t u : ℕ, t+u ≤ l.length ∧ totalPower k l = 2^k*t+u := by
  induction l with
  | nil => exact ⟨0,0,by simp,by simp [totalPower]⟩
  | cons a l ih =>
    rw [sumHead] at h ⊢
    obtain ⟨t,u,hu,he⟩ := ih (by omega)
    have ha : a < 3 := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn k
      omega
    rw [List.length_cons, he]
    interval_cases a
    · by_cases hz : k = 0
      · subst k; exact ⟨t,u+1,by omega,by norm_num; omega⟩
      · exact ⟨t,u,by omega,by simp [zero_pow hz]⟩
    · exact ⟨t,u+1,by omega,by rw [one_pow]; omega⟩
    · exact ⟨t+1,u,by omega,by ring⟩

theorem costOfOneLess {b q t u : ℕ} (hb : 1 < b) (hq : 0 < q)
    (he : b*q-1 = b*t+u) : b+q-2 ≤ t+u := by
  have hp : 0 < b*q := by positivity
  have ht : t < q := by
    by_contra! ha
    have := Nat.mul_le_mul_left b ha
    omega
  have h := Nat.mul_le_mul_right (q-1-t) hb.le
  have hd : q = (q-1-t)+t+1 := by omega
  have hc : b*q = b*(q-1-t)+b*t+b := by
    conv => lhs; rw [hd]
    ring
  omega

theorem idealWitness {k s : ℕ} (hk : 1 ≤ k)
    (h : represents k s (2^k * whole k - 1)) : idealCount k ≤ s := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨hq,hr,_,hd⟩ := divisionData hk
  obtain ⟨t,u,hc,hu⟩ := twoCoins k l (by omega)
  exact (costOfOneLess (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2))
    hq (he.symm.trans hu)).trans (hc.trans hl)

theorem idealLower {k s : ℕ} (hk : 1 ≤ k) (h : universal k s) :
    idealCount k ≤ s := idealWitness hk (h _)

theorem firstDegree : universal 1 1 ∧ ∀ s, universal 1 s → 1 ≤ s := by
  refine ⟨fun n => ⟨[n], by simp, by simp [totalPower]⟩, ?_⟩
  intro s h
  exact (show 1 = idealCount 1 by decide) ▸ idealLower (by decide : 1 ≤ 1) h

theorem sevenNeedsFour : ¬ represents 2 3 7 := by
  intro h
  exact (by decide : ¬ idealCount 2 ≤ 3) (idealWitness (by decide : 1 ≤ 2) h)

theorem firstNineCubes : ¬ represents 3 8 23 := by
  intro h
  exact (by decide : ¬ idealCount 3 ≤ 8) (idealWitness (by decide : 1 ≤ 3) h)

theorem nineteenFourth : ¬ represents 4 18 79 := by
  intro h
  exact (by decide : ¬ idealCount 4 ≤ 18) (idealWitness (by decide : 1 ≤ 4) h)

end EffectiveWaringAndMahler.PowerLists

#print axioms EffectiveWaringAndMahler.PowerLists.sumHead
#print axioms EffectiveWaringAndMahler.PowerLists.divisionData
#print axioms EffectiveWaringAndMahler.PowerLists.twoCoins
#print axioms EffectiveWaringAndMahler.PowerLists.costOfOneLess
#print axioms EffectiveWaringAndMahler.PowerLists.idealWitness
#print axioms EffectiveWaringAndMahler.PowerLists.idealLower
#print axioms EffectiveWaringAndMahler.PowerLists.firstDegree
#print axioms EffectiveWaringAndMahler.PowerLists.sevenNeedsFour
#print axioms EffectiveWaringAndMahler.PowerLists.firstNineCubes
#print axioms EffectiveWaringAndMahler.PowerLists.nineteenFourth
