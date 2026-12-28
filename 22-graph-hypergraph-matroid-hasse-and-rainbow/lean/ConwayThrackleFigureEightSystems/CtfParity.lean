import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ConwayThrackleFigureEightSystems

abbrev BW := Nat × Nat

def switchOdd (e f : BW) : Bool :=
  (decide (e.1 < f.1) ^^ decide (f.1 < e.1)) ^^ decide (e.2 = f.2)

def independentBit (e f : BW) : Bool :=
  decide (e.1 ≠ f.1 ∧ e.2 ≠ f.2)

theorem switch_matrix (e f : BW) (ne : e ≠ f) :
    switchOdd e f = independentBit e f := by
  rcases e with ⟨x,y⟩
  rcases f with ⟨u,v⟩
  simp only [switchOdd, independentBit, ne_eq]
  by_cases h : x < u
  · have hu : ¬u < x := by omega
    simp [h, hu, Nat.ne_of_lt h]
  by_cases g : u < x
  · simp [h, g, (Nat.ne_of_lt g).symm]
  have eq : x = u := by omega
  have d : y ≠ v := fun he => ne (Prod.ext eq he)
  simp [eq, d]

def lobe (p off : Nat) (e : Fin (2 * p)) : BW :=
  let i := e.val / 2
  let j := if e.val % 2 = 0 then i else if i + 1 = p then 0 else i + 1
  (if j = 0 then 0 else off + j, off + i)

theorem lobe_injective (p off : Nat) (bound : 2 ≤ p) :
    Function.Injective (lobe p off) := by
  intro i j e
  simp only [lobe, Prod.mk.injEq] at e
  apply Fin.ext
  split_ifs at e <;> try omega
  all_goals grind

def wedge (a b : Nat) : Fin (2 * a) ⊕ Fin (2 * b) → BW :=
  Sum.elim (lobe a 0) (lobe b a)

theorem wedge_injective (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Function.Injective (wedge a b) := by
  intro x y h
  cases x <;> cases y
  · exact congrArg Sum.inl (lobe_injective a 0 ha h)
  · have := congrArg Prod.snd h
    simp only [wedge, Sum.elim_inl, Sum.elim_inr, lobe] at this
    omega
  · have := congrArg Prod.snd h
    simp only [wedge, Sum.elim_inl, Sum.elim_inr, lobe] at this
    omega
  · exact congrArg Sum.inr (lobe_injective b a hb h)

theorem even_wedge_switches (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (x y : Fin (2 * a) ⊕ Fin (2 * b)) (ne : x ≠ y) :
    switchOdd (wedge a b x) (wedge a b y) = independentBit (wedge a b x) (wedge a b y) :=
  switch_matrix _ _ (fun he => ne (wedge_injective a b ha hb he))

theorem square_switches (x y : Fin 4) (ne : x ≠ y) :
    switchOdd (lobe 2 0 x) (lobe 2 0 y) = independentBit (lobe 2 0 x) (lobe 2 0 y) :=
  switch_matrix _ _ (fun he => ne (lobe_injective 2 0 (by decide) he))

abbrev Bits (r : Nat) := Fin r → Bool

def sumBits {r : Nat} (x y : Bits r) : Bits r := fun i => x i ^^ y i

structure SectorData (r f : Nat) where
  oddSize : Bits r → Bool
  obstruction : Bits r → Bits r → Bool
  boundary : Bits (f - 1) → Bits r
  linear : ∀ x y, oddSize (sumBits x y) = (oddSize x ^^ oddSize y)
  pairing : ∀ x y, obstruction x y = (oddSize x && oddSize y)
  integrate : ∀ x, (∀ y, obstruction x y = false) → ∃ c, boundary c = x

theorem binary_rank {r f : Nat} (m : Bits r → Bits f) (h : Function.Injective m) :
    r ≤ f := by
  have k := Fintype.card_le_of_injective m h
  simp only [Bits, Fintype.card_pi_const, Fintype.card_bool] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp k

theorem sector_rank {r f : Nat} (S : SectorData r f) (hf : 0 < f) : r ≤ f := by
  classical
  by_cases h : ∃ u, S.oddSize u = true
  · obtain ⟨u,hu⟩ := h
    let norm : Bits r → Bits r := fun x => if S.oddSize x then sumBits x u else x
    have lift : ∀ x, ∃ c, S.boundary c = norm x := by
      intro x
      apply S.integrate
      intro y
      rw [S.pairing]
      unfold norm
      cases hx : S.oddSize x <;> simp [S.linear, hu, hx]
    choose code recov using lift
    let m : Bits r → Bool × Bits (f - 1) := fun x => (S.oddSize x, code x)
    have inj : Function.Injective m := by
      intro x y hxy
      obtain ⟨a,b⟩ := Prod.mk.inj hxy
      have hnorm : norm x = norm y := (recov x).symm.trans
        ((congrArg S.boundary b).trans (recov y))
      unfold norm at hnorm
      rw [a] at hnorm
      split at hnorm
      · funext i
        have he := congrFun hnorm i
        simp only [sumBits] at he
        exact Bool.xor_left_inj.mp he
      · exact hnorm
    have k := Fintype.card_le_of_injective m inj
    simp only [Bits, Fintype.card_pi_const, Fintype.card_prod, Fintype.card_bool] at k
    rw [Nat.mul_comm, ← Nat.pow_succ, show (f - 1).succ = f by omega] at k
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp k
  · have lift : ∀ x, ∃ c, S.boundary c = x := by
      intro x
      apply S.integrate
      intro y
      have hx : S.oddSize x ≠ true := fun he => h ⟨x, he⟩
      simp [S.pairing, Bool.eq_false_iff.mpr hx]
    choose code recov using lift
    have inj : Function.Injective code := Function.LeftInverse.injective recov
    have := binary_rank code inj
    omega

theorem generalized_bound {n m f r : Nat} (S : SectorData r f)
    (hf : 0 < f) (tree : n + r = m + 1) (lengths : 4 * f ≤ 2 * m) :
    m + 2 ≤ 2 * n := by
  have := sector_rank S hf
  omega

end ConwayThrackleFigureEightSystems
