import GraphMatroidCore.Torsion

namespace GraphMatroid
open AddAction Function

variable {G : Type*} [AddCommGroup G]

/-- Each of the prescribed translates of the graph of f is a permutation. -/
def Rainbow (S : Set (G →+ G)) (f : G → G) : Prop :=
  ∀ s ∈ S, Injective fun x => f x + s x

def Normal (S : Set (G →+ G)) := {f : G → G // f 0 = 0 ∧ Rainbow S f}

instance (S : Set (G →+ G)) [Finite G] : Finite (Normal S) :=
  inferInstanceAs (Finite {f : G → G // f 0 = 0 ∧ Rainbow S f})

variable (S : Set (G →+ G))

def translate (a : G) (f : Normal S) : Normal S :=
  ⟨fun x => f.val (x + a) - f.val a, by simp, by
    intro s hs x y h
    change f.val (x + a) - f.val a + s x = f.val (y + a) - f.val a + s y at h
    apply add_right_cancel (b := a)
    apply f.property.2 s hs
    dsimp
    rw [map_add, map_add]
    grind⟩

instance : AddAction G (Normal S) where
  vadd := translate S
  zero_vadd f := Subtype.ext (funext fun x => by
    change f.val (x + 0) - f.val 0 = _
    rw [add_zero, f.property.1, sub_zero])
  add_vadd a b f := Subtype.ext (funext fun x => by
    change f.val (x + (a + b)) - f.val (a + b) =
      f.val (x + a + b) - f.val b - (f.val (a + b) - f.val b)
    rw [add_assoc]
    abel)

theorem normalCount [Finite G] :
    Nat.card {f // Rainbow S f} = Nat.card G * Nat.card (Normal S) := by
  let E : {f // Rainbow S f} ≃ G × Normal S := {
    toFun f := (f.val 0, ⟨fun x => f.val x - f.val 0, sub_self _, by
      intro s hs x y h
      apply f.property s hs
      dsimp at *
      grind⟩)
    invFun t := ⟨fun x => t.2.val x + t.1, by
      intro s hs x y h
      apply t.2.property.2 s hs
      dsimp at *
      grind⟩
    left_inv f := Subtype.ext (funext fun _ => sub_add_cancel _ _)
    right_inv t := by
      apply Prod.ext
      · exact (congrArg (· + t.1) t.2.property.1).trans (zero_add _)
      · apply Subtype.ext
        funext x
        change t.2.val x + t.1 - (t.2.val 0 + t.1) = _
        rw [t.2.property.1, zero_add, add_sub_cancel_right] }
  rw [Nat.card_congr E, Nat.card_prod]

abbrev Periodic (p : ℕ) := {f : Normal S // torsion G p ≤ stabilizer G f}

theorem periodRule {p : ℕ} (f : Periodic S p) (x : G) (a : torsion G p) :
    f.val.val (x + a.val) = f.val.val x + f.val.val a.val := by
  have h : a.val +ᵥ f.val = f.val := f.property a.property
  exact sub_eq_iff_eq_add.mp (congrFun (congrArg Subtype.val h) x)

theorem mapsTorsion {p : ℕ} (g : G → G) (z : g 0 = 0)
    (h : ∀ (x : G) (a : torsion G p), g (x + a.val) = g x + g a.val)
    (a : torsion G p) : g a.val ∈ torsion G p := by
  have hh (n : ℕ) : g (n • a.val) = n • g a.val := by
    induction n with
    | zero => simp [z]
    | succ n ih => rw [succ_nsmul, h, ih, succ_nsmul]
  change p • g a.val = 0
  rw [← hh, show p • a.val = 0 from a.property, z]

abbrev Bucket (G : Type*) [AddCommGroup G] (p : ℕ) := G ⧸ torsion G p
abbrev Phase (G : Type*) [AddCommGroup G] (p : ℕ) :=
  {b : Bucket G p // b ≠ 0} → torsion G p

noncomputable def offset {p : ℕ} (w : Phase G p) (b : Bucket G p) : torsion G p :=
  open scoped Classical in if h : b = 0 then 0 else w ⟨b, h⟩

theorem cosetShift [Finite G] {p : ℕ} (g : G → G) (z : g 0 = 0)
    (i : Injective g) (h : ∀ (x : G) (a : torsion G p), g (x + a.val) = g x + g a.val)
    (w : Bucket G p → torsion G p) :
    Injective fun x => g x + (w x).val := by
  let t : torsion G p → torsion G p := fun a => ⟨g a.val, mapsTorsion g z h a⟩
  have it : Injective t := fun _ _ e => Subtype.ext (i (congrArg Subtype.val e))
  intro x y eq
  obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp it (w x - w y)
  have hv : g a.val = (w x).val - (w y).val := congrArg Subtype.val ha
  have hy : x + a.val = y := i (by rw [h, hv]; dsimp at eq; grind)
  have hx : (x : Bucket G p) = (y : Bucket G p) := by
    rw [← hy, QuotientAddGroup.eq_iff_sub_mem]
    simp
  dsimp at eq
  rw [hx] at eq
  exact i (add_right_cancel eq)

noncomputable def rotate [Finite G] {p : ℕ} (w : Phase G p) (f : Periodic S p) :
    Periodic S p := by
  let r : G → G := fun x => f.val.val x + (offset w x).val
  have z : r 0 = 0 := by simp [r, offset, f.val.property.1]
  have ok : Rainbow S r := by
    intro s hs
    have h := cosetShift (p := p) (fun x => f.val.val x + s x)
      (by simp [f.val.property.1]) (f.val.property.2 s hs)
      (fun x a => by rw [periodRule S f x a, map_add]; abel) (offset w)
    simpa only [r, add_right_comm (f.val.val _) _ (s _)] using h
  refine ⟨⟨r, z, ok⟩, ?_⟩
  intro a ha
  apply mem_stabilizer_iff.mpr
  apply Subtype.ext
  funext x
  change r (x + a) - r a = r x
  have hx : (↑(x + a) : Bucket G p) = ↑x := by
    rw [QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_left]
    exact ha
  have hz : (↑a : Bucket G p) = 0 := QuotientAddGroup.eq_zero_iff _ |>.mpr ha
  unfold r
  rw [periodRule S f x ⟨a, ha⟩, hx, hz]
  simp [offset]
  abel

section
variable [Finite G] {p : ℕ}

theorem phaseDivides (p : ℕ) :
    Nat.card (torsion G p) ^ (Nat.card (Bucket G p) - 1) ∣ Nat.card (Periodic S p) := by
  classical
  let _ : AddAction (Phase G p) (Periodic S p) := {
    vadd := rotate S
    zero_vadd := fun f => by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change f.val.val x + (offset (0 : Phase G p) x).val = f.val.val x
      simp [offset]
    add_vadd := fun a b f => by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change f.val.val x + (offset (a + b) x).val =
        f.val.val x + (offset b x).val + (offset a x).val
      by_cases hx : (↑x : Bucket G p) = 0
      · simp [offset, hx]
      · simp [offset, hx]; abel }
  have c : Nat.card (Phase G p) = Nat.card (torsion G p) ^ (Nat.card (Bucket G p) - 1) := by
    rw [Nat.card_fun, punctured]
  rw [← c]
  apply freeDivides (Phase G p) (Periodic S p)
  intro f w hw
  funext b
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective (torsion G p) b.val
  rw [QuotientAddGroup.mk'_apply] at hx
  have he : f.val.val x + (offset w x).val = f.val.val x :=
    congrArg (fun z : Periodic S p => z.val.val x) hw
  rw [hx] at he
  have hz := add_eq_left.mp he
  exact Subtype.ext (by simpa [offset, b.property] using hz)

theorem squareCount [IsAddCyclic G] {e : ℕ} (hp : p.Prime)
    (hg : Nat.card G = p ^ (e + 1)) (hsize : e + 1 < p ^ e) :
    Nat.card G ^ 2 ∣ Nat.card {f // Rainbow S f} := by
  have hT := torsionCard hp hg
  have hQ : Nat.card (Bucket G p) = p ^ e := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    change Nat.card (G ⧸ torsion G p) * p = _
    conv_lhs => rhs; rw [← hT]
    rw [← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, hg, pow_succ]
  rw [normalCount, sq]
  apply Nat.mul_dvd_mul_left
  rw [splitCount (Normal S) (fun f => torsion G p ≤ stabilizer G f)]
  apply dvd_add
  · have h := phaseDivides S p
    rw [hT, hQ] at h
    rw [hg]
    exact (Nat.pow_dvd_pow p (by omega : e + 1 ≤ p ^ e - 1)).trans h
  · exact outsideFixed _ (torsionMinimal hp hg)

theorem largeExponent (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) : e + 1 < p ^ e := by
  induction e, he using Nat.le_induction with
  | base => exact lt_of_lt_of_le (by decide : 2 + 1 < 2 ^ 2) (Nat.pow_le_pow_left hp.two_le _)
  | succ n _ ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p ^ n) hp.two_le
    omega

theorem cyclicSquare [IsAddCyclic G] {e : ℕ} (hp : p.Prime)
    (hg : Nat.card G = p ^ (e + 2)) (hn : Nat.card G ≠ 4) :
    Nat.card G ^ 2 ∣ Nat.card {f // Rainbow S f} := by
  apply squareCount S hp (e := e + 1) hg
  cases e with
  | zero =>
    have : p ≠ 2 := fun h => hn (by rw [hg, h]; decide)
    rw [zero_add, pow_one]
    have := hp.two_le
    omega
  | succ n => exact largeExponent hp (by omega)

omit [Finite G] in
theorem diagonalWitness (h : Odd (Nat.card G)) :
    Rainbow ({0, AddMonoidHom.id G} : Set (G →+ G)) id := by
  intro s hs x y he
  rcases hs with h0 | h1
  · subst s
    simpa using he
  · have hs' : s = AddMonoidHom.id G := h1
    subst s
    change x + x = y + y at he
    obtain ⟨m, hm⟩ := h
    have hc (z : G) : m • (z + z) + z = 0 := by
      rw [← two_nsmul, ← mul_nsmul, ← succ_nsmul, ← hm]
      exact card_nsmul_eq_zero'
    have hx := hc x
    rw [he] at hx
    exact add_left_cancel (hx.trans (hc y).symm)

end
end GraphMatroid
