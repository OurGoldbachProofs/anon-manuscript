import NumberFieldTwoTorsionV3.MultiPrime
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV3.EvenClassMultiPrime
open MultiPrime

/-- The greatest of the three directional dimensions. -/
def width (v : Fin 3 → ℕ) := max (v 0) (max (v 1) (v 2))

def cost (s b j : ℕ) := max ((s - j) / 2) (b - j)

theorem width_le (v : Fin 3 → ℕ) (m : ℕ) :
    width v ≤ m ↔ ∀ i, v i ≤ m := by
  simp only [width, max_le_iff]
  constructor
  · intro h i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> omega
  · exact fun h => ⟨h 0,h 1,h 2⟩

/-- When a direction is tight after the proposed drop, every other direction is small. -/
theorem dominant {s j a b : ℕ} (sum : a+b ≤ s) (tight : cost s a j + j = a)
    (parity : (s-j)%2 = 0) (lo : j ≤ s) :
    b ≤ a ∧ (a = b → s = 2*a ∧ j = 0) := by
  unfold cost at tight
  omega

variable {X : Type} (move : X → X → Prop) (s b c : X → ℕ)

/-- Lower bounds apply to every path, including paths with rank-zero insertions. -/
theorem obstruction
    (size : ∀ x y, move x y → s x ≤ s y + 2)
    (line : ∀ x y, move x y → b x ≤ b y + 1)
    (wide : ∀ x y, move x y → c x ≤ c y + 1)
    (copies : ∀ x, 2*c x ≤ s x)
    (vertical : ∀ x, b x ≤ s x) {x y : X} {k : ℕ} (w : Walk move x y k) :
    s x ≤ s y + 2*k ∧ b x ≤ s y + k ∧ 2*(c x - k) ≤ s y ∧
      cost (s x) (b x) (s y) ≤ k := by
  induction w with
  | start x =>
    have := copies x
    have := vertical x
    unfold cost
    omega
  | @step x z y k h _ ih =>
    have := size x z h
    have := line x z h
    have := wide x z h
    unfold cost
    omega

/-- Inserting a prime either drops two, or leaves a previously collinear
kernel with a surviving old line and a new vector outside that line. -/
inductive Pivot (s b s' b' j : ℕ) : Prop
  | cut : s'+2 = s → b' ≤ max (b-1) ((s-j)/2+j-1) → Pivot s b s' b' j
  | escape : b = s → s' = s → b' < s → Pivot s b s' b' j

theorem decrease {s b u v j : ℕ} (h : Pivot s b u v j) (hj : j+2 ≤ s)
    (par : (s-j)%2 = 0) :
    cost u v j < cost s b j ∧ j ≤ u ∧ (u-j)%2 = 0 := by
  cases h <;> unfold cost <;> omega

theorem sharp (j : ℕ)
    (pivot : ∀ x, j+2 ≤ s x → (s x-j)%2 = 0 →
      ∃ z, move x z ∧ Pivot (s x) (b x) (s z) (b z) j)
    (x : X) (lo : j ≤ s x) (par : (s x-j)%2 = 0) :
    ∃ y k, s y = j ∧ k ≤ cost (s x) (b x) j ∧ Walk move x y k := by
  suffices ∀ n, ∀ z, cost (s z) (b z) j = n → j ≤ s z → (s z-j)%2 = 0 →
      ∃ y k, s y = j ∧ k ≤ n ∧ Walk move z y k from this _ x rfl lo par
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hl hp
    by_cases he : s z = j
    · exact ⟨z,0,he,Nat.zero_le _,.start z⟩
    obtain ⟨u,h,p⟩ := pivot z (by omega) hp
    obtain ⟨hd,hu,hp'⟩ := decrease p (by omega) hp
    obtain ⟨y,k,hy,hk,w⟩ := ih _ (hd.trans_eq hz) u rfl hu hp'
    exact ⟨y,k+1,hy,by omega,.step h w⟩

/-- The class kernel is removed at the maximum possible speed. -/
theorem wide_stage (s b c k : ℕ) (hk : k ≤ c) (copies : 2*c ≤ s)
    (each : b + c ≤ s) (line : c ≤ b) (j : ℕ) (hj : j ≤ 1) (par : (s-j)%2 = 0) :
    cost s b j = k + cost (s - 2*k) (b-k) j := by
  unfold cost
  omega

theorem threshold_two {s b : ℕ} (hs : s = 2) (hb : b < s) :
    1 + cost s b 0 = 2 := by unfold cost; omega

/-- The least length to hit the selected parity-compatible level,
with the normalizing factor included. -/
theorem first_hit (j : ℕ)
    (size : ∀ x y, move x y → s x ≤ s y + 2)
    (line : ∀ x y, move x y → b x ≤ b y + 1)
    (wide : ∀ x y, move x y → c x ≤ c y + 1)
    (copies : ∀ x, 2*c x ≤ s x)
    (vertical : ∀ x, b x ≤ s x)
    (pivot : ∀ x, j+2 ≤ s x → (s x-j)%2 = 0 →
      ∃ z, move x z ∧ Pivot (s x) (b x) (s z) (b z) j)
    (x : X) (lo : j ≤ s x) (par : (s x-j)%2 = 0) :
    (∃ y, s y = j ∧ Walk move x y (cost (s x) (b x) j)) ∧
    ∀ y k, s y = j → Walk move x y k → 1 + cost (s x) (b x) j ≤ 1 + k := by
  have lower : ∀ y k, s y = j → Walk move x y k → cost (s x) (b x) j ≤ k := by
    intro y k he w
    rw [← he]
    exact (obstruction move s b c size line wide copies vertical w).2.2.2
  obtain ⟨y,k,hy,hk,w⟩ := sharp move s b j pivot x lo par
  have e := Nat.le_antisymm hk (lower y k hy w)
  exact ⟨⟨y, hy, e ▸ w⟩,fun u l h v => Nat.add_le_add_left (lower u l h v) 1⟩

/-- The localization kernel contributes two copies to the total dimension,
and contributes one copy to each directional dimension. -/
theorem add_class_kernel (total image defect copies baseDim localDim : ℕ)
    (kernel : total = image + 2*copies)
    (imageParity : (image + baseDim) % 2 = localDim % 2)
    (bound : localDim ≤ image + baseDim) (eff : defect + baseDim = localDim) :
    2*copies + defect ≤ total ∧ total % 2 = defect % 2 := by omega

/-- At a fixed factor budget, the three capacity inequalities suffice for
any admissible target with the correct parity. -/
theorem fixed_length (j k : ℕ)
    (size : ∀ x y, move x y → s x ≤ s y + 2)
    (line : ∀ x y, move x y → b x ≤ b y + 1)
    (wide : ∀ x y, move x y → c x ≤ c y + 1)
    (copies : ∀ x, 2*c x ≤ s x)
    (vertical : ∀ x, b x ≤ s x)
    (padding : ∀ x, s x = j → ∃ y, move x y ∧ s y = j)
    (pivot : ∀ x, j+2 ≤ s x → (s x-j)%2 = 0 →
      ∃ z, move x z ∧ Pivot (s x) (b x) (s z) (b z) j)
    (x : X) (lo : j ≤ s x) (par : (s x-j)%2 = 0) :
    (∃ y, s y = j ∧ Walk move x y k) ↔
      s x ≤ j + 2*k ∧ b x ≤ j+k ∧ 2*(c x - k) ≤ j := by
  constructor
  · rintro ⟨y,hy,w⟩
    obtain ⟨h₁,h₂,h₃,_⟩ := obstruction move s b c size line wide copies vertical w
    exact hy ▸ And.intro h₁ (And.intro h₂ h₃)
  · rintro ⟨h₁,h₂,_⟩
    have cap : cost (s x) (b x) j ≤ k := by unfold cost; omega
    obtain ⟨⟨y,hy,w⟩,_⟩ := first_hit move s b c j size line wide copies vertical pivot x lo par
    have extend : ∀ (u v : X) (n a : ℕ), Walk move u v n → s v = j →
        ∃ z, s z = j ∧ Walk move u z (n+a) := by
      intro u v n a path
      induction path with
      | start t =>
        intro ht
        rw [Nat.zero_add]
        induction a generalizing t with
        | zero => exact ⟨t,ht,.start t⟩
        | succ a ih =>
          obtain ⟨v,hv,eq⟩ := padding t ht
          obtain ⟨z,hz,p⟩ := ih v eq
          exact ⟨z,hz,.step hv p⟩
      | step h _ ih =>
        intro ht
        obtain ⟨z,hz,p⟩ := ih ht
        rw [Nat.succ_add]
        exact ⟨z,hz,.step h p⟩
    have out := extend x y _ (k - cost (s x) (b x) j) w hy
    rw [Nat.add_sub_of_le cap] at out
    exact out

end NumberFieldTwoTorsionV3.EvenClassMultiPrime
