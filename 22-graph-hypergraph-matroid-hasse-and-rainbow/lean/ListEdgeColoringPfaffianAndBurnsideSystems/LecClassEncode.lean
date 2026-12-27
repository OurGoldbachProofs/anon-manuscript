import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Layers

variable {p : ℕ} (σ : FixedZero p) (d t : F p) (f : Starter p)

theorem inside_comm (x y : F p) : inside t f x y = inside t f y x := by
  by_cases h : x = y
  · rw [h]
  rw [inside, inside, ite_eq_right (Ne.symm h), ite_eq_right h,
    ← neg_sub y x, f.property.2]
  congr 1
  abel

theorem inside_shift (a x y : F p) :
    inside t f (a + x) (a + y) = shift a 0 (inside t f x y) := by
  simp only [inside, add_right_inj, add_sub_add_left_eq_sub]
  split
  · simp
  rw [shift_l]
  congr 1
  abel

theorem cross_shift (a x y : F p) :
    cross σ d t (a + x) (a + y) = shift a 0 (cross σ d t x y) := by
  simp only [cross, add_sub_add_left_eq_sub]
  split <;> simp [add_assoc]

theorem data_diag (D : Data p) (i : V p) : dataRow D i i = .inr 0 := by
  cases i <;> simp [dataRow, left_l, right_r, inside]

theorem data_flip (D : Data p) (i j : V p) : dataRow D i j = dataRow D j i := by
  cases i <;> cases j <;> simp only [dataRow, left_l, left_r, right_l, right_r]
  · exact inside_comm _ _ _ _
  exact inside_comm _ _ _ _

theorem data_stable (D : Data p) (a : F p) (i j : V p) :
    dataRow D (shift a a i) (shift a a j) = shift a 0 (dataRow D i j) := by
  cases i <;> cases j <;>
    simp only [dataRow, shift_l, shift_r, left_l, left_r, right_l, right_r,
      inside_shift, cross_shift]

def encode (D : Data p) : SymmetricBoard p :=
  ⟨⟨dataRow D, data_diag D, data_flip D⟩, data_stable D⟩

theorem row_encode (D : Data p) (i : V p) : row (encode D).val i = dataRow D i := rfl

theorem extract_d_t {σ' : FixedZero p} {d' t' : F p}
    (h : ∀ y, cross σ d t 0 y = cross σ' d' t' 0 y) : d = d' ∧ t = t' := by
  have hd := h d
  simp [cross] at hd
  split at hd
  · rename_i he
    exact ⟨sub_eq_zero.mp he, Sum.inl.inj hd⟩
  contradiction

theorem extract_fixed {σ' : FixedZero p}
    (h : ∀ y, cross σ d t 0 y = cross σ' d t 0 y) : σ = σ' := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  by_cases hz : z = 0
  · rw [hz, σ.property, σ'.property]
  simpa [cross, hz] using h (z + d)

theorem extract_starter {g : Starter p}
    (h : ∀ y, inside t f 0 y = inside t g 0 y) : f = g := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  by_cases hz : z = 0
  · rw [hz, f.property.1, g.property.1]
  simpa [inside, hz] using h z

theorem encode_injective : Function.Injective (encode (p := p)) := by
  rintro ⟨σ, d, t, f, g⟩ ⟨σ', d', t', f', g'⟩ h
  have hc (i j : V p) := congrArg (fun c : SymmetricBoard p => row c.val i j) h
  have he (y : F p) : cross σ d t 0 y = cross σ' d' t' 0 y := by
    simpa only [row_encode, dataRow, left_r] using hc (.inl 0) (.inr y)
  obtain ⟨rfl, rfl⟩ := extract_d_t _ _ _ he
  obtain rfl := extract_fixed _ _ _ he
  have hf : f = f' := by
    apply extract_starter t
    intro y
    simpa only [row_encode, dataRow, left_l] using hc (.inl 0) (.inl y)
  have hg : g = g' := by
    apply extract_starter (-d + t)
    intro y
    simpa only [row_encode, dataRow, right_r] using hc (.inr 0) (.inr y)
  rw [hf, hg]

end Lec.Layers
