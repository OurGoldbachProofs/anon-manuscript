module

public import CharTwoPadicLittlewoodNumberWalls.PlwSquare
public import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw.Binary

/-- The rightmost letters are fixed and n arbitrary letters precede them. -/
def Cover (n : ℕ) (v : List (ZMod 2)) : Prop :=
  ∀ S : ℕ → ZMod 2, (∀ i < v.length, S (n+i) = v[i]?.getD 0) →
    ∃ s d : ℕ, s + 2*d + 2 ≤ n + v.length ∧ Bad (fun i => S (s+i)) d 2

theorem fork {n : ℕ} {v : List (ZMod 2)} (h0 : Cover n (0::v)) (h1 : Cover n (1::v)) :
    Cover (n+1) v := by
  intro S h
  have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hm : Cover n (S n :: v) := (hb (S n)).elim (fun he => he.symm ▸ h0) (fun he => he.symm ▸ h1)
  have hs : ∀ i < (S n :: v).length, S (n+i) = (S n :: v)[i]?.getD 0 := by
    rintro (_|i) hi
    · rfl
    rw [List.getElem?_cons_succ, show n+i.succ = n+1+i by omega]
    exact h i (Nat.lt_of_succ_lt_succ hi)
  obtain ⟨s, d, hl, hz⟩ := hm S hs
  rw [List.length_cons] at hl
  exact ⟨s, d, by omega, hz⟩

theorem reject {n : ℕ} {v : List (ZMod 2)} (u : List (ZMod 2)) (d : ℕ)
    (q : Fin (d+1) → ZMod 2) (hu : 2*d+2 = u.length) (hq : q 0 = 1)
    (hz : ∀ i : Fin (d+2), coeff (fun j => u[j]?.getD 0) q i.val = 0) :
    Cover n (u ++ v) := by
  intro S h
  refine ⟨n, d, by rw [List.length_append]; omega, q, ?_, ?_⟩
  · intro he
    exact one_ne_zero (hq.symm.trans (congrFun he 0))
  intro i hi
  rw [← hz ⟨i, hi⟩]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : i + j.val < u.length := by omega
  change S (n + (i+j.val)) * q j = u[i+j.val]?.getD 0 * q j
  rw [h _ (by rw [List.length_append]; omega), List.getElem?_append_left hj]


theorem b00 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (0::0::v) :=
  reject [0,0] 0 (fun _ => 1) rfl rfl (by decide)

theorem b1111 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::1::1::1::v) :=
  reject [1,1,1,1] 1 (fun _ => 1) rfl rfl (by decide)

theorem b010101 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (0::1::0::1::0::1::v) :=
  reject [0,1,0,1,0,1] 2 (fun j => if j.val = 0 ∨ j.val = 2 then 1 else 0) rfl rfl (by decide)

theorem b011011 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (0::1::1::0::1::1::v) :=
  reject [0,1,1,0,1,1] 2 (fun _ => 1) rfl rfl (by decide)

theorem b101010 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::0::1::0::1::0::v) :=
  reject [1,0,1,0,1,0] 2 (fun j => if j.val = 0 ∨ j.val = 2 then 1 else 0) rfl rfl (by decide)

theorem b101101 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::0::1::1::0::1::v) :=
  reject [1,0,1,1,0,1] 2 (fun _ => 1) rfl rfl (by decide)

theorem b110110 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::1::0::1::1::0::v) :=
  reject [1,1,0,1,1,0] 2 (fun _ => 1) rfl rfl (by decide)

theorem b0111011101 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (0::1::1::1::0::1::1::1::0::1::v) :=
  reject [0,1,1,1,0,1,1,1,0,1] 4 (fun j => if j.val = 0 ∨ j.val = 4 then 1 else 0) rfl rfl (by decide)

theorem b1011101110 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::0::1::1::1::0::1::1::1::0::v) :=
  reject [1,0,1,1,1,0,1,1,1,0] 4 (fun j => if j.val = 0 ∨ j.val = 4 then 1 else 0) rfl rfl (by decide)

theorem b1101110111 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::1::0::1::1::1::0::1::1::1::v) :=
  reject [1,1,0,1,1,1,0,1,1,1] 4 (fun j => if j.val = 0 ∨ j.val = 4 then 1 else 0) rfl rfl (by decide)

theorem b1110111011 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::1::1::0::1::1::1::0::1::1::v) :=
  reject [1,1,1,0,1,1,1,0,1,1] 4 (fun j => if j.val = 0 ∨ j.val = 4 then 1 else 0) rfl rfl (by decide)

theorem b010111010111 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (0::1::0::1::1::1::0::1::0::1::1::1::v) :=
  reject [0,1,0,1,1,1,0,1,0,1,1,1] 5 (fun _ => 1) rfl rfl (by decide)

theorem b011101011101 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (0::1::1::1::0::1::0::1::1::1::0::1::v) :=
  reject [0,1,1,1,0,1,0,1,1,1,0,1] 5 (fun _ => 1) rfl rfl (by decide)

theorem b101011101011 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::0::1::0::1::1::1::0::1::0::1::1::v) :=
  reject [1,0,1,0,1,1,1,0,1,0,1,1] 5 (fun _ => 1) rfl rfl (by decide)

theorem b101110101110 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::0::1::1::1::0::1::0::1::1::1::0::v) :=
  reject [1,0,1,1,1,0,1,0,1,1,1,0] 5 (fun _ => 1) rfl rfl (by decide)

theorem b110101110101 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::1::0::1::0::1::1::1::0::1::0::1::v) :=
  reject [1,1,0,1,0,1,1,1,0,1,0,1] 5 (fun _ => 1) rfl rfl (by decide)

theorem b111010111010 {n : ℕ} {v : List (ZMod 2)} :
    Cover n (1::1::1::0::1::0::1::1::1::0::1::0::v) :=
  reject [1,1,1,0,1,0,1,1,1,0,1,0] 5 (fun _ => 1) rfl rfl (by decide)

theorem tree10111010 : Cover 6 [1,0,1,1,1,0,1,0] :=
  fork
    (fork b00 (fork b010101 (fork (fork b00 b101101) b111010111010)))
    (fork b011011 (fork b0111011101 b1111))

theorem tree1010 : Cover 10 [1,0,1,0] :=
  fork
    (fork b00 b101010)
    (fork (fork b00 b101101) (fork (fork b00 tree10111010) b1111))

theorem tree0111010110 : Cover 4 [0,1,1,1,0,1,0,1,1,0] :=
  fork
    b00
    (fork (fork b00 b101011101011) (fork b011011 (fork b0111011101 b1111)))

theorem tree010110 : Cover 8 [0,1,0,1,1,0] :=
  fork
    b00
    (fork b010101 (fork (fork b00 b101101) (fork tree0111010110 b1111)))

theorem tree0101110 : Cover 7 [0,1,0,1,1,1,0] :=
  fork
    b00
    (fork b010101 (fork (fork b00 b101101) (fork (fork b00 b101110101110) b1111)))

theorem tree01110 : Cover 9 [0,1,1,1,0] :=
  fork
    b00
    (fork tree0101110 (fork b011011 (fork (fork b00 b1011101110) b1111)))

theorem tree10 : Cover 12 [1,0] :=
  fork
    (fork b00 tree1010)
    (fork (fork b00 (fork tree010110 b110110)) (fork tree01110 b1111))

theorem tree101110101 : Cover 5 [1,0,1,1,1,0,1,0,1] :=
  fork
    (fork b00 (fork b010101 b110101110101))
    (fork b011011 (fork b0111011101 b1111))

theorem tree0101 : Cover 10 [0,1,0,1] :=
  fork
    b00
    (fork b010101 (fork (fork b00 b101101) (fork (fork b00 tree101110101) b1111)))

theorem tree1011101 : Cover 7 [1,0,1,1,1,0,1] :=
  fork
    (fork b00 (fork b010101 (fork (fork b00 b101101) (fork b011101011101 b1111))))
    (fork b011011 (fork b0111011101 b1111))

theorem tree01 : Cover 12 [0,1] :=
  fork
    b00
    (fork tree0101 (fork (fork b00 b101101) (fork (fork b00 tree1011101) b1111)))

theorem tree011101011 : Cover 5 [0,1,1,1,0,1,0,1,1] :=
  fork
    b00
    (fork (fork b00 b101011101011) (fork b011011 (fork b0111011101 b1111)))

theorem tree10111011 : Cover 6 [1,0,1,1,1,0,1,1] :=
  fork
    (fork b00 (fork b010101 (fork (fork b00 b101101) (fork b011101011101 b1111))))
    (fork b011011 b1110111011)

theorem tree1011 : Cover 10 [1,0,1,1] :=
  fork
    (fork b00 (fork b010101 (fork (fork b00 b101101) (fork tree011101011 b1111))))
    (fork b011011 (fork (fork b00 tree10111011) b1111))

theorem tree111010111 : Cover 5 [1,1,1,0,1,0,1,1,1] :=
  fork
    (fork b00 (fork b010111010111 (fork b011011 (fork b0111011101 b1111))))
    b1111

theorem tree101110111 : Cover 5 [1,0,1,1,1,0,1,1,1] :=
  fork
    (fork b00 (fork b010101 (fork (fork b00 b101101) (fork b011101011101 b1111))))
    b1101110111

theorem tree10111 : Cover 9 [1,0,1,1,1] :=
  fork
    (fork b00 (fork b010101 (fork (fork b00 b101101) tree111010111)))
    (fork b011011 (fork (fork b00 tree101110111) b1111))

theorem cover14 : Cover 14 [] :=
  fork
    (fork b00 tree10)
    (fork tree01 (fork (fork b00 tree1011) (fork (fork b00 tree10111) b1111)))


/-- Every fourteen-letter binary word has a relation of order d in 2d+2 letters. -/
theorem forced14 (S : ℕ → ZMod 2) :
    ∃ s d : ℕ, s + 2*d + 2 ≤ 14 ∧ Bad (fun i => S (s+i)) d 2 :=
  cover14 S (by simp)

theorem not_bounded_two (S : ℕ → ZMod 2) : ¬ Bounded S 2 := by
  intro h
  obtain ⟨s, d, _, hb⟩ := forced14 S
  exact bounded_iff_no_bad.mp h s d hb

end Plw.Binary
