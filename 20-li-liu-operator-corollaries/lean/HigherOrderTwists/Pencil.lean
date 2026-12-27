import HigherOrderTwists.Grid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

open Matrix
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]

noncomputable def pencil (A : Matrix n n R) : List ((n → R) × (n → R)) → List R → Matrix n n R
  | (u,v)::us, t::ts => perturb (pencil A us ts) u v t
  | _, _ => A

omit [Fintype n] [DecidableEq n] in
theorem exchange (A : Matrix n n R) (u v : n → R) (t : R)
    (us : List ((n → R) × (n → R))) (ts : List R) :
    pencil (perturb A u v t) us ts = perturb (pencil A us ts) u v t := by
  induction us generalizing ts with
  | nil => simp [pencil]
  | cons a us ih =>
    cases ts with
    | nil => simp [pencil]
    | cons x xs =>
      simp only [pencil, ih]
      ext i j
      exact add_right_comm _ _ _

/-- A determinantal ideal witness over any extension ring, down to a finite grid.
The divisor z may itself vanish. -/
theorem fitting_count (s : Finset D) (x : D → R) {B : ℕ} (sep : Separated s x B)
    (A : Matrix n n R) (us : List ((n → R) × (n → R))) (ts : List R)
    (len : ts.length = us.length) (z : R) (ok : ¬ z ∣ (pencil A us ts).det) :
    ∃ L : Finset (List D), (s.card-B)^us.length ≤ L.card ∧
    ∀ v ∈ L, v.length = us.length ∧ (∀ i ∈ v, i ∈ s) ∧
      ¬ z ∣ (pencil A us (v.map x)).det := by
  classical
  induction us generalizing A ts with
  | nil =>
    cases ts with
    | nil => exact ⟨{[]}, by simp, by simpa using ok⟩
    | cons => simp at len
  | cons a us ih =>
    obtain ⟨u,v⟩ := a
    cases ts with
    | nil => simp at len
    | cons t ts =>
      obtain ⟨b,hb⟩ := affine_outer (pencil A us ts) u v
      rw [pencil, hb] at ok
      obtain ⟨g,hg,good⟩ := good_digit s x sep z _ b t ok
      have step (i : D) (hi : i ∈ g) :=
        ih (perturb A u v (x i)) ts (by simpa using len)
          (by rw [exchange, hb]; exact (good i hi).2)
      obtain ⟨L,hL,hv⟩ := branch step
      refine ⟨L,?_,?_⟩
      · rw [List.length_cons,pow_succ']
        exact le_trans (Nat.mul_le_mul_right _ hg) hL
      · intro l hl
        obtain ⟨i,hi,w,rfl,hw,hmem,hd⟩ := hv l hl
        rw [exchange] at hd
        refine ⟨by simp [hw],?_,hd⟩
        intro j hj
        rcases List.mem_cons.mp hj with h|h
        · exact h.symm ▸ (good i hi).1
        · exact hmem j h

end HigherOrderTwists
