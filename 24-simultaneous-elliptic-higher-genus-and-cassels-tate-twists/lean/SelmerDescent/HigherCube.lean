import SelmerDescent.BooleanSlice
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.HigherCube
abbrev F := ZMod 2
variable {V : Type} [AddCommGroup V]

def delta (u : V) (f : V → F) (x : V) := f (x+u) - f x

def Deg : ℕ → (V → F) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ u, Deg n (delta u f)

/-- Every vertex except the sum of all directions has value zero. -/
def Face (f : V → F) (x : V) : List V → Prop
  | [] => f x = 0
  | u::us => Face f x us ∧ Face f (x+u) us

def Punctured (f : V → F) (x : V) : List V → Prop
  | [] => True
  | u::us => Face f x us ∧ Punctured f (x+u) us

lemma full (f : V → F) (x : V) (us : List V) (h : Face f x us) :
    f (x+us.sum) = 0 := by
  induction us generalizing x with
  | nil => simpa using (show f x = 0 from h)
  | cons u us ih => rw [List.sum_cons,← add_assoc]; exact ih _ h.2

lemma face_delta (f : V → F) (x u : V) (us : List V)
    (h : Face f x us) (k : Face f (x+u) us) : Face (delta u f) x us := by
  induction us generalizing x with
  | nil =>
    simp only [Face] at *
    simp [delta,h,k]
  | cons v vs ih =>
    exact ⟨ih x h.1 k.1,ih (x+v) h.2 (by rw [add_right_comm]; exact k.2)⟩

lemma punctured_delta (f : V → F) (x u : V) (us : List V)
    (h : Face f x us) (k : Punctured f (x+u) us) : Punctured (delta u f) x us := by
  induction us generalizing x with
  | nil => trivial
  | cons v vs ih =>
    exact ⟨face_delta _ _ _ _ h.1 k.1,ih (x+v) h.2 (by rw [add_right_comm]; exact k.2)⟩

theorem missing (n : ℕ) (f : V → F) (d : Deg n f) (x : V) (us : List V)
    (len : us.length = n+1) (h : Punctured f x us) : f (x+us.sum) = 0 := by
  induction n generalizing f x us with
  | zero =>
    cases us with
    | nil => simp at len
    | cons u us =>
      rw [d _ (x+us.sum)]
      exact full f _ _ h.1
  | succ n ih =>
    cases us with
    | nil => simp at len
    | cons u us =>
      have he := ih _ (d u) x us (by simpa using len) (punctured_delta f x u us h.1 h.2)
      rw [delta,full f _ _ h.1,sub_zero,add_right_comm,add_assoc] at he
      exact he

lemma add (n : ℕ) (f g : V → F) (a : Deg n f) (b : Deg n g) :
    Deg n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x y => congrArg₂ (·+·) (a x y) (b x y)
  | succ n ih =>
    intro u
    have e : delta u (fun x => f x + g x) = fun x => delta u f x + delta u g x := by
      ext x
      simp only [delta]
      ring
    rw [e]
    exact ih _ _ (a u) (b u)

lemma times_bit (n : ℕ) (f b : V → F) (a : Deg n f)
    (aff : ∀ x y u, delta u b x = delta u b y) :
    Deg (n+1) (fun x => b x * f x) := by
  induction n generalizing f b with
  | zero =>
    intro u x y
    have h := aff x y u
    simp only [delta] at h ⊢
    rw [a (x+u) y,a (y+u) y,a x y,← sub_mul,h,sub_mul]
  | succ n ih =>
    intro u
    have e : delta u (fun x => b x * f x) =
        fun x => b (x+u) * delta u f x + delta u b 0 * f x := by
      funext x
      rw [← aff x 0 u]
      simp only [delta]
      ring
    rw [e]
    apply add
    · apply ih _ _ (a u)
      intro x y v
      simp only [delta,add_right_comm x v u,add_right_comm y v u]
      exact aff (x+u) (y+u) v
    · intro v
      have eq : delta v (fun x => delta u b 0 * f x) =
          fun x => delta u b 0 * delta v f x := by
        funext x
        simp only [delta,mul_sub]
      rw [eq]
      have scale (k : ℕ) (g : V → F) (z : F) (p : Deg k g) :
          Deg k (fun x => z*g x) := by
        induction k generalizing g with
        | zero => exact fun x y => congrArg (z*·) (p x y)
        | succ k hk =>
          intro w
          have t : delta w (fun x => z*g x) = fun x => z*delta w g x := by
            funext x
            simp only [delta,mul_sub]
          rw [t]
          exact hk _ (p w)
      exact scale _ _ _ (a v)

/-- One split along an affine bit costs at most one degree. -/
theorem merge (n : ℕ) (f g b : V → F) (a : Deg n f) (c : Deg n g)
    (aff : ∀ x y u, delta u b x = delta u b y) :
    Deg (n+1) (fun x => (1-b x)*f x + b x*g x) := by
  apply add _ _ _ _ (times_bit n g b c aff)
  apply times_bit _ _ _ a
  intro x y u
  have h := aff x y u
  simp only [delta] at h ⊢
  linear_combination -h

end SelmerDescent.HigherCube
