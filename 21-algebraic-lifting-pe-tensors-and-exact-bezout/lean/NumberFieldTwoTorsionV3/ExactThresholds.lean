import NumberFieldTwoTorsionV3.EvenClassMultiPrime
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV3.ExactThresholds

/-- One shared prime. Every entry has already been projected along private choices. -/
def compatible (x y : Bool → Nat) : Prop :=
  ∃ i, x i &&& y i ≠ 0

theorem incompatible_iff (x y : Bool → Nat) :
    ¬compatible x y ↔ x false &&& y false = 0 ∧ x true &&& y true = 0 := by
  unfold compatible
  simp

theorem shared_example :
    ¬compatible (fun i => if i then 0x3f00 else 0x7d003cbe)
      (fun i => if i then 0x7d3c00be else 0xfc0000) := by
  rw [incompatible_iff]
  decide +kernel

/-- Five lower bounds, including the three character half-spaces. -/
def profiles : List Nat := [0x5a, 0x6a, 0x9a, 0xaa, 0xf0]

def Covers (x : Nat) : Prop := ∃ p ∈ profiles, x &&& p = p

theorem profiles_meet : ∀ p ∈ profiles, ∀ q ∈ profiles, p &&& q ≠ 0 := by
  decide +kernel

theorem imaginary_pair (x y : Nat) (hx : Covers x) (hy : Covers y) :
    x &&& y ≠ 0 := by
  obtain ⟨p,hp,ep⟩ := hx
  obtain ⟨q,hq,eq⟩ := hy
  intro zero
  apply profiles_meet p hp q hq
  calc
    p &&& q = (x &&& p) &&& (y &&& q) := by rw [ep,eq]
    _ = (x &&& y) &&& (p &&& q) := by ac_rfl
    _ = 0 := by rw [zero,Nat.zero_and]

theorem gaussian_triple : (0x6a : Nat) &&& 0x9a &&& 0xf1 = 0 := by decide +kernel
theorem eisenstein_triple : (0xf0 : Nat) &&& 0x6a &&& 0x9a = 0 := by decide +kernel

theorem real_two_four : (0xaaeefa00 : Nat) &&& 0x00afbbaa &&& 0xaf00aaee &&& 0xbbaa00fa = 0 := by
  decide +kernel

theorem real_five_four : (0xeb00aabb : Nat) &&& 0xaabbbe00 &&& 0x007fdf5f &&& 0xeeaa00be = 0 := by
  decide +kernel

theorem real_three_four : (0x00deedcc : Nat) &&& 0xccedde00 &&& 0xbfbb00fb &&& 0xed00ccde = 0 := by
  decide +kernel

/-- At most one of the four signs can be lost at this dyadic label. -/
def three : List Nat := [7,11,13,14,15]

theorem sign_triple : ∀ x ∈ three, ∀ y ∈ three, ∀ z ∈ three,
    x &&& y &&& z ≠ 0 := by decide +kernel

/-- Exact bound from the number of exceptional fibres. -/
theorem count_real (bad low high : ℕ) (four : bad ≤ 4)
    (one : bad ≤ low) (other : 3*(8-bad) ≤ high) : 16 ≤ low + high := by omega

/-- A grid of three rows and three columns.  The two coordinates count
the nonempty rows and columns and the sums of the two collision counts. -/
theorem grid_pairs (n a b c x y z : ℕ) (rows : n = a+b+c) (cols : n = x+y+z) :
    4*(n-3) ≤ a*(a-1)+b*(b-1)+c*(c-1)+x*(x-1)+y*(y-1)+z*(z-1) := by
  have h (k : ℕ) : 2*k ≤ k*(k-1)+2 := by
    by_cases h2 : 2 ≤ k
    · have := Nat.mul_le_mul_right (k-1) h2
      omega
    · omega
  have := h a
  have := h b
  have := h c
  have := h x
  have := h y
  have := h z
  omega

/-- Independence of the chosen Hilbert rows for the cubic and quartic fields. -/
theorem cubic_rows : (0 : Nat) ≠ 2 ∧ (0 : Nat) ≠ 1 ∧ (2 : Nat) ^^^ 1 ≠ 0 := by
  decide +kernel

theorem quartic_rows :
    (7 : Nat) ≠ 0 ∧ (4 : Nat) ≠ 0 ∧ (2 : Nat) ≠ 0 ∧
    (7 : Nat) ^^^ 4 ≠ 0 ∧ (7 : Nat) ^^^ 2 ≠ 0 ∧ (4 : Nat) ^^^ 2 ≠ 0 ∧
    (7 : Nat) ^^^ 4 ^^^ 2 ≠ 0 := by decide +kernel

/-- A nonzero common vector gives two zero determinant columns when the
twist difference has independent evaluations. -/
theorem common_vector {K Z : Type} [Field K] [AddCommGroup Z] [Module K Z]
    (f g h : Z →ₗ[K] K) (onFirst : ∀ x y, h x * f y = h y * f x)
    (onSecond : ∀ x y, h x * g y = h y * g x)
    (x y : Z) (det : f x * g y ≠ f y * g x) : h = 0 := by
  apply LinearMap.ext
  intro z
  by_contra hz
  apply det
  apply mul_left_cancel₀ (show h z ≠ 0 from hz)
  rw [← mul_assoc, onFirst z x, mul_assoc, mul_comm (f z), ← mul_assoc, onSecond x y,
    mul_assoc, mul_comm (g x), ← mul_assoc, ← onFirst z y, mul_assoc]

/-- A two-dimensional kernel and a pair of independent evaluations suffice
to kill both dimensions. The first column is the old evaluation, the second
the possible new one in a transverse local condition. -/
theorem insertion {s r k j : ℕ} (old : s = r + k) (new : j + r ≤ 2) (hs : s = 2)
    (hr : 2 ≤ r) : k + j = 0 := by omega

/-- The two neighbouring kernels share a strict line. If each lies on a
coordinate axis then both lie on the same axis. -/
theorem neighbours {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    (A B P Q : Submodule K X) (zero : P ⊓ Q = ⊥)
    (left : A ≤ P) (right : B ≤ Q) (meet : A ⊓ B ≠ ⊥) : False := by
  exact meet (le_bot_iff.mp ((inf_le_inf left right).trans zero.le))

theorem neighbour_dimension {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (A B P : Submodule K X)
    (left : A ≤ P) (right : B ≤ P)
    (ha : Module.finrank K A = 2) (hb : Module.finrank K B = 2)
    (line : Module.finrank K (A ⊓ B : Submodule K X) = 1) :
    3 ≤ Module.finrank K P := by
  have := A.finrank_sup_add_finrank_inf_eq B
  have := Submodule.finrank_mono (sup_le left right)
  omega

/-- A change of local condition across a quotient of dimension at most two. -/
theorem replace_local (strict distance lost dualLost next : ℕ)
    (budget : next + lost + dualLost ≤ strict + distance)
    (hs : strict ≤ 1) (seen : 1 ≤ dualLost)
    (test : distance ≤ 1 ∨ (distance ≤ 2 ∧ 1 ≤ lost)) : next ≤ 1 := by omega

/-- Two subsets occupying at least half of a finite label space either meet
or are complementary. -/
theorem halves {α : Type} [DecidableEq α] (x y all : Finset α) (sub : x ∪ y ⊆ all)
    (n : ℕ) (total : all.card = 2*n) (left : n ≤ x.card) (right : n ≤ y.card)
    (miss : Disjoint x y) : x.card = n ∧ y.card = n ∧ x ∪ y = all := by
  have sum := Finset.card_union_of_disjoint miss
  have bound := Finset.card_le_card sub
  exact ⟨by omega, by omega, Finset.eq_of_subset_of_card_le sub (by omega)⟩

/-- The sign fibre test for the first two real fields. -/
theorem empty_fibre {α β : Type} [DecidableEq α] [DecidableEq β] (x y all : Finset (α × β)) (sub : x ∪ y ⊆ all)
    (total : all.card = 32) (left : 16 ≤ x.card) (right : 16 ≤ y.card)
    (empty : x.card = 16 → ∃ i, ∀ j, (i,j) ∉ x)
    (proper : y.card = 16 → ∀ i, ∃ j, (i,j) ∈ all ∧ (i,j) ∉ y) :
    ¬ Disjoint x y := by
  intro h
  obtain ⟨hx,hy,e⟩ := halves x y all sub 16 total left right h
  obtain ⟨i,hi⟩ := empty hx
  obtain ⟨j,hj,hout⟩ := proper hy i
  rw [← e, Finset.mem_union] at hj
  exact hj.elim (hi j) hout

/-- A common large fibre for equality cases implies the pair threshold. -/
theorem large_fibre {α β : Type} [DecidableEq α] [DecidableEq β] (x y all : Finset (α × β)) (sub : x ∪ y ⊆ all)
    (total : all.card = 32) (left : 16 ≤ x.card) (right : 16 ≤ y.card)
    (i : α) (S T signs : Finset β) (cover : S ∪ T ⊆ signs) (four : signs.card = 4)
    (sx : x.card = 16 → 3 ≤ S.card ∧ ∀ j ∈ S, (i,j) ∈ x)
    (sy : y.card = 16 → 3 ≤ T.card ∧ ∀ j ∈ T, (i,j) ∈ y) :
    ¬ Disjoint x y := by
  intro h
  obtain ⟨hx,hy,_⟩ := halves x y all sub 16 total left right h
  obtain ⟨hs,ls⟩ := sx hx
  obtain ⟨ht,lt⟩ := sy hy
  have d : Disjoint S T := Finset.disjoint_left.mpr fun {_} a b =>
    Finset.disjoint_left.mp h (ls _ a) (lt _ b)
  have := (halves S T signs cover 2 four (by omega) (by omega) d).1
  omega

/-- Masks above half size need no classification. Only equality cases
need the five-profile certificate. -/
theorem imaginary_threshold {α : Type} [DecidableEq α] (x y all : Finset α) (sub : x ∪ y ⊆ all)
    (total : all.card = 8) (left : 4 ≤ x.card) (right : 4 ≤ y.card)
    (a b : Nat) (pack : Disjoint x y → a &&& b = 0)
    (sx : x.card = 4 → Covers a) (sy : y.card = 4 → Covers b) :
    ¬ Disjoint x y := by
  intro h
  obtain ⟨hx,hy,_⟩ := halves x y all sub 4 total left right h
  exact imaginary_pair a b (sx hx) (sy hy) (pack h)

/-- Two points whose difference is invertible cannot have a nonzero
common null vector. The two distinct null lines span the entire domain. -/
theorem independent_lines {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (two : Module.finrank K X = 2)
    (P Q : Submodule K X) (hp : Module.finrank K P = 1) (hq : Module.finrank K Q = 1)
    (dis : P ⊓ Q = ⊥) : P ⊔ Q = ⊤ := by
  have e := P.finrank_sup_add_finrank_inf_eq Q
  rw [dis, finrank_bot] at e
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- A zero seed, or a two-dimensional seed transverse to one scalar
evaluation, produces both target values with one more prime. The two
states keep the same number of prime factors. -/
theorem quadratic_two {X : Type} (s b : X → ℕ) (insert flip : X → X → Prop)
    (pad : ∀ x, s x = 0 → ∃ y, insert x y ∧ s y = 0)
    (cut : ∀ x, s x = 2 → b x < s x → ∃ y, insert x y ∧ s y + 2 = s x)
    (change : ∀ y, s y = 0 → ∃ z, flip y z ∧ s z ≤ 1 ∧ (s y + s z) % 2 = 1)
    (seed : ∃ x, s x = 0 ∨ (s x = 2 ∧ b x < s x)) :
    ∃ x y z, insert x y ∧ flip y z ∧ s y = 0 ∧ s z = 1 := by
  obtain ⟨x,hx⟩ := seed
  have ex : ∃ y, insert x y ∧ s y = 0 := by
    rcases hx with h | ⟨h,p⟩
    · exact pad x h
    · obtain ⟨y,step,eq⟩ := cut x h p
      exact ⟨y,step,by omega⟩
  obtain ⟨y,step,hy⟩ := ex
  obtain ⟨z,hz,le,odd⟩ := change y hy
  exact ⟨x,y,z,step,hz,hy,by omega⟩

/-- A common local vector annihilating both intersections annihilates the
whole plane. This is the rank argument in the two-twist criterion. -/
theorem common_annihilator {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (two : Module.finrank K X = 2)
    (P Q : Submodule K X) (hp : Module.finrank K P = 1) (hq : Module.finrank K Q = 1)
    (dis : P ⊓ Q = ⊥) (h : X →ₗ[K] K)
    (first : P ≤ LinearMap.ker h) (second : Q ≤ LinearMap.ker h) : h = 0 := by
  have e : ⊤ ≤ LinearMap.ker h :=
    independent_lines two P Q hp hq dis ▸ (show P ⊔ Q ≤ LinearMap.ker h from sup_le first second)
  exact LinearMap.ker_eq_top.mp (top_unique e)

end NumberFieldTwoTorsionV3.ExactThresholds
