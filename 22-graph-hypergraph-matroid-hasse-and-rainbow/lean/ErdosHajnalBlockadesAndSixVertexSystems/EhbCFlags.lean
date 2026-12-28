

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

/-- Order the edge coordinates by larger endpoint, then smaller endpoint. -/
def start (n : Nat) : Nat := n * (n - 1) / 2

def bitAt (x i : Nat) : Bool := (x / 2^i % 2) == 1

def link (x i j : Nat) : Bool :=
  if i == j then false else
  if i < j then bitAt x (start j + i) else bitAt x (start i + j)

/-- Universal quantification over the interval [0,n). -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && every f n

def someOf (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => f n || someOf f n

theorem every_iff {f : Nat → Bool} {n : Nat} :
    every f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun ⟨a,b⟩ i hi => if h : i = n then h.symm ▸ a else b i (by omega),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

theorem someOf_iff {f : Nat → Bool} {n : Nat} :
    someOf f n = true ↔ ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => simp [someOf]
  | succ n ih =>
    rw [someOf, Bool.or_eq_true, ih]
    constructor
    · rintro (a | ⟨i, hi, b⟩)
      · exact ⟨n, Nat.lt_succ_self _, a⟩
      · exact ⟨i, by omega, b⟩
    · rintro ⟨i, hi, b⟩
      by_cases e : i = n
      · exact .inl (e ▸ b)
      exact .inr ⟨i, by omega, b⟩

def digit (p i : Nat) : Nat := p / 8^i % 8

/-- An injection preserving both colours, tested once per unordered pair. -/
def matchMap (n m x y p : Nat) : Bool :=
  every (fun i => (digit p i < m) && every (fun j =>
    (digit p i != digit p j) &&
      (link x i j == link y (digit p i) (digit p j))) i) n

/-- Each entry packs the image code in the low 15 bits and a base-eight permutation above it. -/
def rowCheck (n x : Nat) (targets : List Nat) (tape : List Nat) : Bool :=
  tape.length == 2 ^ n &&
  every (fun i =>
    let w := tape[i]?.getD 0
    targets.contains (w % 32768) &&
    matchMap (n+1) (n+1) (2 ^ start n * i + x) (w % 32768) (w / 32768)) (2 ^ n)

end Ehb
