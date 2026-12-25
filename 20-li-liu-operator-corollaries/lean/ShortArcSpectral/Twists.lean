module
public import Atoms
@[expose] public section
namespace ShortArcSpectral

/-- Each pivot variable has a unique value once the retained coordinates
are fixed. The residual kernel may be specified by any local tests. -/
theorem eliminate {U V : Type*} (fill : U → V) (test : U → V → Prop) :
    Nonempty ({p : U × V // p.2 = fill p.1 ∧ test p.1 p.2} ≃
      {u : U // test u (fill u)}) := by
  refine ⟨⟨fun p => ⟨p.val.1, ?_⟩, fun u => ⟨(u.val, fill u.val), rfl, u.property⟩,
    ?_, ?_⟩⟩
  · rw [← p.property.1]; exact p.property.2
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl p.property.1.symm
  · intro u; rfl

/-- The possible extensions of a shared assignment are a product of
private choices. The common real and dyadic data are included in x. -/
theorem shared_criterion {I S : Type*} {P : I → Type*} (ok : ∀ i, S → P i → Prop) :
    (∃ x, ∃ p : ∀ i, P i, ∀ i, ok i x (p i)) ↔ ∃ x, ∀ i, ∃ v, ok i x v := by
  constructor
  · rintro ⟨x,p,h⟩
    exact ⟨x,fun i => ⟨p i,h i⟩⟩
  · rintro ⟨x,h⟩
    exact ⟨x,fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

/-- The rank-one case of the Kummer exact sequence with even defect. -/
theorem rank_sha {s r defect : ℕ} (h : s = r+2*defect) :
    s ≤ 1 ↔ r ≤ 1 ∧ defect = 0 := by omega

theorem pigeonhole_four {x y : ℕ} (h : 4 ≤ x+y) (hx : x ≤ 2) (hy : y ≤ 2) :
    x = 2 ∧ y = 2 := by omega

/-- Difference of two solutions when a block of equal columns is replaced
by its total parity. -/
theorem parity_fiber (a b c : Bool) :
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Values are the local Kummer masks, indexed by parity, the left
prime modulo eight and the index of d modulo eight. -/
def localMask (k a u : Nat) : Nat :=
  let p := 9241421688590303745
  let q := 13835110831841083395
  let r := 168102405
  let s := 27022216239906825
  let t := 9259436155752153345
  let v := 1171006340597023745
  let w := 2310487621341807105
  let row := fun x y z h : Nat => match u with
    | 0 => x
    | 1 => y
    | 2 => z
    | _ => h
  match k, a with
  | 0, 1 => row p q r s
  | 0, 3 => row t p v r
  | 0, 5 => row r s p q
  | 0, _ => row v r t p
  | _, 1 => row p t w s
  | _, 3 => row q p v w
  | _, 5 => row w s p t
  | _, _ => row v w q p

def bt (n i : Nat) := (n >>> i) &&& 1

def eBit (r : Nat) := bt r 1
def fBit (r : Nat) := bt r 1 ^^^ bt r 2

def atTwo (k a label sx sy i j al xOdd : Nat) : Bool :=
  let x := 3*sx ^^^ 4*i ^^^ xOdd
  let y := 3*sy ^^^ 4*j ^^^ (a >>> 1)*al
  bt (localMask k a (label % 4)) (x+8*y) == 1

/-- All right primes are 3 modulo eight. At least one pivot is
zero, so j is fixed and all pivot variables vanish. B is the parity
of the remaining variables. -/
def aggregate (k a label za mask : Nat) : Bool :=
  let sx := bt mask 0 * bt label 2
  let sy := bt mask 0 * (1-bt label 2)
  let i := bt mask 1
  let al := bt mask 2
  let B := bt mask 3
  let j := sy ^^^ al*k
  let left := sx*eBit a ^^^ i*fBit a ^^^ B*(k ^^^ eBit a)
  (left == al*(za ^^^ k*fBit a)) && atTwo k a label sx sy i j al B

def injectiveCase (k a label za : Nat) : Bool :=
  (List.range 15).all fun z => !(aggregate k a label za (z+1))

def possible (k a label : Nat) : Bool :=
  injectiveCase k a label 0 || injectiveCase k a label 1

theorem clash_four : ∀ l : Fin 8,
    (possible 0 5 l.val && possible 1 7 l.val) = false := by
  decide +kernel

/-- With a single right prime and even exponent the mask contains
the sign, two dyadic valuations, and the two odd valuations. -/
def singleKernel (a r label za zr m : Nat) : Bool :=
  let sx := bt m 0 * bt label 2
  let sy := bt m 0 * (1-bt label 2)
  let i := bt m 1
  let j := bt m 2
  let al := bt m 3
  let b := bt m 4
  let x := sx*eBit a ^^^ i*fBit a ^^^ b*eBit a*eBit r
  let y := sy*eBit r ^^^ j*fBit r
  (x == al*za) && (y == b*(eBit r ^^^ zr)) &&
    atTwo 0 a label sx sy i j al (b*(r >>> 1))

def zeroRank (a r label za zr : Nat) : Bool :=
  (List.range 31).all fun z => !(singleKernel a r label za zr (z+1))

theorem clash_zero : ∀ l : Fin 8, ∀ a b : Fin 2,
    (zeroRank 3 5 l.val a.val b.val && zeroRank 5 3 l.val b.val a.val &&
      (List.range 4).any (fun z => zeroRank 1 7 l.val (bt z 0) (bt z 1))) = false := by
  decide +kernel

/-- At d = 5 mod 8 the left residual depends only on the dyadic
square class and the two bits alpha and z. -/
def admissible (k a z al j x : Nat) : Bool :=
  let odd := 2*(x % 4)+1
  let left := eBit a * eBit odd ^^^ fBit a * bt x 2 ^^^ k * fBit odd
  let y := 4*j ^^^ al*(a >>> 1)
  (left == al*(z ^^^ k * fBit a)) && (bt (localMask k a 2) (x+8*y) == 1)

def exceptional (k a : Nat) : Nat :=
  if (k == 0 && a == 1) || (k == 1 && a == 7) then 1 else 0

def countBad (k a z : Nat) : Nat :=
  ((List.range 16).filter fun v =>
    admissible k a z (bt v 3) (k * bt v 3) (v % 8)).length

def countGood (k a z : Nat) : Nat :=
  ((List.range 32).filter fun v =>
    let x := v % 8
    let j := bt v 3
    let al := bt v 4
    (fBit (2*(x%4)+1) == fBit a * (j ^^^ k*al)) && admissible k a z al j x).length

theorem reduced_bad : ∀ k z : Fin 2, ∀ u : Fin 4,
    countBad k.val (2*u.val+1) z.val =
      2^(exceptional k.val (2*u.val+1) + (if k = z then 1 else 0)) := by
  decide +kernel

theorem reduced_good : ∀ k z : Fin 2, ∀ u : Fin 4,
    countGood k.val (2*u.val+1) z.val =
      2^(z.val ^^^ k.val*fBit (2*u.val+1) ^^^ (if u.val = 0 then 1 else 0)) := by
  decide +kernel

def parities : List Bool → Bool
  | [] => false
  | b :: t => b ^^ parities t

/-- The remaining bit is solved uniquely for every choice of the other
conflicting right valuations. -/
theorem parity_pivot (tail : List Bool) (target b : Bool) :
    parities (b :: tail) = target ↔ b = (target ^^ parities tail) := by
  simp only [parities]
  cases parities tail <;> cases target <;> cases b <;> decide

theorem capacity {t eps z : ℕ} (ht : 0 < t) :
    t-1+eps+z ≤ 1 ↔ t+eps+z ≤ 2 := by omega

/-- Negative twists in the class three modulo eight. The right residues
are five and seven, the left residue is five and the exponent is even. -/
def threeSolution (za zr zs m : Nat) : Bool :=
  let sx := bt m 0
  let i := bt m 1
  let j := bt m 2
  let al := bt m 3
  let r := bt m 4
  let s := bt m 5
  i == al*za && j == r*zr && 0 == s*(1 ^^^ zs) &&
    atTwo 0 5 5 sx 0 i j al (2*r ^^^ 3*s)

def threeSmall (za zr zs : Nat) : Bool :=
  ((List.range 64).filter (threeSolution za zr zs)).length ≤ 2

theorem three_constraint : ∀ a r s : Fin 2,
    threeSmall a.val r.val s.val = true ↔ a ≠ r ∧ s.val = 0 := by
  decide +kernel

theorem three_cycle : ∀ a b c : Fin 2, ¬ (a ≠ c ∧ b ≠ c ∧ a ≠ b) := by
  decide +kernel

#print axioms three_constraint
#print axioms three_cycle

#print axioms reduced_bad
#print axioms reduced_good
#print axioms parity_pivot
#print axioms capacity
#print axioms eliminate
#print axioms shared_criterion
#print axioms rank_sha
#print axioms pigeonhole_four
#print axioms parity_fiber
#print axioms clash_four
#print axioms clash_zero
end ShortArcSpectral
