module
public import CongruentNumbersAndThetaLifting.TriangleCatalogue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

/-- Binary columns are packed with row zero in the low bit. -/
def residueBit (a p : ℕ) : ℕ :=
  if a^((p-1)/2)%p = p-1 then 1 else 0

def redeiBit (ps : List ℕ) (i j : ℕ) : ℕ :=
  let p := ps[i]?.getD 0
  if i = j then
    ps.foldl (fun x q => if q = p then x else x ^^^ residueBit q p) 0
  else residueBit (ps[j]?.getD 0) p

def monskyBit (ps : List ℕ) (even : Bool) (i j : ℕ) : ℕ :=
  let k := ps.length
  let r := i%k
  let c := j%k
  let p := ps[r]?.getD 0
  let b := if r = c then residueBit 2 p else 0
  let e := if r = c then residueBit (p-1) p else 0
  if i < k then
    if j < k then (if even then redeiBit ps c r else redeiBit ps r c) ^^^ b
    else if even then e else b
  else
    if j < k then b else redeiBit ps r c ^^^ b ^^^ (if even then 0 else e)

def pack (N : ℕ) (entry : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range N).map fun j =>
    (List.range N).foldl (fun r i => r + entry i j * 2^i) 0

def monsky (ps : List ℕ) (even : Bool) : List ℕ :=
  pack (2*ps.length) (monskyBit ps even)

def sums₂ : List ℕ → List ℕ
  | [] => [0]
  | b::bs => let s := sums₂ bs; s ++ s.map (· ^^^ b)

def nullCount (cols : List ℕ) : ℕ := (sums₂ cols).count 0

theorem odd_blocks :
    monsky [3] false = [3,1] ∧ monsky [5] false = [3,3] ∧
    monsky [7] false = [0,2] ∧ monsky [17] false = [0,0] := by decide +kernel

theorem even_blocks :
    monsky [] true = [] ∧ monsky [3] true = [3,3] ∧
    monsky [5] true = [3,2] ∧ monsky [7] true = [0,1] ∧
    monsky [17] true = [0,0] := by decide +kernel

theorem zero_seeds :
    (3*11)%8=1 ∧ monsky [3,11] false = [4,11,5,6] ∧ nullCount (monsky [3,11] false) = 1 ∧
    (2*5)%8=2 ∧ nullCount (monsky [5] true) = 1 ∧
    3%8=3 ∧ nullCount (monsky [3] false) = 1 := by decide +kernel

theorem fixed_size_barrier {t k rankSha pure : ℕ}
    (hk : pure ≤ 2*k) (hr : rankSha=2*t) (he : pure=1+rankSha) : t+1 ≤ k := by
  omega

theorem odd_seed_sizes :
    nullCount (monsky [5] false) = 2 ∧ nullCount (monsky [3] true) = 2 ∧
    nullCount (monsky [7] false) = 2 := by decide +kernel

/-- For the old two root classes, the two norm solutions have
radicands 1 + √2 and √m. This is their joint sign at q. -/
def casselsBit (q r s : ℕ) : ℕ := residueBit (1+r) q ^^^ residueBit s q

def alternatingThree (b : ℕ) := [2*b,b,0]

def growthCheck (m q r s : ℕ) (ps : List ℕ) (even : Bool) : Prop :=
  q.Prime ∧ q%8=1 ∧ r^2%q=2 ∧ s^2%q=m ∧
  nullCount (monsky ps even) = 8 ∧ casselsBit q r s = 1 ∧
  nullCount (alternatingThree (casselsBit q r s)) = 2

theorem growth_205 : growthCheck 5 41 17 13 [5,41] false := by
  unfold growthCheck; decide +kernel

theorem growth_582 : growthCheck 6 97 14 43 [3,97] true := by
  unfold growthCheck; decide +kernel

theorem growth_959 : growthCheck 7 137 31 12 [7,137] false := by
  unfold growthCheck; decide +kernel

theorem triangle_959 : Congruent 959 :=
  euclid_witness 959 5184 4225 453960 (by decide) (by decide) (by decide) (by decide +kernel)

theorem simultaneous_witnesses :
    Congruent 205 ∧ Congruent 582 ∧ Congruent 959 ∧
    (205%8=5 ∧ 582%8=6 ∧ 959%8=7) :=
  ⟨triangle_205,triangle_582,triangle_959,by decide⟩

theorem same_dimension_different_radical :
    nullCount [0,0,0] = 8 ∧ nullCount (alternatingThree 1) = 2 ∧
    nullCount (alternatingThree 0) = 8 := by decide +kernel

#print axioms odd_blocks
#print axioms even_blocks
#print axioms zero_seeds
#print axioms fixed_size_barrier
#print axioms odd_seed_sizes
#print axioms growth_205
#print axioms growth_582
#print axioms growth_959
#print axioms triangle_959
#print axioms simultaneous_witnesses
#print axioms same_dimension_different_radical

end CongruentNumbersAndThetaLifting
