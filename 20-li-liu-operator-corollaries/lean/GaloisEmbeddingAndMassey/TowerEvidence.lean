import GaloisEmbeddingAndMassey.TowerThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Tower


/-- Additive local cubic logarithm. The wild conductor is 9. -/
def digit (a q : ℕ) : ℕ :=
  if q = 9 then
    if a%9 = 1 ∨ a%9 = 8 then 0 else if a%9 = 2 ∨ a%9 = 7 then 1 else 2
  else
    let y := a^((q-1)/3) % q
    if y = 1 then 0 else if y < y^2 % q then 1 else 2

def places : List ℕ := [7,9,13,73,283]

def cubicRows (p : List ℕ) : List (List ℕ) :=
  p.map fun q => p.map fun t => if q = t then 0 else digit (if q = 9 then 3 else q) t

theorem cubic_data : (7 : ℕ).Prime ∧ (3 : ℕ).Prime ∧ (13 : ℕ).Prime ∧
    (73 : ℕ).Prime ∧ (283 : ℕ).Prime ∧ places.prod = 16919721 ∧
    cubicRows places = [[0,1,2,0,1],[1,0,1,0,2],[0,2,0,2,1],
                         [1,0,0,0,1],[1,2,1,0,0]] := by
  decide +kernel

/-- Coordinates a,b,c,d,0 modulo the constant line. Each row computes
the sum of off-diagonal entries times coordinate differences. -/
def equations (u v a b c d : ℕ) : Bool :=
  ((2*b+4*c)%3 == ((2+4+v)*a)%3) &&
  ((a+2*c)%3 == ((1+2+2*v)*b)%3) &&
  ((4*b+2*u*d)%3 == ((4+2*u+v)*c)%3) &&
  (a%3 == ((1+v)*d)%3) &&
  ((a+4*b+2*c)%3 == 0)

def solutions (u v : ℕ) : ℕ :=
  ((List.range 81).filter fun n =>
    equations u v (n%3) (n/3%3) (n/9%3) (n/27)).length

theorem cubic_counts : solutions 1 1 = 9 ∧ solutions 2 1 = 3 ∧ solutions 2 2 = 1 := by
  decide +kernel

theorem cubic_gate : crosses (4+2) 3 ∧ ¬ crosses (4+1) 3 ∧ ¬ crosses 4 3 := by
  unfold crosses
  decide

theorem quadratic_conductors : 4*3*5*7*11*19 = 87780 ∧
    4*3*5*7*11*13*19*23 = 26246220 ∧ crosses (6-1) 2 ∧ crosses (8-2) 3 := by
  unfold crosses
  decide

theorem twin_primes : (167 : ℕ).Prime ∧ (12409 : ℕ).Prime ∧ (42169 : ℕ).Prime ∧
    (42181 : ℕ).Prime ∧ 167*12409*42169 = 87386945207 ∧
    167*12409*42181 = 87411812843 ∧ 90088 % 3 = 1 := by
  norm_num

theorem mirror_discriminant :
    4*401*1201*196375809688292829164869970064773 = 378299145286766059274522169812658966292 ∧
    3*378299145286766059274522169812658966292 = 1134897435860298177823566509437976898876 ∧
    crosses (9-1) 2 := by
  unfold crosses
  decide +kernel

end GaloisEmbeddingAndMassey.Tower
