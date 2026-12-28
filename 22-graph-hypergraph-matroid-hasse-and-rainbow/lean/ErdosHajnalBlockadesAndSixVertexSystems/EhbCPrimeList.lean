import ErdosHajnalBlockadesAndSixVertexSystems.EhbCMask
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def prime6 : List ℕ :=
  [1187, 1191, 1196, 1197, 1198, 1199, 1260, 1261, 1270, 1271, 1465, 1469,
   3440, 3441, 3443, 3447, 3448, 3449, 3452, 3453, 3885, 3887, 3958, 3959, 7916, 7917]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem primes_tested : table6.filter (fun x => !splitCode 6 x) = prime6 := by
  decide +kernel

theorem prime_representative {x : ℕ} :
    x ∈ prime6 ↔ x ∈ table6 ∧ IsPrime (graph 6 x) := by
  rw [← primes_tested, List.mem_filter, prime_iff, Bool.not_eq_true']

theorem census_sizes :
    (table6.filter (fun x => !splitCode 6 x)).length = 26 ∧
    (table6.filter (splitCode 6)).length = 130 := by
  have lengths (l : List ℕ) : (l.filter (splitCode 6)).length +
      (l.filter (fun x => !splitCode 6 x)).length = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases e : splitCode 6 x <;> simp [e] <;> omega
  have h := lengths table6
  rw [primes_tested, show prime6.length = 26 from rfl, show table6.length = 156 from rfl] at h
  rw [primes_tested, show prime6.length = 26 from rfl]
  omega

end Ehb
