import BergeFulkersonAndCubicMatchingSystems.BfmCore
import BergeFulkersonAndCubicMatchingSystems.BfmMazGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace G18

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def star (i : Fin 18) : Star (Fin 27) :=
  match i.val with
  | 0 => (0, 17, 16)
  | 1 => (0, 20, 19)
  | 2 => (1, 23, 22)
  | 3 => (2, 3, 13)
  | 4 => (3, 4, 14)
  | 5 => (5, 8, 10)
  | 6 => (6, 26, 25)
  | 7 => (5, 7, 12)
  | 8 => (6, 8, 13)
  | 9 => (7, 9, 14)
  | 10 => (4, 15, 17)
  | 11 => (10, 16, 15)
  | 12 => (1, 18, 20)
  | 13 => (11, 19, 18)
  | 14 => (2, 21, 23)
  | 15 => (12, 22, 21)
  | 16 => (9, 24, 26)
  | _ => (11, 25, 24)

def tail (i : Fin 27) : Fin 18 :=
  match i.val with
  | 0 => 0
  | 1 => 12
  | 2 => 14
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 11
  | 11 => 13
  | 12 => 15
  | 13 => 3
  | 14 => 4
  | 15 => 10
  | 16 => 11
  | 17 => 0
  | 18 => 12
  | 19 => 13
  | 20 => 1
  | 21 => 14
  | 22 => 15
  | 23 => 2
  | 24 => 16
  | 25 => 17
  | _ => 6

def headV (i : Fin 27) : Fin 18 :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 10
  | 5 => 7
  | 6 => 8
  | 7 => 9
  | 8 => 5
  | 9 => 16
  | 10 => 5
  | 11 => 17
  | 12 => 7
  | 13 => 8
  | 14 => 9
  | 15 => 11
  | 16 => 0
  | 17 => 10
  | 18 => 13
  | 19 => 1
  | 20 => 12
  | 21 => 15
  | 22 => 2
  | 23 => 14
  | 24 => 17
  | 25 => 6
  | _ => 16

def graph : Maz.Graph (Fin 18) (Fin 27) where
  left := tail
  right := headV
  star := star
  proper := by decide +kernel
  distinctAt := by unfold Maz.distinct; decide +kernel
  incident := by unfold Maz.occurs; decide +kernel

theorem simple : Maz.Simple graph := by
  change ∀ e k, (tail e = tail k ∧ headV e = headV k) ∨
    (tail e = headV k ∧ headV e = tail k) → e = k
  decide +kernel

end G18

end Bfm
