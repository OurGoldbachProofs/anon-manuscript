import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace NumberFieldTwoTorsionV6.SplitReal

abbrev Elem := Int × Int

def times (x y : Elem) : Elem :=
  (x.1*y.1 + 4*x.2*y.2, x.1*y.2 + x.2*y.1 + x.2*y.2)

def norm (x : Elem) : Int := x.1*x.1+x.1*x.2-4*x.2*x.2

def disc (h c : Elem) : Elem :=
  let product := times h (times c (h.1-c.1,h.2-c.2))
  times (16,0) (times product product)

/-- Truth table of the parity of a binary row. -/
def oddBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r =>
    let lo := oddBits n r
    let k := 1 <<< n
    let hi := if (r >>> n) &&& 1 == 0 then lo else ((1 <<< k)-1) ^^^ lo
    lo ||| (hi <<< k)

def kernel (n : Nat) (rows : List Nat) : Nat :=
  ((1 <<< (1 <<< n))-1) ^^^ (rows.foldl (fun b r => b ||| oddBits n r) 0)

/-- Remove index zero. At most one nonzero solution may remain. -/
def small (solutions : Nat) : Bool :=
  let rest := solutions - 1
  rest &&& (rest - 1) == 0

def four (f : Nat → Bool) : Nat :=
  (f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat

def join (f : Nat → Nat) (w : Nat) : Nat :=
  f 0 + (f 1 <<< w) + (f 2 <<< (2*w)) + (f 3 <<< (3*w))

abbrev Table := List (List Nat)

def menu (n : Nat) (real left right odd : Table) : Nat :=
  let bits := fun t : Table => fun i : Nat => kernel n (t[i]?.getD [])
  join (fun i => join (fun j => four (fun k =>
    let fixed := bits real i &&& bits left j &&& bits right k
    odd.any (fun rows => small (fixed &&& kernel n rows)))) 4) 16

def count : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (x &&& 1) + count n (x >>> 1)

def first : Nat := menu 10
    [[544, 608], [561, 608], [544, 19], [561, 19]]
    [[15, 594, 132], [601, 484, 132], [594, 495, 132], [598, 495, 132]]
    [[594, 928, 264], [21, 495, 285], [594, 957, 264], [602, 957, 264]]
    [[3, 608], [19, 99]]

theorem first_disc :
    disc (-1120, -64) (121, 80) = (2750291051464769536, 1761084422332088320) ∧ norm (-35, -2) = 1279 := by decide +kernel

theorem first_mask : first = 0xb03bdb7e000090bb := by decide +kernel


def second : Nat := menu 12
    [[49, 19], [3136, 19], [49, 1216], [3136, 1216]]
    [[1174, 4095, 260], [1170, 4095, 260], [1193, 4036, 260], [63, 1170, 260]]
    [[37, 4095, 557], [1170, 2880, 520], [1178, 2925, 520], [1170, 2925, 520]]
    [[49, 2112, 19, 3296], [49, 2112, 51, 1216], [2145, 1057, 19, 3296], [2145, 1057, 51, 1216]]

theorem second_disc :
    disc (82400, 52736) (73027, 46762) = (6488064498564258127705817759744, 4154879966495597090431091343360) ∧ norm (-13, -6) = 103 ∧ norm (-9, -8) = -103 := by decide +kernel

theorem second_mask : second = 0x77060000db7e7307 := by decide +kernel


def third : Nat := menu 12
    [[3136, 1235], [49, 1235], [3136, 1216], [49, 1216]]
    [[130, 2015, 260], [134, 2015, 260], [130, 1984, 260], [27, 1885, 287]]
    [[130, 1885, 520], [138, 1885, 520], [130, 1856, 520], [21, 2015, 541]]
    [[0, 0, 1105, 2065], [0, 0, 49, 1088], [16, 1024, 1105, 2065], [16, 1024, 49, 1088]]

theorem third_disc :
    disc (9248, -6656) (-6945, 856) = (205160977374792336550150144, -80012583808547362575482880) ∧ norm (-33, 8) = 569 ∧ norm (1, -8) = -263 := by decide +kernel

theorem third_mask : third = 0xcee0db7e0000ee60 := by decide +kernel

theorem weights : count 64 first = 28 ∧ count 64 second = 28 ∧ count 64 third = 28 := by
  rw [first_mask,second_mask,third_mask]
  decide +kernel

theorem intersections : first &&& second ≠ 0 ∧ first &&& third ≠ 0 ∧ second &&& third ≠ 0 ∧
    first &&& second &&& third = 0 := by
  rw [first_mask,second_mask,third_mask]
  decide +kernel

theorem sharp_minimum {E : Type} (M : E → Nat) (upper : E) (realizes : M upper = first)
    (bound : ∀ e, 36 + count 64 (M e) ≥ 64) :
    (∀ e, 28 ≤ count 64 (M e)) ∧ ∃ e, count 64 (M e) = 28 := by
  refine ⟨fun e => ?_, upper, ?_⟩
  · have h := bound e
    omega
  · rw [realizes, weights.1]

theorem obstruction {E : Type} (M : E → Nat) (sep : E → E → Prop) (a b c : E)
    (ab : sep a b) (ac : sep a c) (bc : sep b c)
    (ha : M a = first) (hb : M b = second) (hc : M c = third) :
    ¬ (∀ x y z, sep x y → sep x z → sep y z → M x &&& M y &&& M z ≠ 0) := by
  intro h
  have yes := h a b c ab ac bc
  rw [ha,hb,hc] at yes
  exact yes intersections.2.2.2

end NumberFieldTwoTorsionV6.SplitReal
