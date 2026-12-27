/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucVertices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace FranklUnionClosedEntropy

def checkMixList (V : ℕ) (mx : List (ℕ × ℕ)) : Bool :=
  mx.all (fun p => decide (p.1 < 2 * V ∧ 0 < p.2)) &&
    (mx.foldl (fun acc p => acc + p.2) 0 == M_SCALE)

def evalMixVec (B : BandData) (mx : List (ℕ × ℕ)) : Vec4 :=
  mx.foldl (fun (acc : Vec4) (p : ℕ × ℕ) =>
    let v := B.vertBoth p.1
    (acc.1 + v.1 * p.2, acc.2.1 + v.2.1 * p.2, acc.2.2.1 + v.2.2.1 * p.2, acc.2.2.2 + v.2.2.2 * p.2))
    (0, 0, 0, 0)

def scaledCost (B : BandData) (i j : ℕ) : ℤ :=
  let a := (B.priceA i : ℤ)
  let f := (B.priceF i : ℤ)
  let g := (B.priceG i : ℤ)
  let y := (B.node j : ℤ)
  a * (2 * (G_SCALE : ℤ) * (UNIT : ℤ)) * (y - 608800) +
  f * (2 * (G_SCALE : ℤ)) * (B.eHi j + B.err j - (B.loNum : ℤ) * (GU_MILLI : ℤ)) +
  g * (2 * (G_SCALE : ℤ)) * ((B.hiNum : ℤ) * (GU_MILLI : ℤ) - B.eLo j)

def checkNodePair (B : BandData) (i j : ℕ) : Bool :=
  let mx := B.mix i j
  if !checkMixList B.V mx then false
  else
    let (t0, t1, t2, t3) := evalMixVec B mx
    if !(decide (0 < t0 ∧ 0 < t1 ∧ 0 < t2 ∧ 0 < t3)) then false
    else
      let x := B.node i
      let y := B.node j
      let c0 := x * y
      let c1 := x * (G_SCALE - y)
      let c2 := (G_SCALE - x) * y
      let c3 := (G_SCALE - x) * (G_SCALE - y)
      let logTerm (cnt val : ℕ) : ℤ := if cnt = 0 then 0 else (cnt : ℤ) * quicklogLo val M2_SCALE
      let logsInt : ℤ := logTerm c0 t0 + logTerm c1 t1 + logTerm c2 t2 + logTerm c3 t3
      let hxyInt : ℤ := hbLo (x * y) (G_SCALE * G_SCALE)
      let lhs : ℤ :=
        4 * (P_SCALE : ℤ) * logsInt +
        (G_SCALE : ℤ) * (P_SCALE : ℤ) * (B.eLo i + B.eLo j) +
        2 * (P_SCALE : ℤ) * hxyInt -
        3 * (G_SCALE : ℤ) * (P_SCALE : ℤ) * (B.err i + B.err j) -
        scaledCost B i j - scaledCost B j i
      let rhs : ℤ := (B.hiNum : ℤ) * (100000 : ℤ) * (UNIT : ℤ) * (P_SCALE : ℤ)
      decide (rhs ≤ lhs)

def checkInterval (B : BandData) (j : ℕ) : Bool :=
  let x := B.node j
  let y := B.node (j + 1)
  let t := B.tmid j
  if !(decide (x < y ∧ 0 < t ∧ t < M_SCALE)) then false
  else
    let tx : ℤ := -(x : ℤ) * quicklogLo t M_SCALE - ((G_SCALE - x : ℕ) : ℤ) * quicklogLo (M_SCALE - t) M_SCALE
    let ty : ℤ := -(y : ℤ) * quicklogLo t M_SCALE - ((G_SCALE - y : ℕ) : ℤ) * quicklogLo (M_SCALE - t) M_SCALE
    decide (tx - B.eLo j ≤ B.err j ∧ ty - B.eLo (j + 1) ≤ B.err (j + 1))

def checkNode (B : BandData) (k : ℕ) : Bool :=
  let x := B.node k
  decide (x ≤ G_SCALE ∧ 0 ≤ B.err k ∧ B.eLo k ≤ hbLo x G_SCALE ∧ hbHi x G_SCALE ≤ B.eHi k)

def checkVertPos (B : BandData) (v : ℕ) : Bool :=
  let (p, a, b, c) := B.vert v
  decide (0 < p ∧ 0 < a ∧ 0 < b ∧ 0 < c)

lemma foldl_add_init (mx : List (ℕ × ℕ)) (init : ℕ) :
    mx.foldl (fun acc p => acc + p.2) init = init + mx.foldl (fun acc p => acc + p.2) 0 := by
  induction mx generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + hd.2), ih hd.2]
      omega

lemma foldl_vec4_init (B : BandData) (mx : List (ℕ × ℕ)) (init : Vec4) (s : Fin 4) :
    vec4Get (mx.foldl (fun (acc : Vec4) (p : ℕ × ℕ) =>
      let v := B.vertBoth p.1
      (acc.1 + v.1 * p.2, acc.2.1 + v.2.1 * p.2, acc.2.2.1 + v.2.2.1 * p.2, acc.2.2.2 + v.2.2.2 * p.2))
      init) s =
    vec4Get init s + vec4Get (evalMixVec B mx) s := by
  induction mx generalizing init with
  | nil => simp [evalMixVec, vec4Get]; fin_cases s <;> simp
  | cons hd tl ih =>
      simp only [evalMixVec, List.foldl_cons] at ih ⊢
      rw [ih, ih (0 + (B.vertBoth hd.1).1 * hd.2, 0 + (B.vertBoth hd.1).2.1 * hd.2,
                  0 + (B.vertBoth hd.1).2.2.1 * hd.2, 0 + (B.vertBoth hd.1).2.2.2 * hd.2)]
      fin_cases s <;> simp only [vec4Get] <;> omega

noncomputable def denseWeight (B : BandData) (mx : List (ℕ × ℕ)) (idx : Fin (2 * B.V)) : ℝ :=
  ((mx.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 : ℕ) : ℝ) / (M_SCALE : ℝ)

lemma foldl_filter_add (mx : List (ℕ × ℕ)) (k : ℕ) (init : ℕ) :
    mx.foldl (fun acc p => if p.1 = k then acc + p.2 else acc) init =
    init + mx.foldl (fun acc p => if p.1 = k then acc + p.2 else acc) 0 := by
  induction mx generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      split_ifs
      · rw [ih (init + hd.2), ih hd.2]; omega
      · rw [ih init, ih 0]

lemma denseWeight_props (B : BandData) (mx : List (ℕ × ℕ))
    (hmx : checkMixList B.V mx = true) :
    (∀ idx : Fin (2 * B.V), 0 ≤ denseWeight B mx idx) ∧
    (∑ idx : Fin (2 * B.V), denseWeight B mx idx = 1) ∧
    (∀ s : Fin 4,
      ∑ idx : Fin (2 * B.V), denseWeight B mx idx * vec4ToReal (B.vertBoth idx.val) s =
        (vec4Get (evalMixVec B mx) s : ℝ) / (M2_SCALE : ℝ)) := by
  simp only [checkMixList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hmx
  rcases hmx with ⟨hall, hsumM⟩
  have hM : (0 : ℝ) < (M_SCALE : ℝ) := by norm_num [M_SCALE]
  have hM2 : (M2_SCALE : ℝ) = (M_SCALE : ℝ) * (M_SCALE : ℝ) := by norm_num [M2_SCALE, M_SCALE]
  have hsum_nat : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 < 2 * B.V) →
      ∑ idx : Fin (2 * B.V), l.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 =
        l.foldl (fun acc p => acc + p.2) 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
        intro hl
        have hhd : hd.1 < 2 * B.V := hl hd List.mem_cons_self
        have htl : ∀ p ∈ tl, p.1 < 2 * B.V := fun p hp => hl p (List.mem_cons_of_mem _ hp)
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_init tl hd.2]
        have hterm : ∀ idx : Fin (2 * B.V),
            tl.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) (if hd.1 = idx.val then hd.2 else 0) =
            (if hd.1 = idx.val then hd.2 else 0) +
              tl.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 := fun idx =>
          foldl_filter_add tl idx.val _
        simp_rw [hterm, Finset.sum_add_distrib, ih htl]
        have hsingle : ∑ idx : Fin (2 * B.V), (if hd.1 = idx.val then hd.2 else 0) = hd.2 := by
          let j : Fin (2 * B.V) := ⟨hd.1, hhd⟩
          have heq : ∀ idx : Fin (2 * B.V), (if hd.1 = idx.val then hd.2 else 0) =
              if idx = j then hd.2 else 0 := by
            intro idx; by_cases h : idx = j
            · subst h; simp [j]
            · have : hd.1 ≠ idx.val := fun he => h (Fin.ext he.symm)
              simp [h, this]
          simp_rw [heq]; simp
        rw [hsingle]
  have hvec_nat : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 < 2 * B.V) → ∀ s : Fin 4,
      ∑ idx : Fin (2 * B.V),
        l.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 * vec4Get (B.vertBoth idx.val) s =
      vec4Get (evalMixVec B l) s := by
    intro l
    induction l with
    | nil => intro _ s; simp [evalMixVec, vec4Get]; fin_cases s <;> simp
    | cons hd tl ih =>
        intro hl s
        have hhd : hd.1 < 2 * B.V := hl hd List.mem_cons_self
        have htl : ∀ p ∈ tl, p.1 < 2 * B.V := fun p hp => hl p (List.mem_cons_of_mem _ hp)
        simp only [List.foldl_cons, Nat.zero_add]
        have hterm : ∀ idx : Fin (2 * B.V),
            tl.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc)
              (if hd.1 = idx.val then hd.2 else 0) * vec4Get (B.vertBoth idx.val) s =
            (if hd.1 = idx.val then hd.2 * vec4Get (B.vertBoth idx.val) s else 0) +
            tl.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 *
              vec4Get (B.vertBoth idx.val) s := by
          intro idx
          rw [foldl_filter_add tl idx.val _, Nat.add_mul]
          split_ifs <;> simp
        simp_rw [hterm, Finset.sum_add_distrib, ih htl s]
        have hsingle : ∑ idx : Fin (2 * B.V),
            (if hd.1 = idx.val then hd.2 * vec4Get (B.vertBoth idx.val) s else 0) =
            vec4Get (B.vertBoth hd.1) s * hd.2 := by
          let j : Fin (2 * B.V) := ⟨hd.1, hhd⟩
          have heq : ∀ idx : Fin (2 * B.V),
              (if hd.1 = idx.val then hd.2 * vec4Get (B.vertBoth idx.val) s else 0) =
              if idx = j then vec4Get (B.vertBoth hd.1) s * hd.2 else 0 := by
            intro idx; by_cases h : idx = j
            · subst h; simp [j, Nat.mul_comm]
            · have : hd.1 ≠ idx.val := fun he => h (Fin.ext he.symm)
              simp [h, this]
          simp_rw [heq]; simp
        rw [hsingle]
        have heval : vec4Get (evalMixVec B (hd :: tl)) s =
            vec4Get ((B.vertBoth hd.1).1 * hd.2, (B.vertBoth hd.1).2.1 * hd.2,
                     (B.vertBoth hd.1).2.2.1 * hd.2, (B.vertBoth hd.1).2.2.2 * hd.2) s +
            vec4Get (evalMixVec B tl) s := by
          simpa only [evalMixVec, List.foldl_cons, Nat.zero_add] using
            foldl_vec4_init B tl
              ((B.vertBoth hd.1).1 * hd.2, (B.vertBoth hd.1).2.1 * hd.2,
               (B.vertBoth hd.1).2.2.1 * hd.2, (B.vertBoth hd.1).2.2.2 * hd.2) s
        rw [heval]
        fin_cases s <;> simp [vec4Get]
  refine ⟨fun idx => by unfold denseWeight; positivity, ?_, ?_⟩
  · unfold denseWeight
    rw [← Finset.sum_div]
    have h1 := hsum_nat mx (fun p hp => (hall p hp).1)
    rw [hsumM] at h1
    have hcast : (∑ idx : Fin (2 * B.V),
        ((mx.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 : ℕ) : ℝ)) = (M_SCALE : ℝ) := by
      exact_mod_cast h1
    rw [hcast, div_self hM.ne']
  · intro s
    unfold denseWeight vec4ToReal
    have hrew : ∀ idx : Fin (2 * B.V),
        ((mx.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 : ℕ) : ℝ) / (M_SCALE : ℝ) *
        ((vec4Get (B.vertBoth idx.val) s : ℕ) : ℝ) / (M_SCALE : ℝ) =
        (((mx.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 *
            vec4Get (B.vertBoth idx.val) s : ℕ) : ℝ)) / (M2_SCALE : ℝ) := by
      intro idx; rw [hM2]; push_cast; ring
    have hmul : ∀ idx : Fin (2 * B.V),
        ((mx.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 : ℕ) : ℝ) / (M_SCALE : ℝ) *
        (((vec4Get (B.vertBoth idx.val) s : ℕ) : ℝ) / (M_SCALE : ℝ)) =
        (((mx.foldl (fun acc p => if p.1 = idx.val then acc + p.2 else acc) 0 *
            vec4Get (B.vertBoth idx.val) s : ℕ) : ℝ)) / (M2_SCALE : ℝ) := by
      intro idx; rw [hM2]; push_cast; ring
    simp_rw [hmul, ← Finset.sum_div]
    congr 1
    exact_mod_cast hvec_nat mx (fun p hp => (hall p hp).1) s

end FranklUnionClosedEntropy
