module
public import ExpandersDiscrepancyAndTucker.EvtBranches
public import ExpandersDiscrepancyAndTucker.EvtExtremal
public import ExpandersDiscrepancyAndTucker.EvtThreshold

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
open Finset
namespace ExpandersDiscrepancyAndTucker.Events

variable {V : Type*} [DecidableEq V]

/-- Rooted graphs with room for an extra edge at the root. -/
structure Tree (d : ℕ) where
  verts : Type
  fin : Fintype verts
  deq : DecidableEq verts
  graph : Net verts
  root : verts
  degree : ∀ i, #(graph.adj i) ≤ d+1
  cap : #(graph.adj root) ≤ d

attribute [local instance] Tree.fin Tree.deq

abbrev leaf (d : ℕ) : Tree d where
  verts := Unit
  fin := inferInstance
  deq := inferInstance
  graph := ⟨fun _ => ∅, by simp, by simp⟩
  root := ()
  degree := by simp
  cap := by simp

variable {d : ℕ}

def branch (T : Tree d) : Tree d where
  verts := Option (Fin d × T.verts)
  fin := inferInstance
  deq := inferInstance
  graph := fork d T.graph T.root
  root := none
  degree := fork_degree d T.graph T.root T.degree T.cap
  cap := fork_root d T.graph T.root

noncomputable def regular (d : ℕ) : ℕ → Tree d
  | 0 => leaf d
  | n+1 => branch (regular d n)

def treeMass (T : Tree d) (c : ℝ) := poly T.graph (fun _ => c) univ

def bareMass (T : Tree d) (c : ℝ) := poly T.graph (fun _ => c) (univ.erase T.root)

theorem branchMass (T : Tree d) (c : ℝ) :
    treeMass (branch T) c = treeMass T c ^ d - c * bareMass T c ^ d :=
  fork_poly d T.graph T.root c

theorem branchBare (T : Tree d) (c : ℝ) : bareMass (branch T) c = treeMass T c ^ d := by
  change poly (fork d T.graph T.root) (fun _ => c) (univ.erase none) = _
  rw [fork_minus, forest_poly, card_univ, Fintype.card_fin]
  rfl

theorem leafBare (d : ℕ) (c : ℝ) : bareMass (leaf d) c = 1 := by
  change poly (leaf d).graph (fun _ => c) ((univ : Finset Unit).erase ()) = _
  rw [show (univ : Finset Unit).erase () = ∅ by ext; simp, poly_empty]

theorem leafMass (d : ℕ) (c : ℝ) : treeMass (leaf d) c = 1 - c := by
  have h := poly_insert (leaf d).graph (fun _ => c) (notMem_empty ())
  rw [poly_empty, empty_sdiff, poly_empty, mul_one,
    show insert () (∅ : Finset Unit) = univ by ext; simp] at h
  exact h

theorem envelope (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1-x) * x ^ d ≤ critical (d+1) := by
  have hd' : 0 < (d : ℝ) := by positivity
  let a := ((d : ℝ) + 1) * (1-x)
  let b := ((d : ℝ) + 1) * x / d
  have ha : 0 ≤ a := mul_nonneg (by positivity) (sub_nonneg.2 hx')
  have hb : 0 ≤ b := by unfold b; positivity
  have h : a * b^d ≤ 1 := by
    have ha' : a ≤ Real.exp (a-1) := by linarith [Real.add_one_le_exp (a-1)]
    have hb' : b ≤ Real.exp (b-1) := by linarith [Real.add_one_le_exp (b-1)]
    refine (mul_le_mul ha' (pow_le_pow_left₀ hb hb' d) (pow_nonneg hb d)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hz : a - 1 + d * (b-1) = 0 := by
      unfold a b
      field_simp
      ring
    rw [hz, Real.exp_zero]
  unfold critical
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel, pow_succ,
    le_div_iff₀ (by positivity)]
  unfold a b at h
  rw [div_pow] at h
  field_simp at h
  rw [mul_pow] at h
  linarith

theorem drops (hd : 1 ≤ d) {c x : ℝ} (hc : critical (d+1) < c)
    (hx : 0 < x) (hx' : x ≤ 1) :
    1 - c / (x^d) ≤ x - (c - critical (d+1)) := by
  have he := envelope hd hx.le hx'
  have h1 : x ^ d ≤ 1 := pow_le_one₀ hx.le hx'
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hc.le) (sub_nonneg.2 h1)]

theorem treeFailure (hd : 1 ≤ d) {c : ℝ} (hc : critical (d+1) < c) :
    ∃ n, treeMass (regular d n) c ≤ 0 := by
  by_contra! h
  have pos (n : ℕ) : 0 < bareMass (regular d n) c := by
    cases n with
    | zero => rw [regular, leafBare]; exact one_pos
    | succ n => rw [regular,branchBare]; exact pow_pos (h n) _
  let δ := c - critical (d+1)
  have hdlt : 0 < δ := sub_pos.2 hc
  have bound (n : ℕ) :
      treeMass (regular d n) c / bareMass (regular d n) c ≤ 1 - n * δ := by
    induction n with
    | zero =>
      have h0 := envelope hd (x := 1) zero_le_one le_rfl
      rw [regular,leafBare,leafMass]
      norm_num at h0 ⊢
      linarith
    | succ n ih =>
      have hu : treeMass (regular d n) c / bareMass (regular d n) c ≤ 1 :=
        ih.trans (sub_le_self _ (by positivity))
      have hdrop := drops hd hc (div_pos (h n) (pos n)) hu
      rw [regular,branchMass,branchBare,sub_div,div_self (pow_pos (h n) d).ne',
        Nat.cast_succ]
      rw [div_pow, div_div_eq_mul_div] at hdrop
      unfold δ at *
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  have hn' := (div_lt_iff₀ hdlt).1 hn
  linarith [bound n, div_pos (h n) (pos n)]

theorem treeObstruction (hd : 1 ≤ d) {c : ℝ} (hc : critical (d+1) < c) :
    ∃ n, ∃ L : Law (regular d n).verts (Finset (regular d n).verts),
      (∀ i, #((regular d n).graph.adj i) ≤ d+1) ∧
      dependency (regular d n).graph L ∧ (∀ i, hit L i ≤ c) ∧ clearMass L univ = 0 := by
  obtain ⟨n,hn⟩ := treeFailure hd hc
  have h0 : 0 ≤ c := by
    have h := envelope hd (x := 1) zero_le_one le_rfl
    norm_num at h
    linarith
  obtain ⟨L,hL⟩ := shearerConverse (regular d n).graph (fun _ => c) univ (fun _ => h0) hn
  exact ⟨n,L,(regular d n).degree,hL⟩

theorem lineCritical : critical 2 = 1 / 4 := by norm_num [critical]
theorem ternaryCritical : critical 3 = 4 / 27 := by norm_num [critical]

theorem pathLimit {c : ℝ} :
    (∀ n, 0 < treeMass (regular 1 n) c) ↔ c ≤ 1 / 4 := by
  constructor
  · intro h
    by_contra! he
    have h' : critical (1+1) < c := lineCritical.trans_lt he
    obtain ⟨n,hn⟩ := treeFailure le_rfl h'
    exact not_lt.2 hn (h n)
  · intro h n
    exact degreeThreshold (regular 1 n).graph (fun _ => c) (D := 2) le_rfl
      (regular 1 n).degree (fun _ => h.trans lineCritical.ge) univ

theorem pathClosed (n : ℕ) :
    treeMass (regular 1 n) (1/4) = ((n : ℝ) + 3) / 2^(n+2) ∧
    bareMass (regular 1 n) (1/4) = ((n : ℝ) + 2) / 2^(n+1) := by
  induction n with
  | zero => rw [regular,leafBare,leafMass]; norm_num
  | succ n ih =>
    rw [regular, branchMass, branchBare, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem starPolynomial (d : ℕ) (c : ℝ) :
    treeMass (regular d 1) c = (1-c)^d - c := by
  rw [regular, regular, branchMass, leafMass, leafBare, one_pow, mul_one]

theorem starObstruction {c : ℝ} (hc : 0 ≤ c) (h : (1-c)^d ≤ c) :
    ∃ L : Law (regular d 1).verts (Finset (regular d 1).verts),
      dependency (regular d 1).graph L ∧ (∀ i, hit L i ≤ c) ∧ clearMass L univ = 0 := by
  have hn : treeMass (regular d 1) c ≤ 0 := by rw [starPolynomial]; exact sub_nonpos.2 h
  exact shearerConverse _ (fun _ => c) univ (fun _ => hc) hn

def cliqueNet (m : ℕ) : Net (Fin m) where
  adj i := univ.erase i
  symm := by simp [ne_comm]
  self := by simp

theorem cliqueDegree (m : ℕ) (i : Fin m) : #((cliqueNet m).adj i) = m - 1 := by
  simp [cliqueNet, card_erase_of_mem]

theorem cliquePolynomial (m : ℕ) (p : Fin m → ℝ) (S : Finset (Fin m)) :
    poly (cliqueNet m) p S = 1 - ∑ i ∈ S, p i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have he : S \ (cliqueNet m).adj i = ∅ := by
      ext j
      simp [cliqueNet]
      grind
    rw [poly_insert _ _ hi, ih, he, poly_empty, sum_insert hi]
    ring

theorem cliqueBoundary {m : ℕ} (hm : 0 < m) :
    poly (cliqueNet m) (fun _ => 1/m) univ = 0 ∧
      ∃ L : Law (Fin m) (Finset (Fin m)), dependency (cliqueNet m) L ∧
        (∀ i, hit L i = 1 / m) ∧ clearMass L univ = 0 := by
  have h : (0 : ℝ) < m := by positivity
  have hz : poly (cliqueNet m) (fun _ => 1/m) univ = 0 := by
    rw [cliquePolynomial, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
      mul_one_div_cancel h.ne', sub_self]
  obtain ⟨L,hd,hi,hall⟩ := shearerSharp (cliqueNet m) (fun _ => 1/m)
    (fun _ => by positivity) (by
      intro T
      rw [cliquePolynomial, sum_const, nsmul_eq_mul, sub_nonneg, mul_one_div, div_le_one h]
      exact_mod_cast (card_le_univ T).trans (Fintype.card_fin m).le)
  exact ⟨hz,L,hd,hi,(hall _).trans hz⟩

theorem pairBoundary :
    poly (cliqueNet 2) (fun _ => 1/2) univ = 0 ∧
      ∃ L : Law (Fin 2) (Finset (Fin 2)), dependency (cliqueNet 2) L ∧
        (∀ i, hit L i = 1/2) ∧ clearMass L univ = 0 := by
  simpa using (cliqueBoundary (m := 2) (by decide))

theorem loneBoundary :
    poly (cliqueNet 1) (fun _ => 1) univ = 0 ∧
      ∃ L : Law (Fin 1) (Finset (Fin 1)), dependency (cliqueNet 1) L ∧
        (∀ i, hit L i = 1) ∧ clearMass L univ = 0 := by
  simpa using (cliqueBoundary (m := 1) (by decide))

end ExpandersDiscrepancyAndTucker.Events
