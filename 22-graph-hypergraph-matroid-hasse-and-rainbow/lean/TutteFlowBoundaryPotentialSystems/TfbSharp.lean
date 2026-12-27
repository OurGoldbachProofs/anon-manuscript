import TutteFlowBoundaryPotentialSystems.TfbPetersen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def tetra : Network (Fin 4) (Fin 6) where
  src := ![0,1,2,0,1,2]
  tgt := ![1,2,0,3,3,3]

def wheelFive : Network (Fin 6) (Fin 10) where
  src := ![0,1,2,3,4,0,1,2,3,4]
  tgt := ![1,2,3,4,0,5,5,5,5,5]

theorem nz3_flip (a b c : ZMod 3) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (eq : b - a + c = 0) : b = -a := by
  revert eq nc nb na a b c
  decide

theorem nz3_ne_neg (a : ZMod 3) (ha : a ≠ 0) : a ≠ -a := by
  revert ha a
  decide

theorem tetra_connected : EdgeConnected tetra 3 := by
  intro s hi hj
  have h : allBits 4 (fun t => decide (mixed t → 3 ≤ cut tetra t)) = true := by
    decide +kernel
  exact (of_decide_eq_true (allBits_sound _ _ h s)) ⟨hi,hj⟩

theorem wheel_connected : EdgeConnected wheelFive 3 := by
  intro s hi hj
  have h : allBits 6 (fun t => decide (mixed t → 3 ≤ cut wheelFive t)) = true := by
    decide +kernel
  exact (of_decide_eq_true (allBits_sound _ _ h s)) ⟨hi,hj⟩

theorem tetra_no_three_mod : ¬ HasFlow tetra (ZMod 3) := by
  rintro ⟨f,n,h⟩
  have rows : boundary tetra f =
      ![f 0-f 2+f 3, f 1-f 0+f 4, f 2-f 1+f 5, -f 3-f 4-f 5] := by
    funext v
    fin_cases v <;> simp [boundary_apply, tetra, Fin.sum_univ_succ] <;> abel
  rw [rows] at h
  have a := nz3_flip _ _ _ (n 2) (n 0) (n 3) (congrFun h 0)
  have b := nz3_flip _ _ _ (n 0) (n 1) (n 4) (congrFun h 1)
  have c := nz3_flip _ _ _ (n 1) (n 2) (n 5) (congrFun h 2)
  rw [c, b, neg_neg] at a
  exact nz3_ne_neg _ (n 0) a

theorem k4_no_three_flow : ¬ IntegerFlow tetra 3 :=
  fun h => tetra_no_three_mod ((cyclic_integer_iff tetra).mpr h)

theorem wheel_no_three_mod : ¬ HasFlow wheelFive (ZMod 3) := by
  rintro ⟨f,n,h⟩
  have rows : boundary wheelFive f =
      ![f 0-f 4+f 5, f 1-f 0+f 6, f 2-f 1+f 7, f 3-f 2+f 8,
        f 4-f 3+f 9, -f 5-f 6-f 7-f 8-f 9] := by
    funext v
    fin_cases v <;> simp [boundary_apply, wheelFive, Fin.sum_univ_succ] <;> abel
  rw [rows] at h
  have a := nz3_flip _ _ _ (n 4) (n 0) (n 5) (congrFun h 0)
  have b := nz3_flip _ _ _ (n 0) (n 1) (n 6) (congrFun h 1)
  have c := nz3_flip _ _ _ (n 1) (n 2) (n 7) (congrFun h 2)
  have d := nz3_flip _ _ _ (n 2) (n 3) (n 8) (congrFun h 3)
  have e := nz3_flip _ _ _ (n 3) (n 4) (n 9) (congrFun h 4)
  rw [e, d, c, b, neg_neg, neg_neg] at a
  exact nz3_ne_neg _ (n 0) a

theorem w5_no_three_flow : ¬ IntegerFlow wheelFive 3 :=
  fun h => wheel_no_three_mod ((cyclic_integer_iff wheelFive).mpr h)

def cliqueRing : Network (Fin 12) (Fin 24) where
  src := ![0,0,0,1,1,2,2,3, 4,4,4,5,5,6,6,7, 8,8,8,9,9,10,10,11]
  tgt := ![1,2,3,2,3,3,4,5, 5,6,7,6,7,7,8,9, 9,10,11,10,11,11,0,1]

def onePort (a : ZMod 3) : ℕ := if a = 1 then 1 else 0

theorem ports_at_vertex :
    ∀ a b c d : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a+b+c+d = 1 →
      onePort a + onePort b + onePort c + onePort d = 1 ∨
      (onePort a = 1 ∧ onePort b = 1 ∧ onePort c = 1 ∧ onePort d = 1) := by
  decide +kernel

theorem ports_opposite : ∀ a : ZMod 3, a ≠ 0 → onePort a + onePort (-a) = 1 := by
  decide

theorem block_count :
    ∀ a : ZMod 3, a ≠ 0 → ∀ b : ZMod 3, b ≠ 0 →
    ∀ c : ZMod 3, c ≠ 0 → ∀ i : ZMod 3, i ≠ 0 → a+b+c-i = 1 →
    ∀ d : ZMod 3, d ≠ 0 → ∀ e : ZMod 3, e ≠ 0 →
    ∀ j : ZMod 3, j ≠ 0 → d+e-a-j = 1 →
    ∀ f : ZMod 3, f ≠ 0 → ∀ g : ZMod 3, g ≠ 0 → f+g-b-d = 1 →
    ∀ h : ZMod 3, h ≠ 0 → h-c-e-f = 1 →
      onePort g + onePort h + 1 = onePort i + onePort j := by
  intro a na b nb c nc i ni ai d nd e ne j nj dj f nf g ng fg h nh hh
  have p := ports_at_vertex a b c (-i) na nb nc (neg_ne_zero.mpr ni)
    (by simpa only [sub_eq_add_neg] using ai)
  have q := ports_at_vertex d e (-a) (-j) nd ne (neg_ne_zero.mpr na) (neg_ne_zero.mpr nj)
    (by simpa only [sub_eq_add_neg] using dj)
  have r := ports_at_vertex f g (-b) (-d) nf ng (neg_ne_zero.mpr nb) (neg_ne_zero.mpr nd)
    (by simpa only [sub_eq_add_neg] using fg)
  have s := ports_at_vertex h (-c) (-e) (-f) nh (neg_ne_zero.mpr nc)
    (neg_ne_zero.mpr ne) (neg_ne_zero.mpr nf) (by simpa only [sub_eq_add_neg] using hh)
  have := ports_opposite a na
  have := ports_opposite b nb
  have := ports_opposite c nc
  have := ports_opposite d nd
  have := ports_opposite e ne
  have := ports_opposite f nf
  have := ports_opposite i ni
  have := ports_opposite j nj
  omega

def ringRows (f : Fin 24 → ZMod 3) : Fin 12 → ZMod 3 :=
  ![f 0+f 1+f 2-f 22, f 3+f 4-f 0-f 23, f 5+f 6-f 1-f 3, f 7-f 2-f 4-f 5,
    f 8+f 9+f 10-f 6, f 11+f 12-f 8-f 7, f 13+f 14-f 9-f 11, f 15-f 10-f 12-f 13,
    f 16+f 17+f 18-f 14, f 19+f 20-f 16-f 15,
    f 21+f 22-f 17-f 19, f 23-f 18-f 20-f 21]

theorem ring_rows (f : Fin 24 → ZMod 3) : boundary cliqueRing f = ringRows f := by
  funext v
  fin_cases v <;> simp [boundary_apply, cliqueRing, ringRows, Fin.sum_univ_succ] <;> abel

theorem clique_ring_infeasible : ¬Realizes cliqueRing (fun _ => (1 : ZMod 3)) := by
  rintro ⟨f,n,h⟩
  rw [ring_rows] at h
  have first := block_count _ (n 0) _ (n 1) _ (n 2) _ (n 22) (congrFun h 0)
    _ (n 3) _ (n 4) _ (n 23) (congrFun h 1)
    _ (n 5) _ (n 6) (congrFun h 2) _ (n 7) (congrFun h 3)
  have second := block_count _ (n 8) _ (n 9) _ (n 10) _ (n 6) (congrFun h 4)
    _ (n 11) _ (n 12) _ (n 7) (congrFun h 5)
    _ (n 13) _ (n 14) (congrFun h 6) _ (n 15) (congrFun h 7)
  have third := block_count _ (n 16) _ (n 17) _ (n 18) _ (n 14) (congrFun h 8)
    _ (n 19) _ (n 20) _ (n 15) (congrFun h 9)
    _ (n 21) _ (n 22) (congrFun h 10) _ (n 23) (congrFun h 11)
  omega

theorem clique_ring_not_connected_group : ¬GroupConnected cliqueRing (ZMod 3) := by
  intro h
  apply clique_ring_infeasible
  apply h
  decide

def k4Cost (a b c d : Bool) : ℕ :=
  changeCost a b + changeCost a c + changeCost a d +
  changeCost b c + changeCost b d + changeCost c d

theorem k4Cost_split : ∀ a b c d : Bool,
    (a = b ∧ b = c ∧ c = d) ∨ 3 ≤ k4Cost a b c d := by decide

theorem zeroCost : ∀ a b : Bool, changeCost a b = 0 → a = b := by decide

theorem triangleCost : ∀ a b c : Bool,
    changeCost a b + changeCost b c + changeCost c a < 2 → a = b ∧ b = c := by
  decide

theorem ringCost (a b c d e f g h i j k l : Bool) (small :
    k4Cost a b c d + changeCost c e + changeCost d f +
    k4Cost e f g h + changeCost g i + changeCost h j +
    k4Cost i j k l + changeCost k a + changeCost l b < 4) :
    a = b ∧ b = c ∧ c = d ∧ d = e ∧ e = f ∧ f = g ∧ g = h ∧
      h = i ∧ i = j ∧ j = k ∧ k = l := by
  have h1 := k4Cost_split a b c d
  have h2 := k4Cost_split e f g h
  have h3 := k4Cost_split i j k l
  have zero (x y : Bool) : changeCost x y = 0 → x = y := zeroCost x y
  have tr := triangleCost a e i
  by_cases split : 3 ≤ k4Cost a b c d + k4Cost e f g h + k4Cost i j k l
  · have ce := zero c e (by omega)
    have df := zero d f (by omega)
    have gi := zero g i (by omega)
    have hj := zero h j (by omega)
    have ka := zero k a (by omega)
    have lb := zero l b (by omega)
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> grind
  · have eq1 := h1.resolve_right (by omega)
    have eq2 := h2.resolve_right (by omega)
    have eq3 := h3.resolve_right (by omega)
    grind

theorem clique_ring_four_connected : EdgeConnected cliqueRing 4 := by
  rintro s ⟨u,hu⟩ ⟨v,hv⟩
  by_contra! ht
  have h := ringCost (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
    (s 8) (s 9) (s 10) (s 11) (by
      simp [cut, cliqueRing, Fin.sum_univ_succ] at ht
      simp only [k4Cost, changeCost, add_assoc]
      exact ht)
  have hc (x : Fin 12) : s x = s 0 := by
    fin_cases x <;> grind
  rw [hc] at hu hv
  simp [hu] at hv

end Tfb
