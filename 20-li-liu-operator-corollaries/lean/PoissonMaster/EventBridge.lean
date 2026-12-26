import PoissonMaster.EventLedger
import PoissonMaster.JointMargins
import PoissonMaster.MultiPacket.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

namespace PoissonMaster.SOS.Joint
open EventMoments

def ledger (k : ℚ) (shape : List ℚ) (u : Row) (o d : ℤ) : Table :=
  let q := shape.map (·/100)
  let f := prod [1,-1] q
  let w : List ℚ := [3/16,1/16]
  let μ := integ (prod w f)
  let z := integ (prod w (prod f f))
  let hi := 4*integ (prod w (prod f q))/z
  let lo := av hi 0
  let up := av hi 1
  let m := norm z
  let V := qform m u
  let G := qform (List.zipWith (·*·) m up) u + 4/45*((o:ℚ)/unit)^2
  let slope := integ (prod w (prod f [1/4,1/3,1/12]))
  let E := ((links μ).map fun (i,j,t) =>
    let v := t*m[j]!*u[i]!*u[j]!
    min (v*lo[j]!) (v*up[j]!)).sum
  let L := (E + o*(-5/576*(u[1]!:ℚ)-11/576*(u[3]!:ℚ)+slope*u[8]!))/(unit:ℚ)^2
  ⟨totals, high, 7/(16*unit^2), 16*unit^2, 10, coefficients,
    fun g => (g.map (qform m)).sum, squares u, 16*unit*d, k*V+2*L, G⟩

theorem coeff_width (gs : Gram) : (coefficients gs).length = totals.length := by
  apply length_fold
  · exact List.length_map _
  intro v hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact List.length_map _

theorem fee_eq (k : ℚ) (sh : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram) :
    let T := ledger k sh u o d
    fee u d gs = T.C/2*(T.units gs:ℚ) := by
  intro T
  change 7*(T.units gs:ℚ)/(32*(unit:ℚ)^2) = 7/(16*(unit:ℚ)^2)/2*(T.units gs:ℚ)
  generalize (T.units gs:ℚ) = v
  ring

theorem account_eq (b k : ℚ) (n : ℕ) (sh : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram) :
    let T := ledger k sh u o d
    (accounts b k n sh u o d gs).2 = b*(T.entry -
      (T.mean k gs + (d:ℚ)/unit*((n:ℚ)/10^7) + fee u d gs)) - T.energy := by
  intro T
  rw [← mul_div_assoc ((d:ℚ)/unit)]
  unfold accounts Table.mean
  simp only [beq_iff_eq]
  rfl

theorem comparison {b k : ℚ} {n : ℕ} {sh : List ℚ} {u : Row} {o d : ℤ} {gs : List Gram}
    (pass : test b k n sh u o d gs = true) (hb : 0 < b) (L : Law) (q : ℝ)
    (hs : (ledger k sh u o d).hypothesis k L q)
    (hf : (ledger k sh u o d).formula b k L) :
    ((accounts b k n sh u o d gs).2:ℝ) +
        (b:ℝ)*d/(unit:ℝ)*(((n/10^7:ℚ):ℝ)-q) ≤ 0 := by
  let T := ledger k sh u o d
  rw [test] at pass
  obtain ⟨dims,ok⟩ := (Bool.and_eq_true _ _).mp pass
  have hn := (of_decide_eq_true ok).1
  have hw : ∀ g ∈ gs, ∀ r ∈ g, r.length = T.width := by
    intro g hg r hr
    have hh := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp dims g hg)).2
    exact eq_of_beq (List.all_eq_true.mp hh r hr)
  have hz : T.scale ≠ 0 := by change 16*unit^2 ≠ 0; decide
  have hu : T.center.length = T.labels.length := List.length_map _
  have ha : ∀ g ∈ gs, (T.coeff g).length = T.labels.length := fun g _ => coeff_width g
  have hd : (d:ℚ)/unit = T.delta/T.scale := by
    change (d:ℚ)/unit = ((16*unit*d:ℤ):ℚ)/((16*unit^2:ℤ):ℚ)
    push_cast
    norm_num [unit]
    ring
  have h := T.balance b k (n/10^7) _ _ gs L q hb hz hs hn hw hu ha (fee_eq k sh u o d gs) hd hf
  rw [account_eq,mul_div_assoc (b:ℝ)]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast] at h
  exact h

theorem event_extract {b k p : ℚ} (h : Certificate b k p) (hb : 0 < b) :
    ∃ (n : ℕ) (sh : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram),
      test b k n sh u o d gs = true ∧ p = n/10^7 ∧
      ∀ (L : Law) (q : ℝ), (ledger k sh u o d).hypothesis k L q →
        (ledger k sh u o d).formula b k L → (p:ℝ) < q := by
  obtain ⟨n,sh,u,o,d,gs,t,e,_,h'⟩ := extract h hb
  refine ⟨n,sh,u,o,d,gs,t,e,fun L q hs hf => h' q ?_⟩
  rw [e]
  exact comparison t hb L q hs hf

end PoissonMaster.SOS.Joint

namespace PoissonMaster.MultiPacket.Events
open EventMoments

def ledger (k : ℚ) (shape : Vec) (coeffs o : Row) (d : ℤ) : Table :=
  let q := shape.map (·/100)
  let f := prod [1,-1] q
  let z := height (prod f f) 0
  let v := 8*height (prod f q) 0/z
  let N := norm z
  let lo := av v 0
  let hi := av v 1
  let G := qform (List.zipWith (·*·) N hi) coeffs + extraG N o
  let V := qform N coeffs
  let E := extraE N f coeffs o + (edges.map fun (i,r,j,n) =>
    let t : ℚ := N[r]! * (n:ℕ)*mu f j 0 * (coeffs[i]!:ℚ) * (coeffs[r]!:ℚ)
    min (t * lo[r]!) (t * hi[r]!)).sum
  ⟨labels,large,2/(scale:ℚ)^2,scale^2,21,coeff,fun g => (g.map (qform N)).sum,
    coeff [coeffs],scale^2*unit*d,k*V+2*E,G⟩

theorem square_width (u : Row) (hu : u.length = 21) : (squares u).length = labels.length := by
  match u with
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] => rfl
  | []
  | [_]
  | [_,_]
  | [_,_,_]
  | [_,_,_,_]
  | [_,_,_,_,_]
  | [_,_,_,_,_,_]
  | [_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_]
  | _::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_ => simp at hu

theorem coeff_width (gs : MatrixRows) (h : ∀ u ∈ gs, u.length = 21) :
    (coeff gs).length = labels.length := by
  apply length_fold
  · exact List.length_map _
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact square_width u (h _ hu)

theorem bill_eq (k : ℚ) (sh : Vec) (u o : Row) (d : ℤ) (gs : List MatrixRows) :
    let T := ledger k sh u o d
    bill u d gs = T.C/2*(T.units gs:ℚ) := by
  intro T
  have factor (r : ℕ) : 2/(scale:ℚ)^2/2*(r:ℚ) = r/(scale:ℚ)^2 := by ring
  change bill u d gs = 2/(scale:ℚ)^2/2*(T.units gs:ℚ)
  rw [factor]
  unfold bill Table.units
  change _ = ((match gs.map coeff with
    | [a,b,c,e] => 2*(residual a c (coeff [u]) d + residual b e (coeff [u]) d) +
        unknown a b (coeff [u])
    | [a,c] => 2*residual a c (coeff [u]) d
    | _ => 0 : ℕ):ℚ)/(scale:ℚ)^2
  dsimp only
  generalize gs.map coeff = xs
  match xs with
  | [a,b,c,e] => simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  | [a,c] => simp only [Nat.cast_mul,Nat.cast_ofNat]
  | [] | [_] | [_,_,_] | _::_::_::_::_::_ => simp

def accounts (b k : ℚ) (n : ℕ) (sh : Vec) (u o : Row) (d : ℤ) (gs : List MatrixRows) : ℚ :=
  let T := ledger k sh u o d
  b*(T.entry-T.mean k gs-bill u d gs-(d:ℚ)*unit*n/100000000)-T.energy

theorem comparison {b k : ℚ} {n : ℕ} {sh : Vec} {u o : Row} {d : ℤ} {gs : List MatrixRows}
    (pass : test b k n sh u o d gs = true) (hb : 0 < b) (L : Law) (q : ℝ)
    (hs : (ledger k sh u o d).hypothesis k L q)
    (hf : (ledger k sh u o d).formula b k L) :
    (accounts b k n sh u o d gs:ℝ) + (b:ℝ)*((d:ℝ)*unit)*(((n/10^8:ℚ):ℝ)-q) ≤ 0 ∧
    ((n/10^8:ℚ):ℝ) < q := by
  let T := ledger k sh u o d
  rw [test] at pass
  obtain ⟨dims,ok⟩ := (Bool.and_eq_true _ _).mp pass
  obtain ⟨hn,hu,_,_,hd,_,_,_,_,_,hm⟩ := of_decide_eq_true ok
  have hw : ∀ g ∈ gs, ∀ r ∈ g, r.length = T.width := by
    intro g hg r hr
    have hh := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp dims g hg)).2
    exact eq_of_beq (List.all_eq_true.mp hh r hr)
  have hz : T.scale ≠ 0 := by change scale^2 ≠ 0; decide
  have hu' : T.center.length = T.labels.length := coeff_width [u] (by simpa using hu)
  have ha : ∀ g ∈ gs, (T.coeff g).length = T.labels.length := by
    intro g hg
    exact coeff_width g (hw g hg)
  have he : (d:ℚ)*unit = T.delta/T.scale := by
    change (d:ℚ)*unit = ((scale^2*unit*d:ℤ):ℚ)/((scale^2:ℤ):ℚ)
    push_cast
    norm_num [scale]
    ring
  have h := T.balance b k (n/10^8) _ _ gs L q hb hz hs hn hw hu' ha (bill_eq k sh u o d gs) he hf
  have eq : accounts b k n sh u o d gs =
      b*(T.entry-(T.mean k gs+(d:ℚ)*unit*(n/10^8)+bill u d gs))-T.energy := by
    change b*(T.entry-T.mean k gs-bill u d gs-(d:ℚ)*unit*n/100000000)-T.energy = _
    ring
  rw [← eq,Rat.cast_mul,Rat.cast_intCast,Rat.cast_intCast] at h
  refine ⟨h,?_⟩
  change 10000000000000000000 < accounts b k n sh u o d gs at hm
  have pos : (0:ℝ) < (accounts b k n sh u o d gs:ℝ) :=
    Rat.cast_pos.mpr (lt_trans (by norm_num) hm)
  have hp : (0:ℝ) < unit := by norm_num [unit]
  by_contra! bad
  exact (add_pos_of_pos_of_nonneg pos
    (mul_nonneg (by positivity) (sub_nonneg.mpr bad))).not_ge h

end PoissonMaster.MultiPacket.Events
