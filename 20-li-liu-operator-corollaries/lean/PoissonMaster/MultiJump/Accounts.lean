import PoissonMaster.EventBridge
import PoissonMaster.MultiJump.Factors
import PoissonMaster.MultiJump.Events

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Events
open EventMoments

def column (g : MatrixRows) : Row := coeff (readGram g).1 (readGram g).2

/-- Both the Gaussian mean and the polynomial coefficients use the same
square factors and the same state-dependent inverse packet transformation. -/
def ledger (k : ℚ) (shape : Vec) (u o : Row) (d : ℤ) (code : ℕ) : Table :=
  let f := prod [1,-1] (shape.map (·/100))
  let z := height (prod f f) 0
  let v := 12*height (prod f (shape.map (·/100))) 0/z
  let N := norm z
  let lo := av v 0
  let hi := av v 1
  let G := qform (List.zipWith (·*·) N hi) u + extraG N o
  let V := qform N u
  let E := extraE N f u o + (edges.map fun (i,r,j,n) =>
    let t : ℚ := N[r]! * (n:ℕ)*mu f j 0 * (u[i]!:ℚ) * (u[r]!:ℚ)
    min (t * lo[r]!) (t * hi[r]!)).sum
  ⟨labels,large,1/(scale:ℚ)^2,scale^2,65,column,payment N,
    coeff 0 [code],scale^2*unit*d,k*V+2*E,G⟩

theorem coeff_width (w : ℤ) (m : List ℕ) : (coeff w m).length = labels.length := by
  unfold coeff
  rw [List.length_map, ← noCollision.2.1, List.length_map]

theorem bill_eq (k : ℚ) (sh : Vec) (u o : Row) (d : ℤ) (code : ℕ)
    (ts : List (List ℕ)) (decode : (grams ts).map readGram = unpack ts) :
    let T := ledger k sh u o d code
    bill code d (unpack ts) = T.C/2*(T.units (grams ts):ℚ) := by
  intro T
  have eq : (unpack ts).map (fun (w,m) => coeff w m) = (grams ts).map T.coeff := by
    rw [← decode,List.map_map]
    rfl
  unfold bill
  rw [eq]
  change ((T.units (grams ts):ℚ)/(2*scale^2)) = 1/(scale:ℚ)^2/2*(T.units (grams ts):ℚ)
  generalize (T.units (grams ts):ℚ) = z
  ring

def accounts (b k : ℚ) (n : ℕ) (sh : Vec) (u o : Row) (d : ℤ)
    (code : ℕ) (ts : List (List ℕ)) : ℚ :=
  let T := ledger k sh u o d code
  b*(T.entry-(T.mean k (grams ts)+(d:ℚ)*unit*(n/10^8)+bill code d (unpack ts)))-T.energy

theorem score {b k : ℚ} {n : ℕ} {sh : Vec} {u o : Row} {d : ℤ}
    {D : ℚ} {gain fee : ℕ} (code : ℕ)
    (shape : shapeTest b k n sh u o d D gain fee = true) :
    let T := ledger k sh u o d code
    0 < d ∧ 0 < b*(T.entry-D-(fee:ℚ)*10^14-(d:ℚ)*unit*n/100000000)-T.energy := by
  intro T
  unfold shapeTest at shape
  obtain ⟨_,_,_,hd,_,_,_,_,_,_,hs⟩ := of_decide_eq_true shape
  exact ⟨hd, lt_of_le_of_lt (by positivity) hs⟩

theorem comparison {b k : ℚ} {n : ℕ} {sh : Vec} {u o : Row} {d : ℤ}
    {D : ℚ} {gain fee code : ℕ} {ts : List (List ℕ)}
    (shape : shapeTest b k n sh u o d D gain fee = true)
    (mass : massTest k sh u code ts D = true)
    (cert : gramTest code d ts fee = true)
    (hb : 0 < b) (L : Law) (q : ℝ)
    (hs : (ledger k sh u o d code).jointStates k rawKeys [] L q)
    (hf : (ledger k sh u o d code).formula b k L) :
    (accounts b k n sh u o d code ts:ℝ) +
      (b:ℝ)*((d:ℝ)*unit)*(((n/10^8:ℚ):ℝ)-q) ≤ 0 ∧
    0 < accounts b k n sh u o d code ts ∧ ((n/10^8:ℚ):ℝ) < q := by
  let T := ledger k sh u o d code
  have state := T.of_states k rawKeys [] L q raw_products raw_costs hs
  have z : T.scale ≠ 0 := by change scale^2 ≠ 0; decide
  have he : (d:ℚ)*unit = T.delta/T.scale := by
    change (d:ℚ)*unit = ((scale^2*unit*d:ℤ):ℚ)/((scale^2:ℤ):ℚ)
    push_cast
    norm_num [scale]
    ring
  unfold massTest at mass
  obtain ⟨p,m⟩ := (Bool.and_eq_true _ _).mp mass
  obtain ⟨a,dims⟩ := (Bool.and_eq_true _ _).mp p
  have decode := eq_of_beq ((Bool.and_eq_true _ _).mp a).2
  obtain ⟨hn,hm⟩ := of_decide_eq_true m
  have meanEq : T.mean k (grams ts) = D := by
    unfold Table.mean
    by_cases h : k = 2 <;> simp only [h, ite_true, ite_false] at hm ⊢ <;> exact hm
  have hw : ∀ g ∈ grams ts, ∀ r ∈ g, r.length = T.width := by
    intro g hg r hr
    exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp dims g hg) r hr)
  have hu : T.center.length = T.labels.length := coeff_width 0 [code]
  have ha : ∀ g ∈ grams ts, (T.coeff g).length = T.labels.length :=
    fun g _ => coeff_width (readGram g).1 (readGram g).2
  have h := T.balance b k (n/10^8) _ _ (grams ts) L q hb z state
    (by by_cases h : k = 2 <;> simpa only [h, ite_true, ite_false] using hn) hw hu ha
    (bill_eq k sh u o d code ts decode) he hf
  rw [Rat.cast_mul,Rat.cast_intCast,Rat.cast_intCast] at h
  obtain ⟨hd,sc⟩ := score code shape
  have pos : 0 < accounts b k n sh u o d code ts := by
    change 0 < b*(T.entry-(T.mean k (grams ts)+(d:ℚ)*unit*(n/10^8)+
      bill code d (unpack ts)))-T.energy
    rw [meanEq]
    apply sc.trans_le
    refine sub_le_sub ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hb.le
    have cost : bill code d (unpack ts) < (fee:ℚ)*10^14 := of_decide_eq_true cert
    linarith only [cost]
  refine ⟨h,pos,?_⟩
  have hpos : (0:ℝ) < (accounts b k n sh u o d code ts:ℝ) := Rat.cast_pos.mpr pos
  have hp : (0:ℝ) < unit := by norm_num [unit]
  by_contra! bad
  exact (add_pos_of_pos_of_nonneg hpos
    (mul_nonneg (by positivity) (sub_nonneg.mpr bad))).not_ge h

end PoissonMaster.MultiJump.Events
