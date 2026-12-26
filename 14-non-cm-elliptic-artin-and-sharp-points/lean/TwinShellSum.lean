import ColourIntervals
import ColourStripLeft
import ColourStripRight
import ColourSmallDual
import ColourShortPrimal
import ColourInterior

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

namespace TwinShellSum
open ColourIntervals ColourChart Real
open ColourStripLeft ColourStripRight ColourSmallDual ColourShortPrimal ColourInterior

-- Each entry denotes one polynomial on one half-open interval.
abbrev Tile := Pol × ℤ × ℤ
def Valid (t : Tile) : Prop := Holds t.1 t.2.1 t.2.2
def All : List Tile → Prop
  | [] => True
  | t::u => Valid t ∧ All u

theorem member {L : List Tile} (h : All L) {t : Tile} (ht : t ∈ L) : Valid t := by
  induction L with
  | nil => simp at ht
  | cons a L ih =>
    rw [All] at h
    rcases List.mem_cons.mp ht with rfl|hh
    · exact h.1
    · exact ih h.2 hh

-- The two Taylor endpoints and the rational approximation may leave positive slack.
inductive Cone (L : List Tile) : ℝ → Prop
  | slack {x : ℝ} (hx : 0 ≤ x) : Cone L x
  | sample {p : Pol} {a b : ℤ} {x : ℝ}
      (mem : (p,a,b) ∈ L) (ha : a ≤ 10000*x) (hb : b = 0 ∨ 10000*x < b) :
      Cone L (ev x p)
  | add {x y : ℝ} (hx : Cone L x) (hy : Cone L y) : Cone L (x+y)
  | scale {x y : ℝ} (hx : 0 ≤ x) (hy : Cone L y) : Cone L (x*y)

theorem positive {L : List Tile} (h : All L) {x : ℝ} (hc : Cone L x) : 0 ≤ x := by
  induction hc with
  | slack hx => exact hx
  | sample hm ha hb => exact member h hm _ ha hb
  | add _ _ ix iy => exact add_nonneg ix iy
  | scale hx _ iy => exact mul_nonneg hx iy

-- H is the summed mandatory payment, U the joint angular correction.
def Inputs (e : ℝ) (L : List Tile) (w : Pol) (l h j : ℤ) : Prop :=
  ∃ (A B p q H U : ℝ) (f u v : ℕ → ℝ),
    e = π^4/6*(3/4+A+B) ∧
    initial (series 1 0 w)/(20922789888000*10^26 : ℝ)+p =
      initial (series (-1) 0 w)/(20922789888000*10^26 : ℝ)+q ∧
    HasSum f (A-p+B+q) ∧ HasSum u U ∧ HasSum v H ∧
    U ≤ 72*(l/10^26) ∧ 2*((h : ℝ)+j)/10^26 ≤ H ∧
    ∀ i, Cone L (f i + u i - v i)

theorem price (w : Pol) (l h j : ℤ) (ok : target w l h j = true) :
    (15254:ℝ)/1000 < π^4/6*(3/4 +
      initial (series (-1) 0 w)/(20922789888000*10^26 : ℝ) -
      initial (series 1 0 w)/(20922789888000*10^26 : ℝ) +
      2*((h:ℝ)+j)/10^26 - 72*(l/10^26)) := by
  let q := initial (series (-1) 0 w) - initial (series 1 0 w)
  have r : (15254*6*10^44*4*20922789888000*10^26 : ℤ) <
      1000*314159265358^4*(3*20922789888000*10^26+4*q + 4*20922789888000*(2*(h+j)-72*l)) :=
    of_decide_eq_true ok
  have v : (15254*6*10^44*4*20922789888000*10^26 : ℝ) <
      1000*314159265358^4*(3*20922789888000*10^26+4*q +
        4*20922789888000*(2*((h:ℝ)+j)-72*l)) := by exact_mod_cast r
  let b : ℝ := 3/4 + initial (series (-1) 0 w)/(20922789888000*10^26 : ℝ) -
      initial (series 1 0 w)/(20922789888000*10^26 : ℝ) +
      2*((h:ℝ)+j)/10^26 - 72*(l/10^26)
  have t : (15254:ℝ)/1000 < (314159265358/10^11)^4/6*b := by
    unfold b
    unfold q at v
    rw [Int.cast_sub] at v
    linarith only [v]
  have hp : (314159265358:ℝ)/10^11 < π := by linarith only [Real.pi_gt_d20]
  have hb : 0 < b := by linarith only [t]
  exact t.trans_le (by change _ ≤ π^4/6*b; gcongr)

theorem fromData {e : ℝ} {L : List Tile} {w : Pol} {l h j : ℤ}
    (ok : target w l h j = true) (cert : All L) (hs : Inputs e L w l h j) :
    (15254:ℝ)/1000 < e := by
  obtain ⟨A,B,p,q,H,U,f,u,v,he,hp,hf,hu,hv,hU,hH,hi⟩ := hs
  have htot : H ≤ A-p+B+q+U := hasSum_le
    (fun i => sub_nonneg.mp (positive cert (hi i))) hv (hf.add hu)
  rw [he]
  apply (price _ _ _ _ ok).trans_le
  exact mul_le_mul_of_nonneg_left (by linarith only [hp,hU,hH,htot]) (by positivity)
theorem piece_seg0Ax0A : Valid (qseg0Ax0,0,37000) := bounded seg0Ax0A (by decide)
theorem piece_seg0Ax1A : Valid (base0A,37000,200000) := bounded seg0Ax1A (by decide)
theorem piece_seg0Ax2A : Valid (base0A,200000,600000) := bounded seg0Ax2A (by decide)
theorem piece_tail0A : Valid (base0A,600000,0) := ray tail0A
theorem piece_seg0Bx0A : Valid (base0B,0,200000) := bounded seg0Bx0A (by decide)
theorem piece_seg0Bx1A : Valid (base0B,200000,600000) := bounded seg0Bx1A (by decide)
theorem piece_tail0B : Valid (base0B,600000,0) := ray tail0B

def tiles0 : List Tile := [
  (qseg0Ax0,0,37000),
  (base0A,37000,200000),
  (base0A,200000,600000),
  (base0A,600000,0),
  (base0B,0,200000),
  (base0B,200000,600000),
  (base0B,600000,0)]
theorem piece_seg1Ax0A : Valid (base1A,0,200000) := bounded seg1Ax0A (by decide)
theorem piece_seg1Ax1A : Valid (base1A,200000,600000) := bounded seg1Ax1A (by decide)
theorem piece_tail1A : Valid (base1A,600000,0) := ray tail1A
theorem piece_seg1Bx0A : Valid (qseg1Bx0,0,33000) := bounded seg1Bx0A (by decide)
theorem piece_seg1Bx1A : Valid (base1B,33000,200000) := bounded seg1Bx1A (by decide)
theorem piece_seg1Bx2A : Valid (base1B,200000,600000) := bounded seg1Bx2A (by decide)
theorem piece_tail1B : Valid (base1B,600000,0) := ray tail1B

def tiles1 : List Tile := [
  (base1A,0,200000),
  (base1A,200000,600000),
  (base1A,600000,0),
  (qseg1Bx0,0,33000),
  (base1B,33000,200000),
  (base1B,200000,600000),
  (base1B,600000,0)]
theorem piece_seg2Ax0A : Valid (qseg2Ax0,37000,50875) := bounded seg2Ax0A (by decide)
theorem piece_seg2Ax0B : Valid (qseg2Ax0,50875,55500) := bounded seg2Ax0B (by decide)
theorem piece_seg2Ax0C : Valid (qseg2Ax0,55500,60125) := bounded seg2Ax0C (by decide)
theorem piece_seg2Ax0D : Valid (qseg2Ax0,60125,69375) := bounded seg2Ax0D (by decide)
theorem piece_seg2Ax0E : Valid (qseg2Ax0,69375,72843) := bounded seg2Ax0E (by decide)
theorem piece_seg2Ax0F : Valid (qseg2Ax0,72843,74000) := bounded seg2Ax0F (by decide)
theorem piece_seg2Ax1A : Valid (qseg2Ax1,37000,74000) := bounded seg2Ax1A (by decide)
theorem piece_seg2Ax2A : Valid (base2A,74000,200000) := bounded seg2Ax2A (by decide)
theorem piece_seg2Ax3A : Valid (base2A,200000,600000) := bounded seg2Ax3A (by decide)
theorem piece_tail2A : Valid (base2A,600000,0) := ray tail2A
theorem piece_seg2Bx0A : Valid (qseg2Bx0,33000,38000) := bounded seg2Bx0A (by decide)
theorem piece_seg2Bx1A : Valid (qseg2Bx1,33000,38000) := bounded seg2Bx1A (by decide)
theorem piece_seg2Bx2A : Valid (qseg2Bx2,38000,53750) := bounded seg2Bx2A (by decide)
theorem piece_seg2Bx2B : Valid (qseg2Bx2,53750,59000) := bounded seg2Bx2B (by decide)
theorem piece_seg2Bx2C : Valid (qseg2Bx2,59000,64250) := bounded seg2Bx2C (by decide)
theorem piece_seg2Bx2D : Valid (qseg2Bx2,64250,66000) := bounded seg2Bx2D (by decide)
theorem piece_seg2Bx3A : Valid (qseg2Bx3,38000,66000) := bounded seg2Bx3A (by decide)
theorem piece_seg2Bx4A : Valid (base2B,66000,200000) := bounded seg2Bx4A (by decide)
theorem piece_seg2Bx5A : Valid (base2B,200000,600000) := bounded seg2Bx5A (by decide)
theorem piece_tail2B : Valid (base2B,600000,0) := ray tail2B

def tiles2 : List Tile := [
  (qseg2Ax0,37000,50875),
  (qseg2Ax0,50875,55500),
  (qseg2Ax0,55500,60125),
  (qseg2Ax0,60125,69375),
  (qseg2Ax0,69375,72843),
  (qseg2Ax0,72843,74000),
  (qseg2Ax1,37000,74000),
  (base2A,74000,200000),
  (base2A,200000,600000),
  (base2A,600000,0),
  (qseg2Bx0,33000,38000),
  (qseg2Bx1,33000,38000),
  (qseg2Bx2,38000,53750),
  (qseg2Bx2,53750,59000),
  (qseg2Bx2,59000,64250),
  (qseg2Bx2,64250,66000),
  (qseg2Bx3,38000,66000),
  (base2B,66000,200000),
  (base2B,200000,600000),
  (base2B,600000,0)]
theorem piece_seg3Ax0A : Valid (qseg3Ax0,37000,38000) := bounded seg3Ax0A (by decide)
theorem piece_seg3Ax1A : Valid (qseg3Ax1,37000,38000) := bounded seg3Ax1A (by decide)
theorem piece_seg3Ax2A : Valid (qseg3Ax2,38000,51500) := bounded seg3Ax2A (by decide)
theorem piece_seg3Ax2B : Valid (qseg3Ax2,51500,53750) := bounded seg3Ax2B (by decide)
theorem piece_seg3Ax2C : Valid (qseg3Ax2,53750,65000) := bounded seg3Ax2C (by decide)
theorem piece_seg3Ax2D : Valid (qseg3Ax2,65000,71750) := bounded seg3Ax2D (by decide)
theorem piece_seg3Ax2E : Valid (qseg3Ax2,71750,74000) := bounded seg3Ax2E (by decide)
theorem piece_seg3Ax3A : Valid (qseg3Ax3,38000,74000) := bounded seg3Ax3A (by decide)
theorem piece_seg3Ax4A : Valid (base3A,74000,200000) := bounded seg3Ax4A (by decide)
theorem piece_seg3Ax5A : Valid (base3A,200000,600000) := bounded seg3Ax5A (by decide)
theorem piece_tail3A : Valid (base3A,600000,0) := ray tail3A
theorem piece_seg3Bx0A : Valid (qseg3Bx0,38000,49875) := bounded seg3Bx0A (by decide)
theorem piece_seg3Bx0B : Valid (qseg3Bx0,49875,52250) := bounded seg3Bx0B (by decide)
theorem piece_seg3Bx0C : Valid (qseg3Bx0,52250,61750) := bounded seg3Bx0C (by decide)
theorem piece_seg3Bx0D : Valid (qseg3Bx0,61750,71250) := bounded seg3Bx0D (by decide)
theorem piece_seg3Bx0E : Valid (qseg3Bx0,71250,76000) := bounded seg3Bx0E (by decide)
theorem piece_seg3Bx1A : Valid (qseg3Bx1,38000,76000) := bounded seg3Bx1A (by decide)
theorem piece_seg3Bx2A : Valid (base3B,76000,200000) := bounded seg3Bx2A (by decide)
theorem piece_seg3Bx3A : Valid (base3B,200000,600000) := bounded seg3Bx3A (by decide)
theorem piece_tail3B : Valid (base3B,600000,0) := ray tail3B

def tiles3 : List Tile := [
  (qseg3Ax0,37000,38000),
  (qseg3Ax1,37000,38000),
  (qseg3Ax2,38000,51500),
  (qseg3Ax2,51500,53750),
  (qseg3Ax2,53750,65000),
  (qseg3Ax2,65000,71750),
  (qseg3Ax2,71750,74000),
  (qseg3Ax3,38000,74000),
  (base3A,74000,200000),
  (base3A,200000,600000),
  (base3A,600000,0),
  (qseg3Bx0,38000,49875),
  (qseg3Bx0,49875,52250),
  (qseg3Bx0,52250,61750),
  (qseg3Bx0,61750,71250),
  (qseg3Bx0,71250,76000),
  (qseg3Bx1,38000,76000),
  (base3B,76000,200000),
  (base3B,200000,600000),
  (base3B,600000,0)]
theorem piece_seg4Ax0A : Valid (qseg4Ax0,38000,52250) := bounded seg4Ax0A (by decide)
theorem piece_seg4Ax0B : Valid (qseg4Ax0,52250,59375) := bounded seg4Ax0B (by decide)
theorem piece_seg4Ax0C : Valid (qseg4Ax0,59375,66500) := bounded seg4Ax0C (by decide)
theorem piece_seg4Ax0D : Valid (qseg4Ax0,66500,73625) := bounded seg4Ax0D (by decide)
theorem piece_seg4Ax0E : Valid (qseg4Ax0,73625,76000) := bounded seg4Ax0E (by decide)
theorem piece_seg4Ax1A : Valid (qseg4Ax1,38000,76000) := bounded seg4Ax1A (by decide)
theorem piece_seg4Ax2A : Valid (base4A,76000,200000) := bounded seg4Ax2A (by decide)
theorem piece_seg4Ax3A : Valid (base4A,200000,600000) := bounded seg4Ax3A (by decide)
theorem piece_tail4A : Valid (base4A,600000,0) := ray tail4A
theorem piece_seg4Bx0A : Valid (qseg4Bx0,38000,49875) := bounded seg4Bx0A (by decide)
theorem piece_seg4Bx0B : Valid (qseg4Bx0,49875,52250) := bounded seg4Bx0B (by decide)
theorem piece_seg4Bx0C : Valid (qseg4Bx0,52250,61750) := bounded seg4Bx0C (by decide)
theorem piece_seg4Bx0D : Valid (qseg4Bx0,61750,71250) := bounded seg4Bx0D (by decide)
theorem piece_seg4Bx0E : Valid (qseg4Bx0,71250,76000) := bounded seg4Bx0E (by decide)
theorem piece_seg4Bx1A : Valid (qseg4Bx1,38000,76000) := bounded seg4Bx1A (by decide)
theorem piece_seg4Bx2A : Valid (base4B,76000,200000) := bounded seg4Bx2A (by decide)
theorem piece_seg4Bx3A : Valid (base4B,200000,600000) := bounded seg4Bx3A (by decide)
theorem piece_tail4B : Valid (base4B,600000,0) := ray tail4B

def tiles4 : List Tile := [
  (qseg4Ax0,38000,52250),
  (qseg4Ax0,52250,59375),
  (qseg4Ax0,59375,66500),
  (qseg4Ax0,66500,73625),
  (qseg4Ax0,73625,76000),
  (qseg4Ax1,38000,76000),
  (base4A,76000,200000),
  (base4A,200000,600000),
  (base4A,600000,0),
  (qseg4Bx0,38000,49875),
  (qseg4Bx0,49875,52250),
  (qseg4Bx0,52250,61750),
  (qseg4Bx0,61750,71250),
  (qseg4Bx0,71250,76000),
  (qseg4Bx1,38000,76000),
  (base4B,76000,200000),
  (base4B,200000,600000),
  (base4B,600000,0)]

theorem minimum (S : Set ℝ) (hne : S.Nonempty)
    (cert : All tiles0 ∧ All tiles1 ∧ All tiles2 ∧ All tiles3 ∧ All tiles4)
    (h : ∀ e ∈ S, Inputs e tiles0 w0 0 795662454359649161314304 0 ∨
      Inputs e tiles1 w1 0 0 889466557481486611644416 ∨
      Inputs e tiles2 w2 48159147129297044504576 0 242720003270295968284672 ∨
      Inputs e tiles3 w3 73755785420504632918016 507459354706416530096128 0 ∨
      Inputs e tiles4 w4 76635208807979467931648 0 0) :
    (15253:ℝ)/1000 < sInf S := by
  apply lt_of_lt_of_le (show (15253:ℝ)/1000 < 15254/1000 by norm_num)
  apply le_csInf hne
  intro e he
  obtain ⟨u,v,w,x,y⟩ := cert
  rcases h e he with h0|h1|h2|h3|h4
  · exact (fromData price0 u h0).le
  · exact (fromData price1 v h1).le
  · exact (fromData price2 w h2).le
  · exact (fromData price3 x h3).le
  · exact (fromData price4 y h4).le
end TwinShellSum
#print axioms TwinShellSum.member
#print axioms TwinShellSum.positive
#print axioms TwinShellSum.price
#print axioms TwinShellSum.fromData
#print axioms TwinShellSum.piece_seg0Ax0A
#print axioms TwinShellSum.piece_seg0Ax1A
#print axioms TwinShellSum.piece_seg0Ax2A
#print axioms TwinShellSum.piece_tail0A
#print axioms TwinShellSum.piece_seg0Bx0A
#print axioms TwinShellSum.piece_seg0Bx1A
#print axioms TwinShellSum.piece_tail0B
#print axioms TwinShellSum.piece_seg1Ax0A
#print axioms TwinShellSum.piece_seg1Ax1A
#print axioms TwinShellSum.piece_tail1A
#print axioms TwinShellSum.piece_seg1Bx0A
#print axioms TwinShellSum.piece_seg1Bx1A
#print axioms TwinShellSum.piece_seg1Bx2A
#print axioms TwinShellSum.piece_tail1B
#print axioms TwinShellSum.piece_seg2Ax0A
#print axioms TwinShellSum.piece_seg2Ax0B
#print axioms TwinShellSum.piece_seg2Ax0C
#print axioms TwinShellSum.piece_seg2Ax0D
#print axioms TwinShellSum.piece_seg2Ax0E
#print axioms TwinShellSum.piece_seg2Ax0F
#print axioms TwinShellSum.piece_seg2Ax1A
#print axioms TwinShellSum.piece_seg2Ax2A
#print axioms TwinShellSum.piece_seg2Ax3A
#print axioms TwinShellSum.piece_tail2A
#print axioms TwinShellSum.piece_seg2Bx0A
#print axioms TwinShellSum.piece_seg2Bx1A
#print axioms TwinShellSum.piece_seg2Bx2A
#print axioms TwinShellSum.piece_seg2Bx2B
#print axioms TwinShellSum.piece_seg2Bx2C
#print axioms TwinShellSum.piece_seg2Bx2D
#print axioms TwinShellSum.piece_seg2Bx3A
#print axioms TwinShellSum.piece_seg2Bx4A
#print axioms TwinShellSum.piece_seg2Bx5A
#print axioms TwinShellSum.piece_tail2B
#print axioms TwinShellSum.piece_seg3Ax0A
#print axioms TwinShellSum.piece_seg3Ax1A
#print axioms TwinShellSum.piece_seg3Ax2A
#print axioms TwinShellSum.piece_seg3Ax2B
#print axioms TwinShellSum.piece_seg3Ax2C
#print axioms TwinShellSum.piece_seg3Ax2D
#print axioms TwinShellSum.piece_seg3Ax2E
#print axioms TwinShellSum.piece_seg3Ax3A
#print axioms TwinShellSum.piece_seg3Ax4A
#print axioms TwinShellSum.piece_seg3Ax5A
#print axioms TwinShellSum.piece_tail3A
#print axioms TwinShellSum.piece_seg3Bx0A
#print axioms TwinShellSum.piece_seg3Bx0B
#print axioms TwinShellSum.piece_seg3Bx0C
#print axioms TwinShellSum.piece_seg3Bx0D
#print axioms TwinShellSum.piece_seg3Bx0E
#print axioms TwinShellSum.piece_seg3Bx1A
#print axioms TwinShellSum.piece_seg3Bx2A
#print axioms TwinShellSum.piece_seg3Bx3A
#print axioms TwinShellSum.piece_tail3B
#print axioms TwinShellSum.piece_seg4Ax0A
#print axioms TwinShellSum.piece_seg4Ax0B
#print axioms TwinShellSum.piece_seg4Ax0C
#print axioms TwinShellSum.piece_seg4Ax0D
#print axioms TwinShellSum.piece_seg4Ax0E
#print axioms TwinShellSum.piece_seg4Ax1A
#print axioms TwinShellSum.piece_seg4Ax2A
#print axioms TwinShellSum.piece_seg4Ax3A
#print axioms TwinShellSum.piece_tail4A
#print axioms TwinShellSum.piece_seg4Bx0A
#print axioms TwinShellSum.piece_seg4Bx0B
#print axioms TwinShellSum.piece_seg4Bx0C
#print axioms TwinShellSum.piece_seg4Bx0D
#print axioms TwinShellSum.piece_seg4Bx0E
#print axioms TwinShellSum.piece_seg4Bx1A
#print axioms TwinShellSum.piece_seg4Bx2A
#print axioms TwinShellSum.piece_seg4Bx3A
#print axioms TwinShellSum.piece_tail4B
#print axioms TwinShellSum.minimum
