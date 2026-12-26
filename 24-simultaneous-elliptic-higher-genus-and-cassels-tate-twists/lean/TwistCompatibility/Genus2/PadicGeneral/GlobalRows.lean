import TwistCompatibility.Genus2.PadicGeneral.Margin

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
namespace FixedOutput
open Curves
local notation "𝕂" => GaloisField 2 2

def roots : Fin 5 → ℤ := ![0,9,3,-15,5]

def model : Curve := ⟨List.ofFn roots,3,[5,3],[5,3]⟩

def charts : List Chart :=
  [⟨0,-1,[⟨0,1,0,0,1,0⟩,⟨9,1,0,0,1,0⟩],[9, 4]⟩,
   ⟨2,-1,[⟨0,1,0,0,1,0⟩,⟨9,1,0,0,1,0⟩,⟨3,1,0,0,1,0⟩,⟨-15,1,0,0,1,0⟩,⟨11,1,8,16,1,-161⟩,⟨29,1,16,32,1,-23327⟩],[27, 42, 224, 598, 1090, 3292]⟩,
   ⟨5,2,[⟨0,1,0,0,1,0⟩,⟨3,1,0,0,1,0⟩,⟨-15,1,0,0,1,0⟩,⟨1,1,1,1,2,-1229⟩],[6, 11, 21, 140]⟩,
   ⟨3,1,[⟨0,1,0,0,1,0⟩,⟨9,1,0,0,1,0⟩,⟨3,1,0,0,1,0⟩,⟨-15,1,0,0,1,0⟩],[28, 47, 64, 140]⟩,
   ⟨3,2,[⟨0,1,0,0,1,0⟩,⟨9,1,0,0,1,0⟩,⟨3,1,0,0,1,0⟩,⟨-15,1,0,0,1,0⟩],[17, 33, 71, 135]⟩]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem valid : ∀ l ∈ charts, Chart.valid model l = true ∧ localCheck model l = true := by
  decide +kernel

theorem local_points_checked {l : Chart} (hl : l ∈ charts) : LocalBasis model l := by
  obtain ⟨h,hs⟩ := valid l hl
  have h5 : model.roots.length = 5 := rfl
  have hp (w : Curves.Point) (hw : w ∈ l.pts) : pointOK model l.p l.d w = true := by
    simp only [Chart.valid,Bool.and_eq_true,List.all_eq_true] at h
    exact (h.1.2 w hw).1.1
  simp only [Chart.valid, Bool.and_eq_true, lagrangian, beq_iff_eq] at h
  simp only [localCheck, Bool.and_eq_true, List.all_eq_true, bounded_spec, beq_iff_eq,
    Bool.not_eq_true'] at hs
  have hb := hs.1.1.1.2
  have hr := h.1.1.2.1.2
  have he := hr
  rw [rank_span (2*half l.p) _ (fun x hx => hb x (List.mem_append_right _ hx))] at he
  refine ⟨?_,h.1.1.2.1.1,he,same_rows hb hr h.2.1.2 h.2.2,?_⟩
  · rcases checked_prime _ hs.1.1.1.1 with h0|h0
    · left
      refine ⟨h0,fun w hw => ?_⟩
      have ht := hp w hw
      simp [pointOK,h0] at ht
      exact cleared h5 ht.1 ⟨0,by simp [ht.2]⟩
    right
    refine ⟨h0,?_⟩
    let : Fact l.p.Prime := ⟨h0⟩
    intro w hw
    obtain ⟨hd,hy⟩ := affine_square (hp w hw)
    exact cleared h5 hd hy
  · apply Submodule.eq_of_le_of_finrank_eq (dot_ker hs.2)
    rw [he, ← nullity_eq _ _ hs.1.1.2, hs.1.2]
    omega

theorem threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] threePrime

theorem orbit_at_three {u : ℚ_[3]} (hu : Elliptic.Odd.cl u = (0,1)) (hn : u ≠ 0) :
    Endpoints (embedRoots 3 roots) 3 u (change 2) ∧
    Local.Orbit.Congruent (Local.Orbit.form 6) (Local.Orbit.J * (1 + change 2)) := by
  obtain ⟨hi,he⟩ := depth_table (p := 3) roots (by decide +kernel)
  have hv : Elliptic.Odd.cl (3 : ℚ_[3]) = (1,0) := Elliptic.Odd.cl_prime (p := 3)
  have hg : edgeBit 3 roots = edgeBit 5 (examples 2) := by
    funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  refine ⟨(endpoints_iff (by decide) hi (by norm_num) hu hn _).mpr ?_,cert_orbit 2⟩
  rw [valTransfer,hv,he,hg]
  exact checked_inverse 2

def fixed := (charts.take 3).flatMap fun l => l.rows.map (Curves.project [5,3] l.p)
def endRows (i : ℕ) := (localRows charts 3 i).map (Curves.project [5,3] 3)

def omegaRows := fixed ++ (((endRows 0).zip (endRows 1)).zip [12,12,3,3]).map
  fun z => (z.1.1 ^^^ (z.2 <<< 12)) + ((z.1.1 ^^^ z.1.2) <<< 16)

theorem endpoint_bits :
    (endRows 0).zipWith (· ^^^ ·) (endRows 1) = [2,1,8,4].map (· <<< 12) ∧
    Local.Orbit.Fits (13,14,7,11) (Local.Orbit.form 108) ∧
    Local.Orbit.low (13,14,7,11) = [12,12,3,3] := by
  decide +kernel

theorem global_ranks {ω : 𝕂} (hw : ω^2 = 1 + ω) :
    (matrix 16 (fixed ++ endRows 0)).rank = 14 ∧
    (matrix 16 (fixed ++ endRows 1)).rank = 14 ∧
    (extensionMatrix ω 16 omegaRows).rank = 16 := by
  have he := Extension.rank_exact hw (n := 16) (l := omegaRows)
    (bounded_spec.mp (by decide +kernel))
  have h : rankFour 16 omegaRows = 32 := by decide +kernel
  rw [h] at he
  rw [← rank_eq _ _ (bounded_spec.mp (by decide +kernel)),
    ← rank_eq _ _ (bounded_spec.mp (by decide +kernel))]
  exact ⟨by decide +kernel,by decide +kernel,by omega⟩

end FixedOutput

end TwistCompatibility.Genus2.PadicGeneral
