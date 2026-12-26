module
public import DualRowWalk

@[expose] public section
namespace SharedPrimeEstimates

/-- Transfer on the two multiplicity ranges. -/
theorem short_multiplicity {b j beta theta t : ℝ} (cap : b ≤ 1)
    (grid : b+3*j ≤ beta+1-theta+(t/2-j)) :
    b+j ≤ 1+(beta-theta+t/2)/4 := by linarith

theorem long_multiplicity {b j beta theta : ℝ} (cap : b ≤ 1)
    (grid : b+3*j ≤ beta+1-theta) :
    b+j ≤ 1+(beta-theta)/3 := by linarith

theorem balanced_end :
    let d : ℝ := 4/3435
    let t : ℝ := 254/1145
    let theta := 2/3+d/2
    (1-theta+t/2)/4 = (1-theta)/3 ∧
      1+(1-theta)/3 = 10/9-2/10305 := by norm_num

theorem endpoint_optimal {d t s : ℝ}
    (tight : 76*d+2/15 ≤ t)
    (short : (1-(2/3+d/2)+t/2)/4 ≤ s)
    (long : (1-(2/3+d/2))/3 ≤ s) :
    10/9-2/10305 ≤ 1+s := by linarith

theorem strip_multiplicity {old new j beta : ℝ}
    (hj : 0 ≤ j) (mono : new ≤ old) :
    j+(beta-3*j+2/5-old/2) ≤ beta+2/5-new/2 := by linarith

theorem old_right_blocked :
    (0 : ℝ) < 2*2855-1340-2*10575+2*6965+2855 ∧
    (0 : ℝ) < 2*2855-1225-2*10460+2*6965+2510 := by norm_num

theorem left_contact :
    (2 : ℝ)*18-8-2*68+108=0 ∧
    (2 : ℝ)*28=2*(2*68-108-18)+2*18 ∧
    (18 : ℝ) < 2*8+2*4+4 := by norm_num

theorem strip_endpoints :
    (3 : ℝ)/5-(4/45)/2=5/9 ∧
    (13 : ℝ)/20-(283/3635)/2=1777/2908 ∧
    (2591 : ℝ)/4240-1777/2908=37/3082480 := by norm_num

#print axioms short_multiplicity
#print axioms long_multiplicity
#print axioms balanced_end
#print axioms endpoint_optimal
#print axioms strip_multiplicity
#print axioms old_right_blocked
#print axioms left_contact
#print axioms strip_endpoints

end SharedPrimeEstimates
