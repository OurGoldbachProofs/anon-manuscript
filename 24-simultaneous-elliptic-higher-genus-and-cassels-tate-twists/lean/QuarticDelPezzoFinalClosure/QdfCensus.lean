module
public import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

def direct : List ℕ := [45,47,48,49,52,53,54,55,56,57,58,60,61,62,64,65,66,69,80,82,84,85,86,153,154,156,157,160,161,162,163,177,178,181,183,185,186]

def lifts : List (ℕ × ℕ) := [(115,45),(116,49),(118,57),(120,52),(121,64),(122,66),(123,65),(138,82),(139,85),(140,84),(145,154),(146,160),(148,163),(168,178)]
def previous : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46,50,51,59,63,67,68,70,71,72,73,74,75,76,77,78,79,81,83,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,117,119,124,125,126,127,128,129,130,131,132,133,134,135,136,137,141,142,143,144,147,149,150,151,152,155,158,159,164,165,166,167,169,170,171,172,173,174,175,176,179,180,182,184,187,188,189,190,191,192,193,194,195,196]
def triplets : List (ℕ × ℕ × ℕ) := [
  (45,221,1),
  (47,221,0),
  (48,221,1),
  (49,221,1),
  (52,221,1),
  (53,221,1),
  (54,221,0),
  (55,221,1),
  (56,221,1),
  (57,221,1),
  (58,221,1),
  (60,221,0),
  (61,221,0),
  (62,221,0),
  (64,221,1),
  (65,221,0),
  (66,221,0),
  (69,221,0),
  (80,221,1),
  (82,221,1),
  (84,221,1),
  (85,221,0),
  (86,221,0),
  (153,41,0),
  (154,41,0),
  (156,41,0),
  (157,41,0),
  (160,41,0),
  (161,41,0),
  (162,41,0),
  (163,41,0),
  (177,41,0),
  (178,41,0),
  (181,41,0),
  (183,41,0),
  (185,41,0),
  (186,41,0)]

def codes := previous ++ direct ++ lifts.map Prod.fst

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem tally :
    previous.length = 146 ∧ direct.length = 37 ∧ lifts.length = 14 ∧
    lifts.all (fun p => direct.contains p.2) = true ∧
    (List.range 197).all (fun n => codes.contains n) = true ∧
    triplets.map Prod.fst = direct ∧
    (triplets.filter (fun r => r.2.1 == 221)).length = 23 ∧
    (triplets.filter (fun r => r.2.1 == 41)).length = 14 ∧
    (triplets.filter (fun r => r.2.2 == 1)).length = 13 ∧
    (triplets.filter (fun r => r.2.2 == 0)).length = 24 := by decide

theorem covers (i : ℕ) (hi : i < 197) : i ∈ codes := by
  exact List.contains_iff_mem.mp (List.all_eq_true.mp tally.2.2.2.2.1 i (List.mem_range.mpr hi))

theorem cardinality : codes.length = 197 := by
  simp [codes,tally.1,tally.2.1,tally.2.2.1]

end Qdf
