module
public import CubicTwistsAndSumOfTwoCubes.CtcInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma realize {n : ℕ} (a b : ℤ) (c : ℕ) (hc : c ≠ 0)
    (he : a^3 + b^3 = (n : ℤ)*c^3) : SumCubes n := by
  refine ⟨(a:ℚ)/c, (b:ℚ)/c, ?_⟩
  field_simp
  rw [mul_comm (n : ℤ)] at he
  exact_mod_cast he

def digits (a k : ℕ) : Prop := 10^(k-1) ≤ a ∧ a < 10^k

def reducedPair (a b c i j k : ℕ) : Prop :=
  a^3 = b^3 + 94*c^3 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
  digits a i ∧ digits b j ∧ digits c k

lemma lift94 {a b c i j k : ℕ} (h : reducedPair a b c i j k) : SumCubes 94 := by
  obtain ⟨he,_,_,_,_,hc,_⟩ := h
  have hp : 0 < c := lt_of_lt_of_le (by positivity) hc
  apply realize a (-(b:ℤ)) c hp.ne'
  have e : (a : ℤ)^3 = (b:ℤ)^3 + 94*c^3 := by exact_mod_cast he
  push_cast
  linarith

theorem witness_1 : SumCubes 1 :=
  realize 1 (0) 1 (by decide) (by decide +kernel)

theorem witness_2 : SumCubes 2 :=
  realize 1 (1) 1 (by decide) (by decide +kernel)

theorem witness_6 : SumCubes 6 :=
  realize 37 (17) 21 (by decide) (by decide +kernel)

theorem witness_7 : SumCubes 7 :=
  realize 73 (-17) 38 (by decide) (by decide +kernel)

theorem witness_9 : SumCubes 9 :=
  realize 2 (1) 1 (by decide) (by decide +kernel)

theorem witness_12 : SumCubes 12 :=
  realize 89 (19) 39 (by decide) (by decide +kernel)

theorem witness_13 : SumCubes 13 :=
  realize 7 (2) 3 (by decide) (by decide +kernel)

theorem witness_15 : SumCubes 15 :=
  realize 683 (397) 294 (by decide) (by decide +kernel)

theorem witness_17 : SumCubes 17 :=
  realize 18 (-1) 7 (by decide) (by decide +kernel)

theorem witness_19 : SumCubes 19 :=
  realize 3 (-2) 1 (by decide) (by decide +kernel)

theorem witness_20 : SumCubes 20 :=
  realize 19 (1) 7 (by decide) (by decide +kernel)

theorem witness_22 : SumCubes 22 :=
  realize 25469 (17299) 9954 (by decide) (by decide +kernel)

theorem witness_26 : SumCubes 26 :=
  realize 3 (-1) 1 (by decide) (by decide +kernel)

theorem witness_28 : SumCubes 28 :=
  realize 3 (1) 1 (by decide) (by decide +kernel)

theorem witness_30 : SumCubes 30 :=
  realize 163 (107) 57 (by decide) (by decide +kernel)

theorem witness_31 : SumCubes 31 :=
  realize 137 (-65) 42 (by decide) (by decide +kernel)

theorem witness_33 : SumCubes 33 :=
  realize 1853 (523) 582 (by decide) (by decide +kernel)

theorem witness_34 : SumCubes 34 :=
  realize 631 (-359) 182 (by decide) (by decide +kernel)

theorem witness_35 : SumCubes 35 :=
  realize 3 (2) 1 (by decide) (by decide +kernel)

theorem witness_37 : SumCubes 37 :=
  realize 4 (-3) 1 (by decide) (by decide +kernel)

theorem witness_42 : SumCubes 42 :=
  realize 449 (-71) 129 (by decide) (by decide +kernel)

theorem witness_43 : SumCubes 43 :=
  realize 7 (1) 2 (by decide) (by decide +kernel)

theorem witness_49 : SumCubes 49 :=
  realize 11 (-2) 3 (by decide) (by decide +kernel)

theorem witness_50 : SumCubes 50 :=
  realize 23417 (-11267) 6111 (by decide) (by decide +kernel)

theorem witness_51 : SumCubes 51 :=
  realize 730511 (62641) 197028 (by decide) (by decide +kernel)

theorem witness_53 : SumCubes 53 :=
  realize 1872 (-1819) 217 (by decide) (by decide +kernel)

theorem witness_58 : SumCubes 58 :=
  realize 28747 (-14653) 7083 (by decide) (by decide +kernel)

theorem witness_61 : SumCubes 61 :=
  realize 5 (-4) 1 (by decide) (by decide +kernel)

theorem witness_62 : SumCubes 62 :=
  realize 11 (7) 3 (by decide) (by decide +kernel)

theorem witness_63 : SumCubes 63 :=
  realize 4 (-1) 1 (by decide) (by decide +kernel)

theorem witness_65 : SumCubes 65 :=
  realize 4 (1) 1 (by decide) (by decide +kernel)

theorem witness_67 : SumCubes 67 :=
  realize 5353 (1208) 1323 (by decide) (by decide +kernel)

theorem witness_68 : SumCubes 68 :=
  realize 2538163 (-472663) 620505 (by decide) (by decide +kernel)

theorem witness_69 : SumCubes 69 :=
  realize 15409 (-10441) 3318 (by decide) (by decide +kernel)

theorem witness_70 : SumCubes 70 :=
  realize 53 (17) 13 (by decide) (by decide +kernel)

theorem witness_657 : SumCubes 657 :=
  realize 10 (-7) 1 (by decide) (by decide +kernel)

def census : List ℕ :=
  [1, 2, 6, 7, 9, 12, 13, 15, 17, 19, 20, 22, 26, 28, 30, 31, 33, 34, 35, 37, 42, 43, 49, 50, 51, 53, 58, 61, 62, 63, 65, 67, 68, 69, 70]

theorem census_verified (n : ℕ) (h : n ∈ census) : SumCubes n := by
  simp only [census, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact witness_1
  · exact witness_2
  · exact witness_6
  · exact witness_7
  · exact witness_9
  · exact witness_12
  · exact witness_13
  · exact witness_15
  · exact witness_17
  · exact witness_19
  · exact witness_20
  · exact witness_22
  · exact witness_26
  · exact witness_28
  · exact witness_30
  · exact witness_31
  · exact witness_33
  · exact witness_34
  · exact witness_35
  · exact witness_37
  · exact witness_42
  · exact witness_43
  · exact witness_49
  · exact witness_50
  · exact witness_51
  · exact witness_53
  · exact witness_58
  · exact witness_61
  · exact witness_62
  · exact witness_63
  · exact witness_65
  · exact witness_67
  · exact witness_68
  · exact witness_69
  · exact witness_70

theorem reduced94_1 : reducedPair
    15642626656646177
    15616184186396177
    590736058375050 17 17 15 := by
  unfold reducedPair digits
  decide +kernel

theorem reduced94_2 : reducedPair
    60075459859055862466688766200539315884583025608454897516676078241
    59267816954992873796838178324936370375834362854276372488130078241
    4510781381523633088603425358199731807528931072693667138779973300 65 65 64 := by
  unfold reducedPair digits
  decide +kernel

theorem reduced94_4 : reducedPair
    13361541517395163022648915411374067401281570613344771536828113986511054259450629153361277420811393704701616861072400607484237025369444736907036286575885577780034014586598551885327087900133703491848604297227728273458150166416405493050707609557051955181139954561
    11988722596960352580756637019608942681017198669704317288800863587451309734263448330443329220928575786480791924939329220707534501220245643580017115271356441969014415811898977044593116463690663018965097675815086700504599436201373885023878019263912938233411954561
    1917102471459897616828329537232713960708518889350303952717675440025433907915175905910262733890260366301973951004785214445793193757575592073231707376108577877734699696125867805717736548646770577967892989468849813609582610207915899636548709000509208366948778600 260 260 259 := by
  unfold reducedPair digits
  decide +kernel

theorem witness_94 : SumCubes 94 := lift94 reduced94_1

end CubicTwistsAndSumOfTwoCubes
