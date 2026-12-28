module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCounting
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime7
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime11
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime13
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime17
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime19
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime23
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime29
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime31
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime37
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime41
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime43
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime47

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Prime filters only. Joint restrictions at composite moduli need a separate count. -/

@[expose] public section

namespace Ese

def pass5_0 (n : ℕ) := n % 60 = 1

theorem counted5_0 : Counted 5 60 60 1 pass5_0 :=
  startCount 5 60 (by decide)

def pass5_1 (n : ℕ) := pass5_0 n ∧ n % 7 ∉ filter5_7

theorem counted5_1 : Counted 5 60 420 1 pass5_1 :=
  counted5_0.step (q:=7) (by decide) filter5_7_sound filter5_7_count

def pass5_2 (n : ℕ) := pass5_1 n ∧ n % 11 ∉ filter5_11

theorem counted5_2 : Counted 5 60 4620 6 pass5_2 :=
  counted5_1.step (q:=11) (by decide) filter5_11_sound filter5_11_count

def pass5_3 (n : ℕ) := pass5_2 n ∧ n % 13 ∉ filter5_13

theorem counted5_3 : Counted 5 60 60060 6 pass5_3 :=
  counted5_2.step (q:=13) (by decide) filter5_13_sound filter5_13_count

def pass5_4 (n : ℕ) := pass5_3 n ∧ n % 17 ∉ filter5_17

theorem counted5_4 : Counted 5 60 1021020 30 pass5_4 :=
  counted5_3.step (q:=17) (by decide) filter5_17_sound filter5_17_count

def pass5_5 (n : ℕ) := pass5_4 n ∧ n % 19 ∉ filter5_19

theorem counted5_5 : Counted 5 60 19399380 210 pass5_5 :=
  counted5_4.step (q:=19) (by decide) filter5_19_sound filter5_19_count

def pass5_6 (n : ℕ) := pass5_5 n ∧ n % 23 ∉ filter5_23

theorem counted5_6 : Counted 5 60 446185740 1260 pass5_6 :=
  counted5_5.step (q:=23) (by decide) filter5_23_sound filter5_23_count

def pass5_7 (n : ℕ) := pass5_6 n ∧ n % 29 ∉ filter5_29

theorem counted5_7 : Counted 5 60 12939386460 13860 pass5_7 :=
  counted5_6.step (q:=29) (by decide) filter5_29_sound filter5_29_count

def pass5_8 (n : ℕ) := pass5_7 n ∧ n % 31 ∉ filter5_31

theorem counted5_8 : Counted 5 60 401120980260 277200 pass5_8 :=
  counted5_7.step (q:=31) (by decide) filter5_31_sound filter5_31_count

def pass5_9 (n : ℕ) := pass5_8 n ∧ n % 37 ∉ filter5_37

theorem counted5_9 : Counted 5 60 14841476269620 6930000 pass5_9 :=
  counted5_8.step (q:=37) (by decide) filter5_37_sound filter5_37_count

def pass5_10 (n : ℕ) := pass5_9 n ∧ n % 41 ∉ filter5_41

theorem counted5_10 : Counted 5 60 608500527054420 194040000 pass5_10 :=
  counted5_9.step (q:=41) (by decide) filter5_41_sound filter5_41_count

def pass5_11 (n : ℕ) := pass5_10 n ∧ n % 43 ∉ filter5_43

theorem counted5_11 : Counted 5 60 26165522663340060 5045040000 pass5_11 :=
  counted5_10.step (q:=43) (by decide) filter5_43_sound filter5_43_count

def pass5_12 (n : ℕ) := pass5_11 n ∧ n % 47 ∉ filter5_47

theorem counted5_12 : Counted 5 60 1229779565176982820 166486320000 pass5_12 :=
  counted5_11.step (q:=47) (by decide) filter5_47_sound filter5_47_count

end Ese
