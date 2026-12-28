module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCounting
public import ErdosStrausSierpinskiAndEgyptianSystems.EsePrime5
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

def pass4_0 (n : ℕ) := n % 24 = 1

theorem counted4_0 : Counted 4 24 24 1 pass4_0 :=
  startCount 4 24 (by decide)

def pass4_1 (n : ℕ) := pass4_0 n ∧ n % 5 ∉ filter4_5

theorem counted4_1 : Counted 4 24 120 2 pass4_1 :=
  counted4_0.step (q:=5) (by decide) filter4_5_sound filter4_5_count

def pass4_2 (n : ℕ) := pass4_1 n ∧ n % 7 ∉ filter4_7

theorem counted4_2 : Counted 4 24 840 6 pass4_2 :=
  counted4_1.step (q:=7) (by decide) filter4_7_sound filter4_7_count

def pass4_3 (n : ℕ) := pass4_2 n ∧ n % 11 ∉ filter4_11

theorem counted4_3 : Counted 4 24 9240 42 pass4_3 :=
  counted4_2.step (q:=11) (by decide) filter4_11_sound filter4_11_count

def pass4_4 (n : ℕ) := pass4_3 n ∧ n % 13 ∉ filter4_13

theorem counted4_4 : Counted 4 24 120120 336 pass4_4 :=
  counted4_3.step (q:=13) (by decide) filter4_13_sound filter4_13_count

def pass4_5 (n : ℕ) := pass4_4 n ∧ n % 17 ∉ filter4_17

theorem counted4_5 : Counted 4 24 2042040 4032 pass4_5 :=
  counted4_4.step (q:=17) (by decide) filter4_17_sound filter4_17_count

def pass4_6 (n : ℕ) := pass4_5 n ∧ n % 19 ∉ filter4_19

theorem counted4_6 : Counted 4 24 38798760 52416 pass4_6 :=
  counted4_5.step (q:=19) (by decide) filter4_19_sound filter4_19_count

def pass4_7 (n : ℕ) := pass4_6 n ∧ n % 23 ∉ filter4_23

theorem counted4_7 : Counted 4 24 892371480 681408 pass4_7 :=
  counted4_6.step (q:=23) (by decide) filter4_23_sound filter4_23_count

def pass4_8 (n : ℕ) := pass4_7 n ∧ n % 29 ∉ filter4_29

theorem counted4_8 : Counted 4 24 25878772920 14990976 pass4_8 :=
  counted4_7.step (q:=29) (by decide) filter4_29_sound filter4_29_count

def pass4_9 (n : ℕ) := pass4_8 n ∧ n % 31 ∉ filter4_31

theorem counted4_9 : Counted 4 24 802241960520 344792448 pass4_9 :=
  counted4_8.step (q:=31) (by decide) filter4_31_sound filter4_31_count

def pass4_10 (n : ℕ) := pass4_9 n ∧ n % 37 ∉ filter4_37

theorem counted4_10 : Counted 4 24 29682952539240 9654188544 pass4_10 :=
  counted4_9.step (q:=37) (by decide) filter4_37_sound filter4_37_count

def pass4_11 (n : ℕ) := pass4_10 n ∧ n % 41 ∉ filter4_41

theorem counted4_11 : Counted 4 24 1217001054108840 328242410496 pass4_11 :=
  counted4_10.step (q:=41) (by decide) filter4_41_sound filter4_41_count

def pass4_12 (n : ℕ) := pass4_11 n ∧ n % 43 ∉ filter4_43

theorem counted4_12 : Counted 4 24 52331045326680120 12144969188352 pass4_12 :=
  counted4_11.step (q:=43) (by decide) filter4_43_sound filter4_43_count

def pass4_13 (n : ℕ) := pass4_12 n ∧ n % 47 ∉ filter4_47

theorem counted4_13 : Counted 4 24 2459559130353965640 376494044838912 pass4_13 :=
  counted4_12.step (q:=47) (by decide) filter4_47_sound filter4_47_count

end Ese
