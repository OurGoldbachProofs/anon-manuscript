import E6Orbit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section

namespace E6WindowChain
open E6Orbit

def cut (M : Set V) (u : ℝ) := {v ∈ M | v ≠ 0 ∧ length v ≤ u}
def hole (M : Set V) (l u : ℝ) := ∀ v ∈ M, v ≠ 0 → length v < l ∨ u < length v

theorem join {M : Set V} {a b c : ℝ} (h : hole M a b) (k : hole M b c) : hole M a c := by
  intro v hv hz
  rcases h v hv hz with p|p
  · exact .inl p
  exact .inr ((k v hv hz).resolve_left (not_lt.mpr p.le))

def exclude (M : Set V) (cap l u : ℝ) :=
  ∀ v ∈ M, v ≠ 0 → l ≤ length v → length v ≤ u → cap < energy M

theorem ban {M : Set V} {cap l u : ℝ} (h : energy M ≤ cap) (k : exclude M cap l u) :
    hole M l u := by
  intro v hv hz
  by_cases b : length v < l
  · exact .inl b
  exact .inr (lt_of_not_ge (fun c => (not_lt.mpr h) (k v hv hz (le_of_not_gt b) c)))

-- The first twenty implications are evaluated at the two shortest lengths.
structure Prices (M : Set V) (x y cap : ℝ) : Prop where
  o0 : 0 ≤ x → 0 ≤ y → x < 365 → cap < energy M
  o1 : 0 ≤ x → 0 ≤ y → y < 326 → cap < energy M
  o2 : 365 ≤ x → 326 ≤ y → y < 327 → cap < energy M
  o3 : 365 ≤ x → 327 ≤ y → y < 357 → cap < energy M
  o4 : 365 ≤ x → 357 ≤ y → x < 395 → cap < energy M
  o5 : 395 ≤ x → 357 ≤ y → y < 380 → cap < energy M
  o6 : 395 ≤ x → 380 ≤ y → x < 430 → cap < energy M
  o7 : 430 ≤ x → 371 ≤ y → y < 398 → cap < energy M
  o8 : 430 ≤ x → 398 ≤ y → y < 432 → cap < energy M
  o9 : 430 ≤ x → 430 ≤ y → x < 460 → cap < energy M
  o10 : 460 ≤ x → 430 ≤ y → y < 455 → cap < energy M
  o11 : 460 ≤ x → 455 ≤ y → x < 470 → cap < energy M
  a0 : 470 ≤ x → 455 ≤ y → x < 483 → cap < energy M
  a1 : 483 ≤ x → 455 ≤ y → y < 472 → cap < energy M
  a2 : 483 ≤ x → 472 ≤ y → x < 490 → cap < energy M
  a3 : 490 ≤ x → 472 ≤ y → y < 476 → cap < energy M
  a4 : 490 ≤ x → 476 ≤ y → x < 492 → cap < energy M
  a5 : 492 ≤ x → 476 ≤ y → x < 494 → cap < energy M
  a6 : 494 ≤ x → 476 ≤ y → y < 478 → cap < energy M
  a7 : 494 ≤ x → 478 ≤ y → y < 480 → cap < energy M
  a8 : 490 ≤ x → 476 ≤ y → exclude M cap 570 580
  a9 : 490 ≤ x → 476 ≤ y → exclude M cap 580 620
  a10 : 490 ≤ x → 476 ≤ y → exclude M cap 620 670
  a11 : 490 ≤ x → 476 ≤ y → exclude M cap 670 720
  a12 : 490 ≤ x → 476 ≤ y → exclude M cap 720 760
  a13 : 490 ≤ x → 476 ≤ y → exclude M cap 760 790
  a14 : 490 ≤ x → 476 ≤ y → exclude M cap 790 810
  a15 : 490 ≤ x → 476 ≤ y → exclude M cap 810 820
  a16 : 490 ≤ x → 476 ≤ y → hole M 570 820 → x ≤ 570 → (cut M 570).ncard ≤ 70 → cap < energy M
  a17 : 490 ≤ x → 476 ≤ y → hole M 570 820 → x ≤ 570 → 74 ≤ (cut M 570).ncard → cap < energy M
  a18 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → exclude M cap 565 570
  a19 : 494 ≤ x → 476 ≤ y → hole M 570 820 → exclude M cap 820 834
  a20 : 494 ≤ x → 476 ≤ y → hole M 570 820 → exclude M cap 834 844
  a21 : 494 ≤ x → 476 ≤ y → hole M 570 820 → exclude M cap 844 850
  a22 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → exclude M cap 850 860
  a23 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → exclude M cap 860 865
  a24 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → exclude M cap 865 870
  a25 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → exclude M cap 870 875
  a26 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → exclude M cap 563 565
  a27 : 494 ≤ x → 480 ≤ y → hole M 570 820 → (cut M 570).ncard = 72 → exclude M cap 562 563
  a28 : 494 ≤ x → 480 ≤ y → hole M 565 875 → (cut M 565).ncard = 72 → exclude M cap 875 878

theorem lower {M : Set V} {x y cap : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (P : Prices M x y cap) (h : energy M ≤ cap) :
    494 ≤ x ∧ 480 ≤ y := by
  have x365 : 365 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.o0 (by linarith) (by linarith) e)
  have y326 : 326 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.o1 (by linarith) (by linarith) e)
  have y327 : 327 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.o2 (by linarith) (by linarith) e)
  have y357 : 357 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.o3 (by linarith) (by linarith) e)
  have x395 : 395 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.o4 (by linarith) (by linarith) e)
  have y380 : 380 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.o5 (by linarith) (by linarith) e)
  have x430 : 430 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.o6 (by linarith) (by linarith) e)
  have y398 : 398 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.o7 (by linarith) (by linarith) e)
  have y432 : 432 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.o8 (by linarith) (by linarith) e)
  have x460 : 460 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.o9 (by linarith) (by linarith) e)
  have y455 : 455 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.o10 (by linarith) (by linarith) e)
  have x470 : 470 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.o11 (by linarith) (by linarith) e)
  have x483 : 483 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.a0 (by linarith) (by linarith) e)
  have y472 : 472 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.a1 (by linarith) (by linarith) e)
  have x490 : 490 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.a2 (by linarith) (by linarith) e)
  have y476 : 476 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.a3 (by linarith) (by linarith) e)
  have x492 : 492 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.a4 (by linarith) (by linarith) e)
  have x494 : 494 ≤ x := le_of_not_gt fun e => (not_lt.mpr h) (P.a5 (by linarith) (by linarith) e)
  have y478 : 478 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.a6 (by linarith) (by linarith) e)
  have y480 : 480 ≤ y := le_of_not_gt fun e => (not_lt.mpr h) (P.a7 (by linarith) (by linarith) e)
  exact ⟨x494,y480⟩

theorem barrier {M : Set V} {x y cap : ℝ} (P : Prices M x y cap)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : ∀ v ∈ M, v ≠ 0 → x ≤ length v)
    (hw : ∃ v ∈ M, v ≠ 0 ∧ length v = x) (hs : x < 820)
    (hn : Even (cut M 570).ncard) (h : energy M ≤ cap) : window M := by
  obtain ⟨hx1,hy1⟩ := lower hx hy P h
  have x0 : 490 ≤ x := by linarith
  have y0 : 476 ≤ y := by linarith
  have h8 : hole M 570 580 := ban h (P.a8 x0 y0)
  have h9 : hole M 580 620 := ban h (P.a9 x0 y0)
  have h10 : hole M 620 670 := ban h (P.a10 x0 y0)
  have h11 : hole M 670 720 := ban h (P.a11 x0 y0)
  have h12 : hole M 720 760 := ban h (P.a12 x0 y0)
  have h13 : hole M 760 790 := ban h (P.a13 x0 y0)
  have h14 : hole M 790 810 := ban h (P.a14 x0 y0)
  have h15 : hole M 810 820 := ban h (P.a15 x0 y0)
  have g : hole M 570 820 := (join h8 (join h9 (join h10 (join h11 (join h12 (join h13 (join h14 h15)))))))

  have xm : x ≤ 570 := by
    obtain ⟨v,hv,hz,e⟩ := hw
    rcases g v hv hz with p|p <;> linarith
  have n : (cut M 570).ncard = 72 := by
    have nl : ¬ (cut M 570).ncard ≤ 70 := fun e => (not_lt.mpr h) (P.a16 x0 y0 g xm e)
    have nh : ¬ 74 ≤ (cut M 570).ncard := fun e => (not_lt.mpr h) (P.a17 x0 y0 g xm e)
    obtain ⟨k,hk⟩ := hn
    omega
  have h18 : hole M 565 570 := ban h (P.a18 hx1 hy1 g n)
  have h19 : hole M 820 834 := ban h (P.a19 hx1 y0 g)
  have h20 : hole M 834 844 := ban h (P.a20 hx1 y0 g)
  have h21 : hole M 844 850 := ban h (P.a21 hx1 y0 g)
  have h22 : hole M 850 860 := ban h (P.a22 hx1 hy1 g n)
  have h23 : hole M 860 865 := ban h (P.a23 hx1 hy1 g n)
  have h24 : hole M 865 870 := ban h (P.a24 hx1 hy1 g n)
  have h25 : hole M 870 875 := ban h (P.a25 hx1 hy1 g n)
  have h26 : hole M 563 565 := ban h (P.a26 hx1 hy1 g n)
  have h27 : hole M 562 563 := ban h (P.a27 hx1 hy1 g n)
  have g1 : hole M 565 875 := (join h18 (join g (join h19 (join h20 (join h21 (join h22 (join h23 (join h24 h25))))))))

  have n1 : (cut M 565).ncard = 72 := by
    have ec : cut M 565 = cut M 570 := by
      ext v
      change (v ∈ M ∧ v ≠ 0 ∧ length v ≤ 565) ↔ v ∈ M ∧ v ≠ 0 ∧ length v ≤ 570
      constructor
      · rintro ⟨hv,hz,e⟩
        exact ⟨hv,hz,by linarith⟩
      rintro ⟨hv,hz,e⟩
      exact ⟨hv,hz,by rcases g1 v hv hz with p|p <;> linarith⟩
    rw [ec,n]
  have h28 : hole M 875 878 := ban h (P.a28 hx1 hy1 g1 n1)

  have allgap : hole M 562 878 := join h27 (join h26 (join g1 h28))
  have win (v : V) (hv : v ∈ M) (hz : v ≠ 0) :
      (494 ≤ length v ∧ length v ≤ 562) ∨ 878 ≤ length v := by
    rcases allgap v hv hz with a|a
    · exact .inl ⟨hx1.trans (hm v hv hz),a.le⟩
    exact .inr a.le
  refine ⟨?_,win⟩
  have eq : {v ∈ M | 494 ≤ length v ∧ length v ≤ 562} = cut M 570 := by
    ext v
    change (v ∈ M ∧ 494 ≤ length v ∧ length v ≤ 562) ↔ v ∈ M ∧ v ≠ 0 ∧ length v ≤ 570
    constructor
    · rintro ⟨hv,p,q⟩
      exact ⟨hv,by intro e; subst v; norm_num [length] at p,by linarith⟩
    rintro ⟨hv,hz,p⟩
    exact ⟨hv,(win v hv hz).resolve_right (by linarith)⟩
  rw [eq,n]
end E6WindowChain

#print axioms E6WindowChain.join
#print axioms E6WindowChain.ban
#print axioms E6WindowChain.lower
#print axioms E6WindowChain.barrier
