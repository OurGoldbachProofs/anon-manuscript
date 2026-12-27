import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {A V : Type*} [AddCommGroup A]

theorem apart {x y t : A} (h : t ≠ 0) (e : x - y = t) : x ≠ y :=
  sub_ne_zero.mp (e.symm ▸ h)

set_option maxHeartbeats 6000000 in
theorem threeMatchings {G : SimpleGraph V} (X Y : A → V)
    (ix : Function.Injective X) (iy : Function.Injective Y)
    (xy : ∀ x y, X x ≠ Y y) (a b : A) (d1p0 : a ≠ 0) (d0p1 : b ≠ 0) (ab : a ≠ b)
    (e : ∀ t, G.Adj (X t) (Y t)) (ea : ∀ t, G.Adj (X t) (Y (t+a)))
    (eb : ∀ t, G.Adj (X t) (Y (t+b))) :
    HasCycle G 4 ∨ HasCycle G 8 ∨ HasCycle G 16 := by
  by_cases h : HasCycle G 4
  · exact Or.inl h
  by_cases g : HasCycle G 8
  · exact Or.inr (Or.inl g)
  have d1m1 : a - b ≠ 0 := sub_ne_zero.mpr ab
  have d2p0 : a + a ≠ 0 := by
    intro he
    apply h
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (e (-a)),
        (show G.Adj (X (0)) (Y (-a)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -a = (0) + a from by apply sub_eq_zero.mp; calc
              _ = -(a + a) := by abel
              _ = 0 := by simp [he])).mpr (ea (0))).symm, by simp⟩
  have d0p2 : b + b ≠ 0 := by
    intro he
    apply h
    apply cycleFromList (X (0)) [Y (0), X (-b), Y (-b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d0p1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d0p1 (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-b)) (Y (0)) from (congrArg (fun z => G.Adj (X (-b)) (Y z)) (show 0 = (-b) + b from by abel)).mpr (eb (-b))).symm,
        (e (-b)),
        (show G.Adj (X (0)) (Y (-b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -b = (0) + b from by apply sub_eq_zero.mp; calc
              _ = -(b + b) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  have d2m2 : a + a - b - b ≠ 0 := by
    intro he
    apply h
    apply cycleFromList (X (0)) [Y (a), X (a - b), Y (a + a - b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1m1) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1m1) (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(show G.Adj (X (0)) (Y (a)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show a = (0) + a from by abel)).mpr (ea (0))),
        (show G.Adj (X (a - b)) (Y (a)) from (congrArg (fun z => G.Adj (X (a - b)) (Y z)) (show a = (a - b) + b from by abel)).mpr (eb (a - b))).symm,
        (show G.Adj (X (a - b)) (Y (a + a - b)) from (congrArg (fun z => G.Adj (X (a - b)) (Y z)) (show a + a - b = (a - b) + a from by abel)).mpr (ea (a - b))),
        (show G.Adj (X (0)) (Y (a + a - b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show a + a - b = (0) + b from by apply sub_eq_zero.mp; calc
              _ = (a + a - b - b) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  have d1p1 : a + b ≠ 0 := by
    intro he
    apply h
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (e (-a)),
        (show G.Adj (X (0)) (Y (-a)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -a = (0) + b from by apply sub_eq_zero.mp; calc
              _ = -(a + b) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  have d2m1 : a + a - b ≠ 0 := by
    intro he
    apply h
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a + b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1m1 (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (show G.Adj (X (-a)) (Y (-a + b)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show -a + b = (-a) + b from by abel)).mpr (eb (-a))),
        (show G.Adj (X (0)) (Y (-a + b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -a + b = (0) + a from by apply sub_eq_zero.mp; calc
              _ = -(a + a - b) := by abel
              _ = 0 := by simp [he])).mpr (ea (0))).symm, by simp⟩
  have d1m2 : a - b - b ≠ 0 := by
    intro he
    apply h
    apply cycleFromList (X (0)) [Y (0), X (-b), Y (a - b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d0p1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1m1) (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-b)) (Y (0)) from (congrArg (fun z => G.Adj (X (-b)) (Y z)) (show 0 = (-b) + b from by abel)).mpr (eb (-b))).symm,
        (show G.Adj (X (-b)) (Y (a - b)) from (congrArg (fun z => G.Adj (X (-b)) (Y z)) (show a - b = (-b) + a from by abel)).mpr (ea (-b))),
        (show G.Adj (X (0)) (Y (a - b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show a - b = (0) + b from by apply sub_eq_zero.mp; calc
              _ = (a - b - b) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  have d2p1 : a + a + b ≠ 0 := by
    intro he
    apply g
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a + b), X (-a - a + b), Y (-a - a + b), X (-a - a), Y (-a - a)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d2m1 (by abel))), xy _ _, (ix.ne (apart d2p0 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1m1 (by abel))), (xy _ _).symm, (iy.ne (apart d2m1 (by abel))), (xy _ _).symm, (iy.ne (apart d2p0 (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1m1 (by abel))), xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel))), (xy _ _).symm, (iy.ne (apart d1p1 (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d0p1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d0p1 (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (show G.Adj (X (-a)) (Y (-a + b)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show -a + b = (-a) + b from by abel)).mpr (eb (-a))),
        (show G.Adj (X (-a - a + b)) (Y (-a + b)) from (congrArg (fun z => G.Adj (X (-a - a + b)) (Y z)) (show -a + b = (-a - a + b) + a from by abel)).mpr (ea (-a - a + b))).symm,
        (e (-a - a + b)),
        (show G.Adj (X (-a - a)) (Y (-a - a + b)) from (congrArg (fun z => G.Adj (X (-a - a)) (Y z)) (show -a - a + b = (-a - a) + b from by abel)).mpr (eb (-a - a))).symm,
        (e (-a - a)),
        (show G.Adj (X (0)) (Y (-a - a)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -a - a = (0) + b from by apply sub_eq_zero.mp; calc
              _ = -(a + a + b) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  have d1p2 : a + b + b ≠ 0 := by
    intro he
    apply g
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a), X (-a - a), Y (-a - a), X (-a - a - b), Y (-a - b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d2p0 (by abel))), xy _ _, (ix.ne (apart d2p1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel))), (xy _ _).symm, (iy.ne (apart d2p0 (by abel))), (xy _ _).symm, (iy.ne (apart d1p1 (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d1p1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel))), (xy _ _).symm, (iy.ne (apart d0p1 (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d0p1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1m1) (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (e (-a)),
        (show G.Adj (X (-a - a)) (Y (-a)) from (congrArg (fun z => G.Adj (X (-a - a)) (Y z)) (show -a = (-a - a) + a from by abel)).mpr (ea (-a - a))).symm,
        (e (-a - a)),
        (show G.Adj (X (-a - a - b)) (Y (-a - a)) from (congrArg (fun z => G.Adj (X (-a - a - b)) (Y z)) (show -a - a = (-a - a - b) + b from by abel)).mpr (eb (-a - a - b))).symm,
        (show G.Adj (X (-a - a - b)) (Y (-a - b)) from (congrArg (fun z => G.Adj (X (-a - a - b)) (Y z)) (show -a - b = (-a - a - b) + a from by abel)).mpr (ea (-a - a - b))),
        (show G.Adj (X (0)) (Y (-a - b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -a - b = (0) + b from by apply sub_eq_zero.mp; calc
              _ = -(a + b + b) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  have d3p0 : a + a + a ≠ 0 := by
    intro he
    apply g
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a), X (-a - a), Y (-a - a + b), X (-a - a - a + b), Y (-a - a - a + b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d2p0 (by abel))), xy _ _, (ix.ne (apart (show (a + a + a) - (b) ≠ 0 by rw [he, zero_sub]; exact neg_ne_zero.mpr (d0p1)) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel))), (xy _ _).symm, (iy.ne (apart d2m1 (by abel))), (xy _ _).symm, (iy.ne (apart (show (a + a + a) - (b) ≠ 0 by rw [he, zero_sub]; exact neg_ne_zero.mpr (d0p1)) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d2m1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1m1 (by abel))), (xy _ _).symm, (iy.ne (apart d2m1 (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1m1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (e (-a)),
        (show G.Adj (X (-a - a)) (Y (-a)) from (congrArg (fun z => G.Adj (X (-a - a)) (Y z)) (show -a = (-a - a) + a from by abel)).mpr (ea (-a - a))).symm,
        (show G.Adj (X (-a - a)) (Y (-a - a + b)) from (congrArg (fun z => G.Adj (X (-a - a)) (Y z)) (show -a - a + b = (-a - a) + b from by abel)).mpr (eb (-a - a))),
        (show G.Adj (X (-a - a - a + b)) (Y (-a - a + b)) from (congrArg (fun z => G.Adj (X (-a - a - a + b)) (Y z)) (show -a - a + b = (-a - a - a + b) + a from by abel)).mpr (ea (-a - a - a + b))).symm,
        (e (-a - a - a + b)),
        (show G.Adj (X (0)) (Y (-a - a - a + b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -a - a - a + b = (0) + b from by apply sub_eq_zero.mp; calc
              _ = -(a + a + a) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  have d3m1 : a + a + a - b ≠ 0 := by
    intro he
    apply g
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a + b), X (-a - a + b), Y (-a - a + b + b), X (-a - a - a + b + b), Y (-a - a - a + b + b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d2m1 (by abel))), xy _ _, (ix.ne (apart (show (a + a + a - b) - (b) ≠ 0 by rw [he, zero_sub]; exact neg_ne_zero.mpr (d0p1)) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1m1 (by abel))), (xy _ _).symm, (iy.ne (apart d2m2 (by abel))), (xy _ _).symm, (iy.ne (apart (show (a + a + a - b) - (b) ≠ 0 by rw [he, zero_sub]; exact neg_ne_zero.mpr (d0p1)) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1m1 (by abel))), xy _ _, (ix.ne (apart d2m2 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1m1 (by abel))), (xy _ _).symm, (iy.ne (apart d2m1 (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1m1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (show G.Adj (X (-a)) (Y (-a + b)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show -a + b = (-a) + b from by abel)).mpr (eb (-a))),
        (show G.Adj (X (-a - a + b)) (Y (-a + b)) from (congrArg (fun z => G.Adj (X (-a - a + b)) (Y z)) (show -a + b = (-a - a + b) + a from by abel)).mpr (ea (-a - a + b))).symm,
        (show G.Adj (X (-a - a + b)) (Y (-a - a + b + b)) from (congrArg (fun z => G.Adj (X (-a - a + b)) (Y z)) (show -a - a + b + b = (-a - a + b) + b from by abel)).mpr (eb (-a - a + b))),
        (show G.Adj (X (-a - a - a + b + b)) (Y (-a - a + b + b)) from (congrArg (fun z => G.Adj (X (-a - a - a + b + b)) (Y z)) (show -a - a + b + b = (-a - a - a + b + b) + a from by abel)).mpr (ea (-a - a - a + b + b))).symm,
        (e (-a - a - a + b + b)),
        (show G.Adj (X (0)) (Y (-a - a - a + b + b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show -a - a - a + b + b = (0) + b from by apply sub_eq_zero.mp; calc
              _ = -(a + a + a - b) := by abel
              _ = 0 := by simp [he])).mpr (eb (0))).symm, by simp⟩
  right; right
  exact (by
    apply cycleFromList (X (0)) [Y (0), X (-a), Y (-a), X (-a - a), Y (-a - a), X (-a - a - a), Y (-a - a - a + b), X (-a - a - a + b), Y (-a - a + b), X (-a - a + b), Y (-a - a + b + b), X (-a - a + b + b), Y (-a + b + b), X (-a + b), Y (b)] rfl (by simp)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d2p0 (by abel))), xy _ _, (ix.ne (apart d3p0 (by abel))), xy _ _, (ix.ne (apart d3m1 (by abel))), xy _ _, (ix.ne (apart d2m1 (by abel))), xy _ _, (ix.ne (apart d2m2 (by abel))), xy _ _, (ix.ne (apart d1m1 (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel))), (xy _ _).symm, (iy.ne (apart d2p0 (by abel))), (xy _ _).symm, (iy.ne (apart d3m1 (by abel))), (xy _ _).symm, (iy.ne (apart d2m1 (by abel))), (xy _ _).symm, (iy.ne (apart d2m2 (by abel))), (xy _ _).symm, (iy.ne (apart d1m2 (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d0p1) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d2p0 (by abel))), xy _ _, (ix.ne (apart d2m1 (by abel))), xy _ _, (ix.ne (apart d1m1 (by abel))), xy _ _, (ix.ne (apart d1m2 (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d0p1) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1p0 (by abel))), (xy _ _).symm, (iy.ne (apart d2m1 (by abel))), (xy _ _).symm, (iy.ne (apart d1m1 (by abel))), (xy _ _).symm, (iy.ne (apart d1m2 (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d0p2) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1p1) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart d1p0 (by abel))), xy _ _, (ix.ne (apart d1m1 (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d0p1) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d0p2) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1p1) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart d1m1 (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d0p1) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d0p2) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1p2) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d2p1) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart (neg_ne_zero.mpr d0p1) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1p1) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1p2) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d2p1) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1p0) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1p1) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d2p1) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d3p0) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1p0) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1p1) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d2p0) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d0p1) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1p1) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d2p0) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart (neg_ne_zero.mpr d0p1) (by abel))), xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1p0) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1p0) (by abel))), (xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d2m1) (by abel)))⟩,
        ⟨xy _ _, (ix.ne (apart (neg_ne_zero.mpr d1m1) (by abel))), xy _ _⟩,
        ⟨(xy _ _).symm, (iy.ne (apart (neg_ne_zero.mpr d1m1) (by abel)))⟩,
        xy _ _⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨(e (0)),
        (show G.Adj (X (-a)) (Y (0)) from (congrArg (fun z => G.Adj (X (-a)) (Y z)) (show 0 = (-a) + a from by abel)).mpr (ea (-a))).symm,
        (e (-a)),
        (show G.Adj (X (-a - a)) (Y (-a)) from (congrArg (fun z => G.Adj (X (-a - a)) (Y z)) (show -a = (-a - a) + a from by abel)).mpr (ea (-a - a))).symm,
        (e (-a - a)),
        (show G.Adj (X (-a - a - a)) (Y (-a - a)) from (congrArg (fun z => G.Adj (X (-a - a - a)) (Y z)) (show -a - a = (-a - a - a) + a from by abel)).mpr (ea (-a - a - a))).symm,
        (show G.Adj (X (-a - a - a)) (Y (-a - a - a + b)) from (congrArg (fun z => G.Adj (X (-a - a - a)) (Y z)) (show -a - a - a + b = (-a - a - a) + b from by abel)).mpr (eb (-a - a - a))),
        (e (-a - a - a + b)).symm,
        (show G.Adj (X (-a - a - a + b)) (Y (-a - a + b)) from (congrArg (fun z => G.Adj (X (-a - a - a + b)) (Y z)) (show -a - a + b = (-a - a - a + b) + a from by abel)).mpr (ea (-a - a - a + b))),
        (e (-a - a + b)).symm,
        (show G.Adj (X (-a - a + b)) (Y (-a - a + b + b)) from (congrArg (fun z => G.Adj (X (-a - a + b)) (Y z)) (show -a - a + b + b = (-a - a + b) + b from by abel)).mpr (eb (-a - a + b))),
        (e (-a - a + b + b)).symm,
        (show G.Adj (X (-a - a + b + b)) (Y (-a + b + b)) from (congrArg (fun z => G.Adj (X (-a - a + b + b)) (Y z)) (show -a + b + b = (-a - a + b + b) + a from by abel)).mpr (ea (-a - a + b + b))),
        (show G.Adj (X (-a + b)) (Y (-a + b + b)) from (congrArg (fun z => G.Adj (X (-a + b)) (Y z)) (show -a + b + b = (-a + b) + b from by abel)).mpr (eb (-a + b))).symm,
        (show G.Adj (X (-a + b)) (Y (b)) from (congrArg (fun z => G.Adj (X (-a + b)) (Y z)) (show b = (-a + b) + a from by abel)).mpr (ea (-a + b))),
        (show G.Adj (X (0)) (Y (b)) from (congrArg (fun z => G.Adj (X (0)) (Y z)) (show b = (0) + b from by abel)).mpr (eb (0))).symm, by simp⟩)

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.apart
#print axioms ErdosGyarfasPowerOfTwoCycles.threeMatchings
