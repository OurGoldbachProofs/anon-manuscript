import TwistCompatibility.Elliptic.Instances.Symbols

noncomputable section
namespace TwistCompatibility.Elliptic.Descent

open Module
open TwistCompatibility.Genus2.Curves (matrix bits bits_xor nullity_eq)

def extendRows (c : Curve) (l z : ℕ) := jointRows c l z ++ rows c l z

def extSolution (c : Curve) (l z : ℕ) :=
  LinearMap.ker (matrix (dim c) (extendRows c l z)).mulVecLin

theorem rows_zero (n : ℕ) (L : List ℕ) (v : Fin n → F) :
    v ∈ LinearMap.ker (matrix n L).mulVecLin ↔ ∀ x ∈ L, bits n x ⬝ᵥ v = 0 := by
  constructor
  · intro h x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact congrFun (LinearMap.mem_ker.mp h) i
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h _ (List.get_mem L i)

theorem rows_automatic {c : Curve} (hc : c ∈ [pairA,pairB]) {l z : ℕ}
    (hl : l ∈ labels) (hz : z ∈ choices c) :
    extSolution c l z = solutions c l z := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row_certificate c hc)
    l hl) z hz
  simp only [rowCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    rw [solutions,rows_zero]
    rw [extSolution,rows_zero] at hv
    exact fun x hx => hv x (List.mem_append.mpr (Or.inr hx))
  · have hv := List.all_eq_true.mp old_dimensions c
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    rw [extSolution,extendRows,← nullity_eq _ _ hh.1,hh.2,← score_eq hv hl hz]
    rfl

/-- Two unit characters at a new place, in the same interleaved ordering
as the old descent matrix. -/
def unitRow (c : Curve) (q : ℕ) (i : Fin 2) : ℕ :=
  let x := spread (src c).length (sourceWord q (src c))
  if i = 0 then x else 2*x

def unitAt (c : Curve) (q : ℕ) : Extra c :=
  (Matrix.of fun i : Fin 2 => bits (dim c) (unitRow c q i)).mulVecLin

theorem unitAt_apply (c : Curve) (q : ℕ) (v : Fin (dim c) → F) (i : Fin 2) :
    unitAt c q v i = bits (dim c) (unitRow c q i) ⬝ᵥ v := rfl

theorem pair_places {c : Curve} (hc : c ∈ [pairA,pairB]) :
    ∀ p ∈ c.ps, p.Prime ∧ p%8 = 1 ∧ p ∈ pairB.ps := by
  obtain ⟨_,_,_,_,_,_,_,_,a,_,b,_,d,e,_,f,_⟩ := prime_factors
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · change p ∈ [17,89,257,2297] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by decide,by decide⟩
  · change p ∈ [17,89,257,2297,313] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by assumption,by decide,by decide⟩

theorem forced_units {c : Curve} (hc : c ∈ [pairA,pairB]) (d : ℤ) (hd : Odd d.natAbs) :
    solutions c (actualLabel d) (word d c.ps) ≤ LinearMap.ker (unitAt c d.natAbs) := by
  rw [← rows_automatic hc (label_mem d) (word_mem _ _)]
  intro v hv
  rw [extSolution,rows_zero] at hv
  apply LinearMap.mem_ker.mpr
  funext i
  apply hv (unitRow c d.natAbs i)
  apply List.mem_append.mpr
  left
  have h4 (p : ℕ) (hp : p ∈ c.ps) : p%4 = 1 := by
    have := (pair_places hc p hp).2.1
    omega
  simp only [unitRow,jointRows,symbolRows,old_word_eq c d hd h4]
  split <;> simp

theorem double_xor (x y : ℕ) : 2*(x ^^^ y) = 2*x ^^^ 2*y := by
  simpa only [Nat.shiftLeft_eq, pow_one, Nat.mul_comm] using
    (Nat.shiftLeft_xor_distrib (i := 1) (a := x) (b := y))

theorem unitAt_product (c : Curve) {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0)
    (h : ∀ a ∈ src c, a.gcd q = 1 ∧ a.gcd r = 1) :
    unitAt c (q*r) = unitAt c q + unitAt c r := by
  apply LinearMap.ext
  intro v
  funext i
  rw [LinearMap.add_apply,Pi.add_apply,unitAt_apply,unitAt_apply,unitAt_apply]
  simp only [unitRow,source_mul hq hr _ h,spread_xor]
  split <;> simp [double_xor,bits_xor,add_dotProduct]

theorem new_units {c : Curve} (hc : c ∈ [pairA,pairB]) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∉ pairB.ps) :
    ∀ a ∈ src c, a.gcd q = 1 := by
  intro a ha
  simp only [src,List.mem_cons,List.mem_map] at ha
  rcases ha with rfl|rfl|⟨p,hp,rfl⟩
  · simp
  · exact (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  · obtain ⟨hp',_,hm⟩ := pair_places hc _ hp
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact (Nat.coprime_primes hp' hq).mpr (fun e => h (e ▸ hm))

def jointKernel (c : Curve) (d : ℤ) (q r : ℕ) : Submodule F (Fin (dim c) → F) :=
  solutions c (actualLabel d) (word d c.ps) ⊓ LinearMap.ker (unitAt c q) ⊓ LinearMap.ker (unitAt c r)

/-- The second pair of unit equations follows from the first and the
old matrix. This is proved by the reciprocity character computation
and an exact row-span check. -/
theorem joint_kernel_eq {c : Curve} (hc : c ∈ [pairA,pairB]) {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hu : q ∉ pairB.ps) (hv : r ∉ pairB.ps) (d : ℤ) (hd : d.natAbs = q*r) :
    jointKernel c d q r = solutions c (actualLabel d) (word d c.ps) ⊓ LinearMap.ker (unitAt c q) := by
  apply inf_eq_left.mpr
  intro v h
  have ho : Odd d.natAbs := hd.symm ▸ (hq.odd_of_ne_two hq2).mul (hr.odd_of_ne_two hr2)
  have hh := LinearMap.mem_ker.mp (forced_units hc d ho h.1)
  rw [hd,unitAt_product c hq.ne_zero hr.ne_zero
    (fun a ha => ⟨new_units hc hq hq2 hu _ ha,new_units hc hr hr2 hv _ ha⟩),
    LinearMap.add_apply,LinearMap.mem_ker.mp h.2,zero_add] at hh
  exact LinearMap.mem_ker.mpr hh

theorem two_new_primes {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hu : q ∉ pairB.ps) (hv : r ∉ pairB.ps)
    (d : ℤ) (hd : d.natAbs = q*r) :
    Squarefree d.natAbs ∧
    2*countSquares pairSupport d ≤ finrank F (jointKernel pairA d q r) + 2 ∧
    2*(4-countSquares pairSupport d) ≤ finrank F (jointKernel pairB d q r) + 4 ∧
    2 ≤ max (finrank F (jointKernel pairA d q r)) (finrank F (jointKernel pairB d q r)) := by
  constructor
  · rw [hd,Nat.squarefree_mul ((Nat.coprime_primes hq hr).mpr hne)]
    exact ⟨hq.squarefree,hr.squarefree⟩
  rw [joint_kernel_eq (c := pairA) (by simp) hq hr hq2 hr2 hu hv d hd,
      joint_kernel_eq (c := pairB) (by simp) hq hr hq2 hr2 hu hv d hd]
  exact extra_bound d (unitAt pairA q) (unitAt pairB q)

end TwistCompatibility.Elliptic.Descent
