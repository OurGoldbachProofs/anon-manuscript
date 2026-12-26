import AlgebraicLifting.GTheorem.RealPairing

/-! Testing at the central facet represents the support class. Low-degree Lefschetz and the real quotient dimension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.RealStar
open Module Finset Filter Topology Function
open scoped Classical Pointwise
open AlgebraicLifting.LogConcave LogConcave.Fan HStar PolytopeEuler PolytopeEuler.Star HStar.Cap
variable {n : ℕ} {s : Finset (Fin (n+2) → ℝ)} {o : Fin (n+2) → ℝ} {B : TopFan s o}
  {q : U (n+2)} {I J : Finset (Idx (n+2))} {j k : Idx (n+2)}
  {w z : Row s → ℝ} (p : ChamberPolar B.D)

def supportClass (p : ChamberPolar B.D) (g : Direction B q)
    (hj : ({j} : Finset _) ⊆ Star.slots (n+2)) : OneRow p j q :=
  ⟨testMap p {j} j B.h,by
    rw [testMap_eq p (mem_singleton_self _)]
    exact entry_mem p g.down g.trans (slot_zero hj) _⟩

theorem support_pair (g : Direction B q) (hj : ({j} : Finset _) ⊆ Star.slots (n+2))
    (x : OneRow p j q) : pairing p x (supportClass p g hj) = x.val (Star.central B) := by
  rw [pairing_eq p hj (represents p x) (z := B.h) rfl]
  have e := test_central p hj (mem_singleton_self _) (support p x)
  rw [represents] at e
  exact e.symm

theorem support_positive (g : Direction B q) (hj : ({j} : Finset _) ⊆ Star.slots (n+2)) :
    0 < pairing p (supportClass p g hj) (supportClass p g hj) := by
  rw [pairing_eq p hj (w := B.h) (z := B.h) rfl rfl]
  exact (p.facetPair_af (some none) (F := fun _ => B.h) (fun _ => B.mem) B.mem B.h).1

theorem freeze_top (c : Context s o) (W : B.Test) :
    freeze B (Subset.refl (Star.slots (n+2))) W = Star.central B := by
  apply Subtype.ext
  funext l
  cases l using Fin.cases with
  | zero =>
    obtain ⟨i,hi,he⟩ := W.property
    cases i with
    | none =>
      simp only [freeze,piecewise_eq_of_notMem _ _ _ (slot_zero (Subset.refl _)),he]
      rfl
    | some i =>
      rw [c.hull] at hi
      exact (c.out _ i.property hi).elim
  | succ i =>
    change (Star.slots (n+2)).piecewise (fun _ => B.h) W.val i.succ = _
    rw [piecewise_eq_of_mem _ _ _ ((slots_mem _).mpr (Fin.succ_ne_zero _))]
    rfl

theorem primitive_iff (c : Context s o) (g : Direction B q)
    (hj : ({j} : Finset _) ⊆ Star.slots (n+2)) (x : OneRow p j q) :
    multiply p g hj (Subset.refl _) x = 0 ↔ pairing p x (supportClass p g hj) = 0 := by
  rw [support_pair]
  constructor
  · intro h
    have hh : x.val (freeze B (Subset.refl _) (Star.central B)) = 0 :=
      congrFun (congrArg Subtype.val h) (Star.central B)
    rwa [freeze_top c] at hh
  intro h
  apply Subtype.ext
  funext W
  change x.val (freeze B (Subset.refl _) W) = 0
  rwa [freeze_top c]

theorem primitive_decomposition (c : Context s o) (g : Direction B q)
    (hj : ({j} : Finset _) ⊆ Star.slots (n+2)) (x : OneRow p j q) :
    ∃! t : ℝ, multiply p g hj (Subset.refl _) (x - t • supportClass p g hj) = 0 := by
  let r := supportClass p g hj
  have hp := (support_positive p g hj).ne'
  refine ⟨pairing p x r / pairing p r r,?_,fun t ht => ?_⟩
  · apply (primitive_iff p c g hj _).mpr
    rw [pairing_sub p hj,sub_eq_zero]
    exact (div_mul_cancel₀ _ hp).symm
  replace ht := (primitive_iff p c g hj _).mp ht
  rw [pairing_sub p hj,sub_eq_zero] at ht
  exact (eq_div_iff hp).mpr ht.symm

theorem real_quotient (c : Context s o) (hq : Direction B q)
    (h : I ⊆ J) (hJ : J ⊆ Star.slots (n+2))
    (he : J.card = I.card + 1) (hi : I.card ≤ 1) (hk : 2*I.card + 1 ≤ n+2) :
    PolytopeEuler.g s J.card =
      (finrank ℝ (rowSpace p J q ⧸ LinearMap.range (multiply p hq h hJ)) : ℤ) := by
  have hh := hard_lefschetz_low p c hq h hJ hi (by omega)
  rw [g_identity c p hq h hJ he,LinearMap.ker_eq_bot.mpr hh,finrank_bot,Nat.cast_zero,sub_zero]

theorem strong_intermediate (c : Context s o) (g : Direction B q) (hd : n+2 ≤ 4) :
    StrongLefschetz p g := by
  intro I J h hJ he
  by_cases hi : I.card ≤ 1
  · exact hard_lefschetz_low p c g h hJ hi he.le
  have hle := card_le_card h
  obtain rfl := eq_of_subset_of_card_le h (by omega)
  have eq : multiply p g h hJ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hs : rowSpace p I q ≤ LinearMap.ker (evaluate B hJ - LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
      unfold standardRow
      rw [evaluate_entry p h hJ]
      funext W
      unfold entry
      apply congrArg p.T
      funext i
      by_cases hk : i ∈ I
      · rw [piecewise_eq_of_mem _ _ _ hk,piecewise_eq_of_mem _ _ _ hk,piecewise_eq_of_mem _ _ _ hk]
      rw [piecewise_eq_of_notMem _ _ _ hk,piecewise_eq_of_notMem _ _ _ hk]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs x.property))
  rw [eq]
  exact injective_id

theorem strong_through_four {d : ℕ} {A : Finset (Fin d → ℝ)} {a : Fin d → ℝ}
    {C : TopFan A a} {r : U d} (P : ChamberPolar C.D) (c : Context A a)
    (g : Direction C r) (hd : d ≤ 4) : StrongLefschetz P g := by
  by_cases h : d = 1
  · exact strong_one P g h
  have := c.pos
  obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
  exact strong_intermediate P c g hd

end AlgebraicLifting.GTheorem.RealStar
