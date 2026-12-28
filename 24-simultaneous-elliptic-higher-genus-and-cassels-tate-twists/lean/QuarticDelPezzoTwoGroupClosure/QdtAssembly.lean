module
public import QuarticDelPezzoTwoGroupClosure.QdtMinimum
public import QuarticDelPezzoTwoGroupClosure.QdtLaurent
public import QuarticDelPezzoTwoGroupClosure.QdtPencilCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {I V K : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]

abbrev Pairing (V : Type) [AddCommGroup V] [Module Bit V] := LinearMap.BilinForm Bit V

def changed (B : Pairing V) (R : I → Pairing V) (x : I → Bit) : Pairing V :=
  B + ∑ i, x i • R i

def entries (R : I → Pairing V) (p : V × V) (i : I) : Bit := R i p.1 p.2

def target (B T : Pairing V) (p : V × V) : Bit := T p.1 p.2 - B p.1 p.2

omit [FiniteDimensional Bit V] [DecidableEq I] in
theorem matrix_test (B T : Pairing V) (R : I → Pairing V) (x : I → Bit) :
    changed B R x = T ↔ line (entries R) x = target B T := by
  have entry (u v : V) : changed B R x u v = B u v + line (entries R) x (u,v) := by
    simp [changed, line, entries,LinearMap.sum_apply,mul_comm]
  constructor
  · rintro rfl
    ext p
    rw [target,entry,add_sub_cancel_left]
  · intro h
    ext u v
    rw [entry,h,target,add_sub_cancel]

def Meets (P : Submodule Bit V) (s : ℕ) (T : Pairing V) : Prop :=
  P ≤ T.ker ∧ Module.finrank Bit T.ker ≤ Module.finrank Bit P + s

def attainable (P : Submodule Bit V) (s n : ℕ) (B : Pairing V) (R : I → Pairing V) : Prop :=
  ∃ U : Finset I, U.card ≤ n ∧ ∃ x : I → Bit, (∀ i, i ∉ U → x i = 0) ∧
    Meets P s (changed B R x)

omit [FiniteDimensional Bit V] [DecidableEq I] in
theorem selector (P : Submodule Bit V) (s n : ℕ) (B : Pairing V) (R : I → Pairing V) :
    attainable P s n B R ↔
      ∃ (T : Pairing V) (U : Finset I), Meets P s T ∧ U.card ≤ n ∧
        ∃ x, (∀ i, i ∉ U → x i = 0) ∧ line (entries R) x = target B T := by
  constructor
  · rintro ⟨U,u,x,h,m⟩
    exact ⟨_,U,m,u,x,h,(matrix_test _ _ _ _).mp rfl⟩
  · rintro ⟨T,U,m,u,x,h,e⟩
    exact ⟨U,u,x,h,(matrix_test _ _ _ _).mpr e ▸ m⟩

variable [Field K] [CharP K 2]

omit [FiniteDimensional Bit V] [DecidableEq I] in
theorem pinned_laurent (P : Submodule Bit V) (s n : ℕ) (B : Pairing V) (R : I → Pairing V)
    (e : Bit →+* LaurentSeries K) (M : V × V → Matrix I I (LaurentSeries K))
    (hs : ∀ j i l, M j i l = M j l i) (hd : ∀ j i, M j i i = e (entries R j i)) :
    attainable P s n B R ↔
      ∃ (T : Pairing V) (U : Finset I), Meets P s T ∧ U.card ≤ n ∧
        perturbed e M (target B T) (param K) U := by
  rw [selector]
  exact exists_congr fun T => exists_congr fun U => and_congr_right fun _ =>
    and_congr_right fun _ => (laurent_test e M hs _ hd _ U).symm

omit [FiniteDimensional Bit V] in
theorem pinned_sum [Fintype K] [Fintype V]
    (P : Submodule Bit V) (s n : ℕ) (B : Pairing V) (R : I → Pairing V)
    (e : Bit →+* K) (M : V × V → Matrix I I K)
    (hs : ∀ j i l, M j i l = M j l i) (hd : ∀ j i, M j i i = e (entries R j i))
    (tr : K →+ Bit) (nt : ∃ a, tr a = 1) :
    attainable P s n B R ↔ ∃ (T : Pairing V) (U : Finset I),
      Meets P s T ∧ U.card ≤ n ∧ 0 < mass tr (residual e M (target B T) U) := by
  rw [selector]
  exact exists_congr fun T => exists_congr fun U => and_congr_right fun _ =>
    and_congr_right fun _ => (positive_test e M hs _ hd _ U tr nt).symm

omit [FiniteDimensional Bit V] [DecidableEq I] in
theorem exact_budget (P : Submodule Bit V) (s : ℕ) (B : Pairing V) (R : I → Pairing V)
    (h : ∃ n, attainable P s n B R) :
    ∃ m, ∀ n, attainable P s n B R ↔ m ≤ n := by
  classical
  refine ⟨Nat.find h,fun n => ⟨fun hn => Nat.find_min' h hn,?_⟩⟩
  intro l
  obtain ⟨U,e,w⟩ := Nat.find_spec h
  exact ⟨U,e.trans l,w⟩

end Qdt
