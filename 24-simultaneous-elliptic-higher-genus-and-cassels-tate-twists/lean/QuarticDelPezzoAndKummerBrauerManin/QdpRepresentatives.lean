module
public import QuarticDelPezzoAndKummerBrauerManin.QdpWords
public import QuarticDelPezzoAndKummerBrauerManin.QdpPotential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] (A : Action G)

theorem equal_class {x y : cycles A} {u v : Slot → ℤ}
    (h : Integrates A x.val u) (k : Integrates A y.val v) (he : parity u = parity v) :
    classOf A x = classOf A y := by
  rw [← sub_eq_zero, ← map_sub, class_zero]
  refine ⟨u-v, ?_, integrates_sub A h k⟩
  have e : ∀ i, u i % 2 = v i % 2 := fun i => (parity_eq _ _).mp (congrFun he i)
  intro i j
  simp only [Pi.sub_apply]
  have := e i
  have := e j
  omega

def encode (t : Slot) : code A t →+ HOne A where
  toFun a := classOf A (rep A t a)
  map_zero' := by
    rw [class_zero]
    exact ⟨_, by intro i j; simp [digits], rep_lift A t 0⟩
  map_add' a b := by
    rw [← map_add]
    apply equal_class A (rep_lift A t (a+b)) (integrates_add A (rep_lift A t a) (rep_lift A t b))
    rw [read_digits]
    funext i
    simp [parity, digits]

theorem encode_injective (t : Slot) (ht : Pivot A t) : Function.Injective (encode A t) := by
  suffices ∀ a, encode A t a = 0 → a = 0 by
    intro a b h
    exact sub_eq_zero.mp (this (a-b) (by rw [map_sub,h, sub_self]))
  intro a h
  have ha : Admissible A t a.val := a.property
  obtain ⟨v,hv,hh⟩ := (class_zero A _).mp (show classOf A (rep A t a) = 0 from h)
  have e : ∀ i, A.Active i → v i = digits a.val i := by
    rintro i ⟨g,p,s⟩
    exact (hh.loop_value p s).trans ((rep_lift A t a).loop_value p s).symm
  apply Subtype.ext
  funext i
  by_cases hi : A.Active i
  · have q := (parity_eq _ _).mpr (hv i t)
    rw [e i hi, e t (ht i hi)] at q
    change parity (digits a.val) i = parity (digits a.val) t at q
    rw [read_digits, ha.pivot] at q
    exact q
  · exact ha.off i hi

def diagCycle (c : ℤ) : cycles A :=
  ⟨fun g i => flip A g i * c, by
    have h : Integrates A (fun g i => flip A g i * c) (fun _ => c) := by
      intro g i
      rw [← mul_assoc, twice_flip]
      ring
    apply h.to_cycle
    intro g
    rw [row_on_parity, parity_zero, ← Finset.sum_mul]
    exact Int.dvd_iff_emod_eq_zero.mp (dvd_mul_of_dvd_left
      (Int.dvd_iff_emod_eq_zero.mpr (total_flip A g)) _)⟩

theorem diag_lift (c : ℤ) : Integrates A (diagCycle A c).val (fun _ => c) := by
  intro g i
  change c = A.s g i * c + 2 * (flip A g i * c)
  rw [← mul_assoc, twice_flip]
  ring

theorem diag_zero (c : ℤ) : classOf A (diagCycle A c) = 0 :=
  (class_zero A _).mpr ⟨_, fun _ _ => rfl, diag_lift A c⟩

end Qdp
