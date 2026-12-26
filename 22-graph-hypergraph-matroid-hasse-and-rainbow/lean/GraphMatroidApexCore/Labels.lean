import GraphMatroidApexCore.Actions

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

variable {C : Cover p G Q} {S : Support Q}
def bump (C : Cover p G Q) (r : Q → K) : G ≃ G where
  toFun x := C.z (r (C.π x)) * x
  invFun x := C.z (-r (C.π x)) * x
  left_inv x := by simp [C.kill,← mul_assoc,← C.add,C.zero]
  right_inv x := by simp [C.kill,← mul_assoc,← C.add,C.zero]

theorem bumpπ (r : Q → K) (x : G) : C.π (bump C r x) = C.π x := by simp [bump,C.kill]
theorem bumpEq (r s : Q → K) (x : G) :
    bump C r (bump C s x) = C.z (r (C.π x)+s (C.π x)) * x := by
  change C.z (r (C.π (bump C s x))) * _ = _
  rw [bumpπ,C.add,mul_assoc]
  rfl

theorem both (r c t : Q → K) (x y : G) (h : r (C.π x)+c (C.π y) = t (C.π x * C.π y)) :
    bump C r x * bump C c y = bump C t (x*y) := by
  change C.z _ * x * (C.z _ * y) = C.z _ * _
  rw [map_mul,← h,C.add,mul_assoc,mul_assoc, (C.central (c (C.π y)) x).left_comm]

theorem onePure (f : Layer C S) (x : G)
    (a : K) (ha : a ≠ 0)
    (e : ∀ u, C.π u = C.π x → C.π (f.val.val (C.z a * u)) = C.π (f.val.val u)) :
    Pure S (C.π x) := by
  have q (i : K) : C.π (f.val.val (C.z i * x)) = C.π (f.val.val x) := by
    have b := spread a ha (fun j => C.π (f.val.val (C.z j * x)))
      (fun j => by rw [C.add,mul_assoc]; exact e _ (by simp [C.kill])) i
    simpa [C.zero] using b
  intro y w hy hw
  rw [← f.property] at hy hw
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨u,hu,rfl⟩ := hw
  obtain ⟨i,rfl⟩ := C.lift hv.symm
  obtain ⟨j,rfl⟩ := C.lift hu.symm
  exact (q i).trans (q j).symm

def Quiet (S : Support Q) (r c : Q → K) : Prop :=
  ∀ x y, S x y → (r x+c y = 0 → r x = 0) ∧ (¬Pure S x → r x = 0 ∧ c y = 0)

theorem quietEq (f : Layer C S) (r c : Q → K)
    (h : ∀ x, f.val.val (bump C r x) = bump C c (f.val.val x)) : Quiet S r c := by
  intro x y he
  rw [← f.property] at he
  obtain ⟨u,rfl,rfl⟩ := he
  have row : r (C.π u) = 0 → c (C.π (f.val.val u)) = 0 := by
    intro hr
    have a := h u
    simp only [bump,Equiv.coe_fn_mk,hr,C.zero,one_mul] at a
    apply C.inj
    rw [C.zero]
    exact mul_right_cancel (a.symm.trans (one_mul _).symm)
  constructor
  · intro hm
    have e := both (C := C) r c (fun _ => 0) u (f.val.val u) hm
    rw [← h] at e
    have eq := f.val.property.2 (a₁ := bump C r u) (a₂ := u) (by simpa [bump,C.zero] using e)
    apply C.inj
    rw [C.zero]
    exact mul_right_cancel (eq.trans (one_mul u).symm)
  · intro hn
    suffices hh : r (C.π u) = 0 from ⟨hh,row hh⟩
    by_contra ha
    apply hn
    apply onePure f u _ ha
    intro v hv
    rw [← hv]
    exact (congrArg C.π (h v)).trans (bumpπ _ _)

structure Labels (p : ℕ) (S : Support Q) (A : Type*) [AddCommGroup A] where
  r : A → Q → ZMod p
  c : A → Q → ZMod p
  t : A → Q → ZMod p
  rs : ∀ a b x, r (a+b) x = r a x+r b x
  cs : ∀ a b x, c (a+b) x = c a x+c b x
  ok : ∀ a x y, S x y → r a x+c a y = t a (x*y)

variable [AddCommGroup A] (L : Labels p S A)
def adjust (a : A) (f : Layer C S) : Layer C S := by
  let R := bump C (L.r a)
  let B := bump C (L.c a)
  have good (x y : G) (h : R x * B (f.val.val x) = R y * B (f.val.val y)) : x = y := by
    rw [show R x * B (f.val.val x) = bump C (L.t a) (x*f.val.val x) from
      both _ _ _ _ _ (L.ok a _ _ (edge f x)), show R y * B (f.val.val y) = _ from
      both (C:=C) (L.r a) (L.c a) (L.t a) _ _ (L.ok a _ _ (edge f y))] at h
    exact f.val.property.2 ((bump C _).injective h)
  refine ⟨carry R B f.val good, ?_⟩
  funext x y
  apply propext
  rw [← congrFun (congrFun f.property x) y]
  constructor
  · rintro ⟨v,hv,hw⟩
    obtain ⟨u,rfl⟩ := R.surjective v
    rw [carried] at hw
    exact ⟨u,(bumpπ _ _).symm.trans hv,(bumpπ _ _).symm.trans hw⟩
  · rintro ⟨u,hu,hw⟩
    exact ⟨R u,(bumpπ _ _).trans hu,by rw [carried]; exact (bumpπ _ _).trans hw⟩

theorem adjusted (a : A) (f : Layer C S) (x : G) :
    (adjust L a f).val.val (bump C (L.r a) x) = bump C (L.c a) (f.val.val x) :=
  by simp [adjust,carry]

theorem labelCount [Finite G] [Finite A] (C : Cover p G Q)
    (h : ∀ a, Quiet S (L.r a) (L.c a) → a = 0) : Nat.card A ∣ Nat.card (Layer C S) := by
  have sum (i j : A) (f : Layer C S) : adjust L i (adjust L j f) = adjust L (i+j) f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    obtain ⟨u,rfl⟩ := (bump C (L.r (i+j))).surjective x
    rw [adjusted,show bump C (L.r (i+j)) u = bump C (L.r i) (bump C (L.r j) u) by
          rw [bumpEq,← L.rs]; rfl,adjusted,adjusted,bumpEq,← L.cs]
    rfl
  have zero (f : Layer C S) : adjust L 0 f = f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    have hr : L.r 0 (C.π x) = 0 := by simpa using (L.rs 0 0 (C.π x)).symm
    have hc : L.c 0 (C.π (f.val.val x)) = 0 := by simpa using (L.cs 0 0 (C.π (f.val.val x))).symm
    simpa only [bump,Equiv.coe_fn_mk,hr,hc,C.zero,one_mul] using adjusted L 0 f x
  apply packets (adjust L) (fun f => ⟨0,zero f⟩) (fun i j f => ⟨_,sum i j f⟩)
  intro f a b he
  have eq : adjust L (a-b) f = f := by
    rw [sub_eq_neg_add,← sum,show adjust L a f = adjust L b f from he,sum,neg_add_cancel,zero]
  apply sub_eq_zero.mp
  apply h
  apply quietEq f
  intro x
  have e := adjusted L (a-b) f x
  rw [eq] at e
  exact e

end
end GraphMatroidApex
