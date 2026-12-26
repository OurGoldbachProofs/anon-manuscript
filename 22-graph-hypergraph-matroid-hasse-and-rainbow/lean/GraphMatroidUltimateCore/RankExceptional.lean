import GraphMatroidUltimateCore.RankLayers

namespace GraphMatroidUltimate
open GraphMatroidApex Function Subgroup
noncomputable section

variable {G Q : Type*} [CommGroup G] [CommGroup Q] {p : ℕ}
    {C : Cover p G Q} {H : Subgroup G} {L : ℕ}

theorem rankMovingPair {A : Type*} [Group A] (l : Q →* A) (a : A)
    (ne : ∃ x, l x * a ≠ 1) :
    ∃ u : Q, ∀ x : Q, l x * a ≠ 1 ∨ l (u*x) * a ≠ 1 := by
  by_cases h : ∃ u, l u ≠ 1
  · obtain ⟨u,hu⟩ := h
    refine ⟨u,fun x => or_iff_not_imp_left.mpr fun he => ?_⟩
    rw [map_mul,mul_assoc,not_not.mp he,mul_one]
    exact hu
  · push Not at h
    obtain ⟨y,hy⟩ := ne
    rw [h] at hy
    exact ⟨1,fun x => Or.inl (by rw [h]; exact hy)⟩

variable [Finite G] (t : RankTower C H)

theorem rankFixRow (g : rankGroup C H) (f : Maps G) (eq : rankAct t g f = f)
    (x : G) : f.val (g.val.1 x) = g.val.2 (f.val x) := by
  rw [← rankActVal t g f x,eq]

theorem rankRowDetect (g : rankGroup C H) (f : Maps G) (eq : rankAct t g f = f)
    (h : ∀ x, g.val.1 x = x) : g = 1 := by
  refine Subtype.ext (Prod.ext (Equiv.ext h) (Equiv.ext fun y => ?_))
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective f.property.1 y
  rw [← rankFixRow t g f eq,h]
  rfl

variable [Fact p.Prime] [Finite Q]
theorem rankExceptional (hp : 3 ≤ p) (size : 2*L ≤ Nat.card Q)
    (wide : L*p ≤ 2*Nat.card Q) (g : rankGroup C H) (f : Maps G)
    (eq : rankAct t g f = f) (hg : g^p = 1) (ne : g ≠ 1) :
    p^L ∣ Nat.card (Layer C (traceOf C f)) := by
  let S := traceOf C f
  let F : Layer C S := ⟨f,rfl⟩
  obtain ⟨l,a,b,e⟩ := g.property
  have rp : g.val.1^p = 1 := by
    simpa using congrArg (fun k : rankGroup C H => k.val.1) hg
  have cp : g.val.2^p = 1 := by
    simpa using congrArg (fun k : rankGroup C H => k.val.2) hg
  have small := rankDisplacement t hp g.val.1 rp l a (fun x => (e x).1)
  have lsmall (z : Q) : C.π (l z) = 1 := by
    have ha : C.π a = 1 := by simpa using small 1
    obtain ⟨x,rfl⟩ := C.onto z
    simpa [ha] using small x
  have row (x : G) : C.π (g.val.1 x) = C.π x := by
    rw [(e x).1,mul_assoc,map_mul,small,mul_one]
  have col (y : G) : C.π (g.val.2 y) = C.π y * C.π b := by
    rw [(e y).2,map_mul,map_mul,lsmall,mul_one]
  by_cases hb : C.π b = 1
  · have moves : ∃ x, l x * a ≠ 1 := by
      by_contra! h
      apply ne
      apply rankRowDetect t g f eq
      intro x
      rw [(e x).1,mul_assoc,← Subgroup.coe_mul,h,Subgroup.coe_one,mul_one]
    have pure (z : Q) (m : l z * a ≠ 1) : Pure S z := by
      obtain ⟨x,rfl⟩ := C.onto z
      obtain ⟨i,hi⟩ := C.lift ((map_one C.π).trans (small x).symm)
      rw [mul_one] at hi
      have nz : i ≠ 0 := by
        intro h
        rw [h,C.zero] at hi
        exact m (Subtype.ext hi.symm)
      apply onePure F x i nz
      intro v hv
      have t' : C.z i * v = g.val.1 v := by
        rw [hi,(e _).1,hv,mul_assoc v]
        exact mul_comm _ _
      change C.π (f.val _) = C.π (f.val v)
      rw [t',rankFixRow t g f eq,col,hb,mul_one]
    obtain ⟨u,hu⟩ := rankMovingPair l a moves
    exact rankManyPure F size (fun x => u*x) (fun _ _ h => mul_left_cancel h)
      (fun x => (hu x).imp (pure x) (pure (u*x)))
  · have iter (n : ℕ) : C.π ((g.val.2^n) 1) = C.π b ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,col,ih,pow_succ]
    have hbp : C.π b ^ p = 1 := by rw [← iter,cp,Equiv.Perm.one_apply,map_one]
    apply rankPeriod F _ (orderOf_eq_prime hbp hb) _ wide
    rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨_,row x,by rw [rankFixRow t g f eq,col]⟩

end
end GraphMatroidUltimate
