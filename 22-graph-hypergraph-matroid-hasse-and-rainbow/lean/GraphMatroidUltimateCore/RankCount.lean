import GraphMatroidUltimateCore.RankExceptional

namespace GraphMatroidUltimate
open GraphMatroidApex Function Subgroup
noncomputable section

variable {p L : ℕ} {G Q : Type*} [CommGroup G] [CommGroup Q]
    {C : Cover p G Q} {H : Subgroup G} [Finite G] (t : RankTower C H)

theorem rankTrace (g : rankGroup C H) {f f' : Maps G} (e : traceOf C f = traceOf C f') :
    traceOf C (rankAct t g f) = traceOf C (rankAct t g f') := by
  obtain ⟨l,a,b,d⟩ := g.property
  have inc (u v : Maps G) (h : traceOf C u = traceOf C v) {x y : Q}
      (hu : traceOf C (rankAct t g u) x y) : traceOf C (rankAct t g v) x y := by
    obtain ⟨z,rfl,rfl⟩ := hu
    obtain ⟨s,rfl⟩ := g.val.1.surjective z
    have ev : traceOf C v (C.π s) (C.π (u.val s)) := by rw [← h]; exact ⟨s,rfl,rfl⟩
    obtain ⟨w,hw,hw'⟩ := ev
    refine ⟨g.val.1 w,?_,?_⟩
    · rw [(d _).1,(d _).1]
      simp only [map_mul,hw]
    · rw [rankActVal,rankActVal,(d _).2,(d _).2]
      simp only [map_mul,hw']
  exact funext fun _ => funext fun _ => propext ⟨inc _ _ e,inc _ _ e.symm⟩

theorem rankTransfer (g : rankGroup C H) (f : Maps G) :
    Nat.card (Layer C (traceOf C f)) = Nat.card (Layer C (traceOf C (rankAct t g f))) := by
  have back (v : Layer C (traceOf C (rankAct t g f))) :
      traceOf C (rankAct t g⁻¹ v.val) = traceOf C f := by
    rw [rankTrace t g⁻¹ v.property,rankActMul,inv_mul_cancel,rankActOne]
  apply Nat.card_congr
  exact ⟨fun v => ⟨_,rankTrace t g v.property⟩,fun v => ⟨_,back v⟩,
    fun v => Subtype.ext (by simp only [rankActMul,inv_mul_cancel,rankActOne]),
    fun v => Subtype.ext (by simp only [rankActMul,mul_inv_cancel,rankActOne])⟩

variable [Fact p.Prime] [Finite Q]

theorem rankPackets (hp : 3 ≤ p) (size : 2*L ≤ Nat.card Q)
    (wide : L*p ≤ 2*Nat.card Q) (card : Nat.card (rankGroup C H) = p^L)
    (g : rankGroup C H) (f : Maps G) (eq : rankAct t g f = f)
    (small : ¬p^L ∣ Nat.card (Layer C (traceOf C f))) : g = 1 := by
  have hf (k : ℕ) : rankAct t (g^k) f = f := by
    induction k with
    | zero => rw [pow_zero,rankActOne]
    | succ k ih => rw [pow_succ',← rankActMul,ih,eq]
  have peel (k : ℕ) (he : g^(p^k) = 1) : g = 1 := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      rw [pow_succ,pow_mul] at he
      apply ih
      by_contra ne
      exact small (rankExceptional t hp size wide _ _ (hf _) he ne)
  exact peel L (by rw [← card]; exact pow_card_eq_one')

include t in
theorem rankCount (hp : 3 ≤ p) (size : 2*L ≤ Nat.card Q)
    (wide : L*p ≤ 2*Nat.card Q) (card : Nat.card (rankGroup C H) = p^L) :
    p^L ∣ Total G := by
  let B : Set (Maps G) := {f | p^L ∣ Nat.card (Layer C (traceOf C f))}
  have bad : p^L ∣ Nat.card B := by
    apply partition (fun f : B => traceOf C f.val)
    intro f
    let e : {z : B // traceOf C z.val = traceOf C f.val} ≃ Layer C (traceOf C f.val) :=
      ⟨fun z => ⟨z.val.val,z.property⟩,
       fun z => ⟨⟨z.val,show p^L ∣ Nat.card (Layer C (traceOf C z.val)) by
         rw [z.property]; exact f.property⟩,z.property⟩,
       fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e]
    exact f.property
  have good : p^L ∣ Nat.card (Bᶜ : Set (Maps G)) := by
    let act (g : rankGroup C H) (f : (Bᶜ : Set (Maps G))) : (Bᶜ : Set (Maps G)) :=
      ⟨rankAct t g f.val,fun h => f.property
        (show p^L ∣ Nat.card (Layer C (traceOf C f.val)) by rw [rankTransfer t g]; exact h)⟩
    rw [← card]
    apply packets act (fun f => ⟨1,Subtype.ext (rankActOne t f.val)⟩)
      (fun g h f => ⟨g*h,Subtype.ext (rankActMul t g h f.val)⟩)
    intro f g h eq
    have e : rankAct t g f.val = rankAct t h f.val := congrArg Subtype.val eq
    apply inv_mul_eq_one.mp
    apply rankPackets t hp size wide card _ f.val _ f.property
    rw [← rankActMul,← e,rankActMul,inv_mul_cancel,rankActOne]
  rw [Total,← Set.ncard_add_ncard_compl B,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact dvd_add bad good

end
end GraphMatroidUltimate
