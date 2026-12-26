import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV5.RealSigns

/-- The symplectic quotient with two scalar coordinates, each used twice.
The entries encode the nonzero vectors with index one below their value. -/
def planes : List Nat :=
  [7,25,97,642,1282,2184,3136,4360,4672,8352,9232,12292,16672,16912,18436]

/-- In the alternating scalar case, two constraints force the third.
The third is the plane of the free scalar. -/
theorem third_plane : ∀ x ∈ planes, x &&& 16672 ≠ 0 → x &&& 4672 ≠ 0 →
    x &&& 25 ≠ 0 := by decide +kernel

theorem exclude_two (S : Nat → Prop) (valid : ∀ x, S x → x ∈ planes)
    (projection : ∃ x, S x ∧ x &&& 25 = 0) :
    ¬ (∀ x, S x → x &&& 16672 ≠ 0 ∧ x &&& 4672 ≠ 0) := by
  rintro both
  obtain ⟨x,hx,e⟩ := projection
  exact third_plane x (valid x hx) (both x hx).1 (both x hx).2 e

/-- A single projection witness tests all the forbidden labels together. -/
theorem simultaneous {A B C : Type} (test : A → B → Prop) (hit : A → C → Prop)
    (domain : A → Prop) (bad : C → Prop)
    (sep : ∀ b, ∃ a, domain a ∧ test a b)
    (univ : ∀ c, bad c → ∀ a, domain a → hit a c) :
    ∀ b, ∃ a, test a b ∧ ∀ c, bad c → hit a c := by
  intro b
  obtain ⟨a,h,hb⟩ := sep b
  exact ⟨a,hb,fun c hc => univ c hc a h⟩

theorem budget (old lost residual : Nat) (small : residual ≤ 1)
    (failure : 2 ≤ old - lost + residual) :
    1 ≤ old - lost ∧ (old - lost = 1 → residual = 1) := by omega

/-- When one of the three ranks exceeds one, the family check below has
no implication. The finite table input is stated separately. -/
def Contains (m x : Nat) : Prop := m &&& x = x

theorem lift_three (a b c x y z : Nat)
    (ha : Contains a x) (hb : Contains b y) (hc : Contains c z)
    (meet : x &&& y &&& z ≠ 0) : a &&& b &&& c ≠ 0 := by
  unfold Contains at ha hb hc
  intro zero
  apply meet
  calc
    _ = (a &&& x) &&& (b &&& y) &&& (c &&& z) := by rw [ha,hb,hc]
    _ = (a &&& b &&& c) &&& (x &&& y &&& z) := by ac_rfl
    _ = 0 := by rw [zero,Nat.zero_and]

theorem restricted_triple {E : Type} (rank mask : E → Nat) (table : List Nat)
    (coverage : ∀ e, rank e ≤ 1 → ∃ x ∈ table, Contains (mask e) x)
    (passed : ∀ x ∈ table, ∀ y ∈ table, ∀ z ∈ table, x &&& y &&& z ≠ 0)
    (a b c : E) (ha : rank a ≤ 1) (hb : rank b ≤ 1) (hc : rank c ≤ 1) :
    mask a &&& mask b &&& mask c ≠ 0 := by
  obtain ⟨x,ix,hx⟩ := coverage a ha
  obtain ⟨y,iy,hy⟩ := coverage b hb
  obtain ⟨z,iz,hz⟩ := coverage c hc
  exact lift_three _ _ _ _ _ _ hx hy hz (passed x ix y iy z iz)

theorem counterexample_needs_rank {E : Type} (rank mask : E → Nat) (table : List Nat)
    (coverage : ∀ e, rank e ≤ 1 → ∃ x ∈ table, Contains (mask e) x)
    (passed : ∀ x ∈ table, ∀ y ∈ table, ∀ z ∈ table, x &&& y &&& z ≠ 0)
    (a b c : E) (failure : mask a &&& mask b &&& mask c = 0) :
    2 ≤ rank a ∨ 2 ≤ rank b ∨ 2 ≤ rank c := by
  have h := restricted_triple rank mask table coverage passed a b c
  by_cases u : rank a ≤ 1
  · by_cases v : rank b ≤ 1
    · by_cases w : rank c ≤ 1
      · exact (h u v w failure).elim
      · omega
    · omega
  · omega


/-- The two inactive masks may be replaced by any certified subsets.
Outside the distinguished half the third mask loses at most one sign.
On the half, each projection must retain one common witness for all
the signs that would have to be forbidden. -/
theorem one_active {I S T Y : Type}
    (half : I → Prop) (x y z X Y' : I → S → Prop)
    (proj : T → Y → Prop) (hit : Y → I → S → Prop)
    (cx : ∀ i s, x i s → X i s) (cy : ∀ i s, y i s → Y' i s)
    (outside : ∀ i, ¬half i → ∀ s t, ¬z i s → ¬z i t → s = t)
    (shared : ∀ t, ∃ w, proj t w ∧ ∀ i, half i → ∀ s, ¬z i s → hit w i s)
    (finiteTest :
      (∀ i, ¬half i → ∀ s t, x i s → y i s → x i t → y i t → s = t) →
      ∃ t, ∀ w, proj t w → ∃ i s, half i ∧ x i s ∧ y i s ∧ ¬hit w i s) :
    ∃ i s, X i s ∧ Y' i s ∧ z i s := by
  apply Classical.byContradiction
  intro miss
  have excluded : ∀ i s, x i s → y i s → ¬z i s :=
    fun i s hx hy hz => miss ⟨i,s,cx i s hx,cy i s hy,hz⟩
  obtain ⟨t,no⟩ := finiteTest (fun i hi a b xa ya xb yb =>
    outside i hi a b (excluded i a xa ya) (excluded i b xb yb))
  obtain ⟨w,p,h⟩ := shared t
  obtain ⟨i,s,hi,hx,hy,nh⟩ := no w p
  exact nh (h i hi s (excluded i s hx hy))

/-- In a product of two real choices a common witness survives whenever
three exclusions remove at most one corner each. -/
theorem common_corner :
    ∀ a ∈ [7,11,13,14,15], ∀ b ∈ [7,11,13,14,15], ∀ c ∈ [7,11,13,14,15],
      (a &&& b &&& c : Nat) ≠ 0 := by decide +kernel

theorem count_triples :
    646*647*648 = 6*45139896 ∧ 670*671*672 = 6*50351840 ∧
    520*521*522 = 6*23570040 ∧ 1382*1383*1384 = 6*440874584 := by
  decide +kernel

end NumberFieldTwoTorsionV5.RealSigns
