import NetRestriction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
noncomputable section
namespace NetSound
open NetRestriction SlotArithmetic NetSlices NetHalves BernsteinSound

def entry (u b c p i j k : ℕ) := decode u (slot u p (b*c*i+c*j+k))
def valid (u a b c p : ℕ) := ∀ x y z, unit x → unit y → unit z →
  0 ≤ ev a x (fun i => ev b y (fun j => ev c z (entry u b c p i j)))

theorem flat (u n p : ℕ) (hu : 2 ≤ u) (h : p &&& (digits u n <<< (u-2)) = digits u n <<< (u-2))
    (i : ℕ) (hi : i < n) : 0 ≤ decode u (slot u p i) := by
  apply sub_nonneg.mpr
  exact_mod_cast test u n p i hu hi h

theorem allPos (n : ℕ) (x : ℝ) (hx : unit x) (f : ℕ → ℝ) (hn : 0 < n)
    (h : ∀ i < n, 0 ≤ f i) : 0 ≤ ev n x f :=
  positive _ _ (sub_nonneg.mpr hx.2) hx.1 f _ _ (fun j hj => h _ (by omega))

theorem viaBit (u a b c p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : p &&& (digits u (a*b*c) <<< (u-2)) = digits u (a*b*c) <<< (u-2)) :
    valid u a b c p := by
  intro x y z hx hy hz
  refine allPos _ _ hx _ ha (fun i hi => allPos _ _ hy _ hb (fun j hj =>
    allPos _ _ hz _ hc (fun k hk => flat _ _ _ hu h _ ?_)))
  rw [show b*c*i+c*j+k = idx b c i k j by unfold idx; ring,
    show a*b*c=c*b*a by ring]
  exact addr _ _ _ _ _ _ hi hk hj

theorem cutX (u a b c p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : clean u p) (h : ∀ q, (q = (castNet u a (b*c) 1 p).1 ∨ q = (castNet u a (b*c) 1 p).2) →
      clean u q → valid u a b c q) : valid u a b c p := by
  intro x y z hx hy hz
  obtain ⟨q,t,hq,ht,cl,hl⟩ := branch u a (b*c) 1 p hu ha hp x hx
  apply (h q hq cl t y z ht hy hz).trans
  rw [swap,swap a]
  refine mono _ _ hy _ _ hb (fun j hj => ?_)
  rw [swap,swap a]
  refine mono _ _ hz _ _ hc (fun k hk => ?_)
  have h0 : c*j+k < b*c := by
    rw [mul_comm b c]
    have := Nat.mul_le_mul_left c hj
    rw [Nat.mul_succ] at this
    omega
  unfold val line at hl
  simpa only [idx,entry,Nat.mul_zero,zero_add,Nat.add_assoc] using hl 0 (by decide) _ h0

theorem cutY (u a b c p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : clean u p) (h : ∀ q, (q = (castNet u b c a p).1 ∨ q = (castNet u b c a p).2) →
      clean u q → valid u a b c q) : valid u a b c p := by
  intro x y z hx hy hz
  obtain ⟨q,t,hq,ht,cl,hl⟩ := branch u b c a p hu hb hp y hy
  apply (h q hq cl x t z hx ht hz).trans
  refine mono _ _ hx _ _ ha (fun i hi => ?_)
  rw [swap,swap b]
  refine mono _ _ hz _ _ hc (fun k hk => ?_)
  unfold val line at hl
  simpa only [idx,entry,mul_comm c b] using hl i hi k hk

theorem cutZ (u a b c p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hp : clean u p)
    (h : ∀ q, (q = (castNet u c 1 (a*b) p).1 ∨ q = (castNet u c 1 (a*b) p).2) →
      clean u q → valid u a b c q) : valid u a b c p := by
  intro x y z hx hy hz
  obtain ⟨q,t,hq,ht,cl,hl⟩ := branch u c 1 (a*b) p hu hc hp z hz
  apply (h q hq cl x y t hx hy ht).trans
  refine mono _ _ hx _ _ ha (fun i hi => mono _ _ hy _ _ hb (fun j hj => ?_))
  have hh : b*i+j < a*b := by
    rw [mul_comm a b]
    have := Nat.mul_le_mul_left b hi
    rw [Nat.mul_succ] at this
    omega
  unfold val line at hl
  
  unfold entry
  simpa only [idx,one_mul,add_zero,Nat.mul_add,← Nat.mul_assoc,mul_comm c b]
    using hl (b*i+j) hh 0 (by decide)

theorem packed (u k s n p : ℕ) :
    castNet u k s n p =
      let copies := digits u (s*k*n)
      let w := u*s
      let edge := (((1 <<< (u*(s*k*n)))-1)/((1 <<< (w*k))-1))*((1 <<< w)-1)
      gather w (copies*((1 <<< (u-1))-1)) edge (edge <<< (w*(k-1))) (k-1) p := by
  simp only [castNet,keep,plane,stripe,digits,Nat.shiftLeft_eq,one_mul,Nat.mul_assoc]

theorem checkSound (a b c d i p : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : clean 80 p) (h : check a b c d i p = true) : valid 80 a b c p := by
  induction d generalizing i p with
  | zero =>
    simp only [check,beq_iff_eq] at h
    exact viaBit _ _ _ _ _ (by decide) ha hb hc h
  | succ d ih =>
    rw [check] at h
    dsimp only at h
    split at h
    · rename_i he
      exact viaBit _ _ _ _ _ (by decide) ha hb hc (beq_iff_eq.mp he)
    rw [Bool.and_eq_true] at h
    by_cases hx : i = 0
    · apply cutX _ _ _ _ _ (by decide) ha hb hc hp
      intro q hq hcl
      rw [packed,show b*c*a*1=a*b*c by ring] at hq
      simp only [beq_iff_eq,hx,↓reduceIte] at h
      rcases hq with rfl|rfl
      · exact ih _ _ hcl h.1
      · exact ih _ _ hcl h.2
    by_cases hy : i = 1
    · apply cutY _ _ _ _ _ (by decide) ha hb hc hp
      intro q hq hcl
      rw [packed,show c*b*a=a*b*c by ring] at hq
      simp only [beq_iff_eq,hy,↓reduceIte] at h
      rcases hq with rfl|rfl
      · exact ih _ _ hcl h.1
      · exact ih _ _ hcl h.2
    apply cutZ _ _ _ _ _ (by decide) ha hb hc hp
    intro q hq hcl
    rw [packed,show 1*c*(a*b)=a*b*c by ring,Nat.mul_one] at hq
    simp only [beq_iff_eq,hx,hy,↓reduceIte] at h
    rcases hq with rfl|rfl
    · exact ih _ _ hcl h.1
    · exact ih _ _ hcl h.2

def row (u b p i j : ℕ) := decode u (slot u p (b*i+j))
def patch (u a b h p : ℕ) :=
  if h = 0 then ∀ i < a, ∀ y, unit y → 0 ≤ ev b y (row u b p i)
  else ∀ x y, unit x → unit y → 0 ≤ ev a x (fun i => ev b y (row u b p i))

theorem easy (u a b h p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (he : p &&& (digits u (a*b) <<< (u-2)) = digits u (a*b) <<< (u-2)) :
    patch u a b h p := by
  have hr (i : ℕ) (hi : i < a) (y : ℝ) (hy : unit y) : 0 ≤ ev b y (row u b p i) := by
    refine allPos _ _ hy _ hb (fun j hj => flat _ _ _ hu he _ ?_)
    have := Nat.mul_le_mul_left b hi
    rw [Nat.mul_succ] at this
    rw [mul_comm a b]
    omega
  unfold patch
  split
  · exact hr
  exact fun x y hx hy => allPos _ _ hx _ ha (fun i hi => hr _ hi y hy)

theorem rows (u a b h p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (hp : clean u p) (hc : ∀ q, (q = (castNet u b 1 a p).1 ∨ q = (castNet u b 1 a p).2) →
      clean u q → patch u a b h q) : patch u a b h p := by
  have H (y : ℝ) (hy : unit y) : ∃ q t, patch u a b h q ∧ unit t ∧
      ∀ i < a, ev b t (row u b q i) ≤ ev b y (row u b p i) := by
    obtain ⟨q,t,hq,ht,cl,hl⟩ := branch u b 1 a p hu hb hp y hy
    refine ⟨q,t,hc _ hq cl,ht,fun i hi => ?_⟩
    unfold val line at hl
    unfold row
    simpa only [idx,one_mul,add_zero] using hl i hi 0 (by decide)
  by_cases h0 : h = 0 <;> simp only [patch,h0,↓reduceIte] at H ⊢
  · intro i hi y hy
    obtain ⟨q,t,hq,ht,e⟩ := H y hy
    exact (hq i hi t ht).trans (e i hi)
  intro x y hx hy
  obtain ⟨q,t,hq,ht,e⟩ := H y hy
  exact (hq x t hx ht).trans (mono _ _ hx _ _ ha e)

theorem cols (u a b h p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b) (hh : h ≠ 0)
    (hp : clean u p) (hc : ∀ q, (q = (castNet u a b 1 p).1 ∨ q = (castNet u a b 1 p).2) →
      clean u q → patch u a b h q) : patch u a b h p := by
  simp only [patch,ite_eq_right hh] at hc ⊢
  intro x y hx hy
  obtain ⟨q,t,hq,ht,cl,hl⟩ := branch u a b 1 p hu ha hp x hx
  apply (hc q hq cl t y ht hy).trans
  rw [swap,swap a]
  refine mono _ _ hy _ _ hb (fun j hj => ?_)
  unfold val line at hl
  simpa only [idx,row,Nat.mul_zero,zero_add] using hl 0 (by decide) j hj

theorem surfaceSound (u a b h d i p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (hw : h = 0 → 1 < b) (hp : clean u p) (he : surface u a b h d i p = true) :
    patch u a b h p := by
  induction d generalizing i p with
  | zero =>
    simp only [surface,beq_iff_eq,Nat.mul_assoc u a b] at he
    exact easy _ _ _ _ _ hu ha hb he
  | succ d ih =>
    rw [surface] at he
    simp only [Nat.mul_assoc u a b] at he
    split at he
    · rename_i hf
      exact easy _ _ _ _ _ hu ha hb (beq_iff_eq.mp hf)
    rw [Bool.and_eq_true] at he
    by_cases e : (decide (b > 1) && (decide (i ≥ 3) || h == 0)) = true
    · apply rows _ _ _ _ _ hu ha hb hp
      intro q hq hcl
      rw [packed,show 1*b*a=a*b by ring,Nat.mul_one] at hq
      simp only [ite_eq_left e] at he
      rcases hq with rfl|rfl
      · exact ih _ _ hcl he.1
      · exact ih _ _ hcl he.2
    have hh : h ≠ 0 := fun hh => e (by simp [hh,hw hh])
    apply cols _ _ _ _ _ hu ha hb hh hp
    intro q hq hcl
    rw [packed,show b*a*1=a*b by ring] at hq
    simp only [ite_eq_right e] at he
    rcases hq with rfl|rfl
    · exact ih _ _ hcl he.1
    · exact ih _ _ hcl he.2
theorem initial (u n p : ℕ) (hu : 0 < u) (h : legal u n p = true) : clean u p := by
  have he : p &&& keep u n = p := by
    unfold keep
    simpa only [legal,beq_iff_eq,digits,Nat.shiftLeft_eq,one_mul] using h
  intro i
  rw [← he,maskAnd]
  apply lt_of_le_of_lt Nat.and_le_right
  rw [keepSlot _ _ _ hu]
  have h0 : 0 < (2:ℕ)^(u-1) := by positivity
  split <;> omega

theorem tensor (a b c p : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (legal 80 (a*b*c) p && check a b c 44 0 p) = true) : valid 80 a b c p := by
  rw [Bool.and_eq_true] at h
  obtain ⟨hl,hr⟩ := h
  exact checkSound a b c 44 0 p ha hb hc (initial _ _ _ (by decide) hl) hr

theorem sheet (u a b h p : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hb : 0 < b) (hw : h = 0 → 1 < b)
    (he : (legal u (a*b) p && surface u a b h 44 0 p) = true) : patch u a b h p := by
  rw [Bool.and_eq_true] at he
  obtain ⟨hl,hr⟩ := he
  exact surfaceSound u a b h 44 0 p hu ha hb hw (initial _ _ _ (by omega) hl) hr
end NetSound

#print axioms NetSound.flat
#print axioms NetSound.allPos
#print axioms NetSound.viaBit
#print axioms NetSound.cutX
#print axioms NetSound.cutY
#print axioms NetSound.cutZ
#print axioms NetSound.packed
#print axioms NetSound.checkSound
#print axioms NetSound.easy
#print axioms NetSound.rows
#print axioms NetSound.cols
#print axioms NetSound.surfaceSound
#print axioms NetSound.initial
#print axioms NetSound.tensor
#print axioms NetSound.sheet
