import UniversalTwoTorsion.Virtual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace UniversalTwoTorsion.Virtual

/-- Coordinates are the two entries for each of -1,5,2 in that order. -/
abbrev V := Fin 6 → ZMod 2

def hilbert (x y : V) : ZMod 2 :=
    x 0 * y 1 + y 0 * x 1 + x 2 * y 5 + y 2 * x 5 + x 3 * y 4 + y 3 * x 4

def Lagrangian (W : Submodule (ZMod 2) V) : Prop :=
  Module.finrank (ZMod 2) W = 3 ∧ ∀ x ∈ W, ∀ y ∈ W, hilbert x y = 0

def digit (x : ZMod 2) : Bool := x != 0

def enc (x : V) : ℕ :=
  Nat.bit (digit (x 0)) (Nat.bit (digit (x 1)) (Nat.bit (digit (x 2))
    (Nat.bit (digit (x 3)) (Nat.bit (digit (x 4)) (Nat.bit (digit (x 5)) 0)))))

theorem enc_zero : enc 0 = 0 := by decide +kernel

theorem enc_add (x y : V) : enc (x + y) = enc x ^^^ enc y := by
  have h : ∀ a b : ZMod 2, digit (a+b) = (digit a != digit b) := by decide +kernel
  simp only [enc, Pi.add_apply, h, Nat.xor_bit, Nat.xor_zero]

theorem enc_bit (x : V) (i : Fin 6) : (enc x).testBit i = digit (x i) := by
  fin_cases i <;> simp [enc, Nat.testBit_bit_succ]

theorem enc_inj : Function.Injective enc := by
  have h : ∀ a b : ZMod 2, digit a = digit b → a = b := by decide +kernel
  intro x y e
  funext i
  exact h _ _ (by rw [← enc_bit, ← enc_bit, e])

theorem enc_lt (x : V) : enc x < 64 := by
  have h (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
  have s := h (digit (x 0))
  have t := h (digit (x 1))
  have u := h (digit (x 2))
  have v := h (digit (x 3))
  have w := h (digit (x 4))
  have z := h (digit (x 5))
  simp only [enc, Nat.bit_val]
  omega

theorem enc_surj {n : ℕ} (hn : n < 64) : ∃ x, enc x = n := by
  let f : V → Fin 64 := fun x => ⟨enc x, enc_lt x⟩
  have inj : Function.Injective f := fun _ _ h => enc_inj (congrArg Fin.val h)
  have eqc : Fintype.card V = Fintype.card (Fin 64) := by
    simp [V, ZMod.card]
  obtain ⟨x, e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eqc⟩).2 ⟨n, hn⟩
  exact ⟨x, congrArg Fin.val e⟩

theorem symp_enc (x y : V) : symp (enc x) (enc y) = 0 ↔ hilbert x y = 0 := by
  have h (n : ℕ) : n &&& 1 = 0 ↔ n.testBit 0 = false := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    simp only [decide_eq_false_iff_not]
    omega
  have ha : ∀ a b : ZMod 2, digit (a+b) = (digit a ^^ digit b) := by decide +kernel
  have hm : ∀ a b : ZMod 2, digit (a*b) = (digit a && digit b) := by decide +kernel
  have hz : ∀ a : ZMod 2, digit a = false ↔ a = 0 := by decide +kernel
  rw [symp, h, ← hz]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero,
    hilbert, ha, hm]
  simp [enc, Nat.testBit_bit_succ]

theorem mask_bit (r : List ℕ) (i : ℕ) : (mask r).testBit i = true ↔ i ∈ r := by
  induction r with
  | nil => simp [mask]
  | cons a r ih =>
    change ((1 <<< a) ||| mask r).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, List.mem_cons]
    exact or_congr (by omega) Iff.rfl

/-- Every row in the catalogue is an eight-element binary subspace. -/
theorem valid_iff {r : List ℕ} (hr : r ∈ catalogue) :
    r.length = 8 ∧ r.Nodup ∧ 0 ∈ r ∧
    ∀ x ∈ r, x < 64 ∧ ∀ y ∈ r, symp x y = 0 ∧ x ^^^ y ∈ r := by
  have h := List.all_eq_true.mp catalogue_size.2.2 r hr
  simpa only [validRows, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem, and_assoc] using h

def Represents (m : ℕ) (W : Submodule (ZMod 2) V) : Prop :=
  ∀ x, x ∈ W ↔ m.testBit (enc x) = true

theorem mask_space {m : ℕ} (hm : m ∈ lag) :
    ∃! W, Lagrangian W ∧ Represents m W := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hl,hn,h0,h⟩ := valid_iff hr
  let W : Submodule (ZMod 2) V :=
    { carrier := {x | enc x ∈ r}
      zero_mem' := show enc 0 ∈ r by rw [enc_zero]; exact h0
      add_mem' := by
        intro x y hx hy
        show enc (x+y) ∈ r
        rw [enc_add]
        exact ((h _ hx).2 _ hy).2
      smul_mem' := by
        intro a x hx
        have ha : a = 0 ∨ a = 1 := by revert a; decide +kernel
        rcases ha with rfl | rfl
        · rw [zero_smul]
          show enc 0 ∈ r
          rwa [enc_zero]
        · rwa [one_smul] }
  have spec (x : V) : x ∈ W ↔ enc x ∈ r := Iff.rfl
  have rep : Represents (mask r) W := fun x => (spec x).trans (mask_bit _ _).symm
  have e : Function.Injective (fun x : W => enc x) :=
    fun _ _ eq => Subtype.ext (enc_inj eq)
  classical
  have img : Finset.univ.image (fun x : W => enc x) = r.toFinset := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro he
      obtain ⟨x,rfl⟩ := enc_surj (h _ he).1
      exact ⟨⟨x,he⟩,rfl⟩
  have card := congrArg Finset.card img
  rw [Finset.card_image_of_injective _ e, Finset.card_univ,
    List.toFinset_card_of_nodup hn, hl, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at card
  refine ⟨W, ⟨⟨?_, ?_⟩, rep⟩, ?_⟩
  · exact (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective card
  · intro x hx y hy
    exact (symp_enc x y).mp ((h _ hx).2 _ hy).1
  · intro Y hy
    exact Submodule.ext (fun x => (hy.2 x).trans (rep x).symm)

private theorem minimum_outside (s t : Finset ℕ) (card : t.card < s.card)
    (cls : ∀ x ∈ s, ∀ y ∈ s, x ^^^ y ∈ s)
    (clt : ∀ x ∈ t, ∀ y ∈ t, x ^^^ y ∈ t) :
    ∃ z ∈ s, z ∉ t ∧ (∀ w ∈ s, w ∉ t → z ≤ w) ∧
      ∀ w ∈ s, w ∈ t → w ≠ 0 → z < w ^^^ z := by
  obtain ⟨a,ha,hna⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  have hs : (s \ t).Nonempty := ⟨a, Finset.mem_sdiff.mpr ⟨ha,hna⟩⟩
  let z := (s \ t).min' hs
  obtain ⟨hz,hzt⟩ := Finset.mem_sdiff.mp ((s \ t).min'_mem hs)
  have hmin : ∀ w ∈ s, w ∉ t → z ≤ w :=
    fun w hw hn => Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hw,hn⟩)
  refine ⟨z,hz,hzt,hmin,?_⟩
  intro w hw hwt h0
  have hn : w ^^^ z ∉ t := by
    intro he
    have hf := clt _ hwt _ he
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hf
    exact hzt hf
  refine lt_of_le_of_ne (hmin _ (cls _ hw _ hz) hn) ?_
  exact fun e => h0 (Nat.xor_left_inj.mp (show w ^^^ z = 0 ^^^ z by simpa using e.symm))

private theorem small_closed (x y : ℕ) :
    ∀ a ∈ ({0,x,y,x ^^^ y} : Finset ℕ), ∀ b ∈ ({0,x,y,x ^^^ y} : Finset ℕ),
      a ^^^ b ∈ ({0,x,y,x ^^^ y} : Finset ℕ) := by
  intro a ha b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [Nat.xor_comm]

private theorem include_rows {x y z : ℕ} (hx : x < 64) (h0 : x ≠ 0) (hy : y < 64)
    (hz : z < 64) (hs : second x y = true) (ht : third x y z = true) :
    rows x y z ∈ catalogue := by
  apply List.mem_flatMap.mpr
  refine ⟨x, List.mem_range.mpr hx, ?_⟩
  simp only [beq_iff_eq, h0, ↓reduceIte]
  apply List.mem_flatMap.mpr
  refine ⟨y, List.mem_filter.mpr ⟨List.mem_range.mpr hy,hs⟩,?_⟩
  exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨List.mem_range.mpr hz,ht⟩,rfl⟩

theorem space_mask {W : Submodule (ZMod 2) V} (hW : Lagrangian W) :
    ∃ m ∈ lag, Represents m W := by
  classical
  let s := Finset.univ.image (fun x : W => enc x)
  have mem (n : ℕ) : n ∈ s ↔ ∃ x ∈ W, enc x = n := by simp [s]
  have eq (x : V) : x ∈ W ↔ enc x ∈ s := by
    rw [mem]
    exact ⟨fun h => ⟨x,h,rfl⟩, fun ⟨_,h,e⟩ => enc_inj e ▸ h⟩
  have bd (n : ℕ) (hn : n ∈ s) : n < 64 := by
    obtain ⟨x,_,rfl⟩ := (mem _).mp hn
    exact enc_lt x
  have iso (m : ℕ) (hm : m ∈ s) (n : ℕ) (hn : n ∈ s) : symp m n = 0 := by
    obtain ⟨x,hx,rfl⟩ := (mem _).mp hm
    obtain ⟨y,hy,rfl⟩ := (mem _).mp hn
    exact (symp_enc x y).mpr (hW.2 _ hx _ hy)
  have cls (m : ℕ) (hm : m ∈ s) (n : ℕ) (hn : n ∈ s) : m ^^^ n ∈ s := by
    obtain ⟨x,hx,rfl⟩ := (mem _).mp hm
    obtain ⟨y,hy,rfl⟩ := (mem _).mp hn
    exact (mem _).mpr ⟨x+y, W.add_mem hx hy, enc_add x y⟩
  have card : s.card = 8 := by
    have e : Function.Injective (fun x : W => enc x) :=
      fun _ _ h => Subtype.ext (enc_inj h)
    rw [show s = _ from rfl, Finset.card_image_of_injective _ e, Finset.card_univ,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hW.1]
    decide
  obtain ⟨x,hx,hx0,mx,_⟩ := minimum_outside s {0} (by simp [card]) cls (by simp)
  obtain ⟨y,hy,hyx,my,sy⟩ := minimum_outside s {0,x}
    (by rw [card]; exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp)) cls
    (by simp)
  obtain ⟨z,hz,hzy,_,sz⟩ := minimum_outside s {0,x,y,x ^^^ y}
    (by rw [card]; exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by
      have h := Finset.card_insert_le x {y,x ^^^ y}
      have h' := Finset.card_insert_le y {x ^^^ y}
      rw [Finset.card_singleton] at h'
      omega)) cls (small_closed x y)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx0 hyx hzy
  have xy : x < y := lt_of_le_of_ne (mx y hy (by simpa using hyx.1)) (Ne.symm hyx.2)
  have yz : y < z := lt_of_le_of_ne (my z hz (by simp [hzy])) (Ne.symm hzy.2.2.1)
  have hxy := cls _ hx _ hy
  have hrow : rows x y z ∈ catalogue :=
    include_rows (bd x hx) hx0 (bd y hy) (bd z hz)
      (by simp [second,xy,sy x hx (by simp) hx0,iso _ hx _ hy])
      (by simp [third,yz,sz x hx (by simp) hx0,sz y hy (by simp) hyx.1,
        sz _ hxy (by simp) (mt Nat.xor_eq_zero_iff.mp xy.ne),iso _ hx _ hz,iso _ hy _ hz])
  have sub : (rows x y z).toFinset ⊆ s := by
    have h0 := (mem 0).mpr ⟨0, W.zero_mem, enc_zero⟩
    simp [rows, Finset.insert_subset_iff, h0, hx, hy, hz, hxy,
      cls _ hx _ hz, cls _ hy _ hz, cls _ hxy _ hz]
  have es := Finset.eq_of_subset_of_card_le sub (by
    rw [card,List.toFinset_card_of_nodup (valid_iff hrow).2.1,(valid_iff hrow).1])
  refine ⟨_, List.mem_map.mpr ⟨_,hrow,rfl⟩,fun v => ?_⟩
  rw [eq,← es,List.mem_toFinset,mask_bit]

#print axioms mask_space
#print axioms space_mask

#print axioms enc_zero
#print axioms enc_add
#print axioms enc_bit
#print axioms enc_inj
#print axioms enc_lt
#print axioms enc_surj
#print axioms symp_enc
#print axioms mask_bit
#print axioms valid_iff
#print axioms minimum_outside
#print axioms small_closed
#print axioms include_rows

end UniversalTwoTorsion.Virtual
