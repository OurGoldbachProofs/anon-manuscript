import RotaLorentzianAndAbsorption.RlaExchange
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c i : I}

def flipRow (G : I → I → I) (a b i : I) : I → I → I :=
  fun k j => if j = i then G (Equiv.swap a b k) j else G k j

omit [Fintype I] in
theorem flipLeft (G : I → I → I) (a b i : I) :
    flipRow G a b i a = step (G a) (G b) i := by
  funext j
  by_cases h : j = i <;> simp [flipRow, step, h]

omit [Fintype I] in
theorem flipRight (G : I → I → I) (a b i : I) :
    flipRow G a b i b = step (G b) (G a) i := by
  funext j
  by_cases h : j = i <;> simp [flipRow, step, h]

omit [Fintype I] in
theorem flipOther (G : I → I → I) (i : I) (ha : c ≠ a) (hb : c ≠ b) :
    flipRow G a b i c = G c := by
  funext j
  simp [flipRow, Equiv.swap_apply_of_ne_of_ne ha hb]

omit [Fintype I] in
theorem layoutFlip (hg : Layout G) (a b i : I) : Layout (flipRow G a b i) := by
  intro j
  by_cases h : j = i
  · simpa [flipRow, h, Function.comp_def] using
      (hg i).comp (Equiv.swap a b).bijective
  simpa [flipRow, h] using hg j

noncomputable def badSet (G : I → I → I) : Finset I := by
  classical
  exact Finset.univ.filter fun k => ¬ Good M (G k)

theorem badMem (G : I → I → I) (k : I) :
    k ∈ badSet M G ↔ ¬ Good M (G k) := by
  classical
  simp [badSet]

-- Every legal edge repairs its first column and does not increase the number of defects.
def Repair (G H : I → I → I) : Prop :=
  (∃ a b i, ¬ Good M (G a) ∧ Good M (step (G a) (G b) i) ∧ H = flipRow G a b i) ∧
    (badSet M H).card ≤ (badSet M G).card

-- The first coordinate counts down once per row swap.
def counted (s t : ℕ × (I → I → I)) : Prop := s.1 = t.1 + 1 ∧ Repair M s.2 t.2

def Best (G : I → I → I) (d : ℕ) : Prop := Layout G ∧
  ∀ m ≤ d, ∀ Z, Relation.ReflTransGen (counted M) (m,G) Z →
    (badSet M G).card ≤ (badSet M Z.2).card

variable {t : ℕ}

theorem reduceBudget (hg : Best M G t) {u : ℕ} (hu : u ≤ t) : Best M G u :=
  ⟨hg.1,fun m hm => hg.2 m (hm.trans hu)⟩

theorem transfer (hg : Best M G (t+1)) (ha : ¬ Good M (G a))
    (h : Good M (step (G a) (G b) i)) :
    Good M (G b) ∧ ¬ Good M (step (G b) (G a) i) ∧ Best M (flipRow G a b i) t := by
  let H := flipRow G a b i
  have hab : a ≠ b := by
    rintro rfl
    exact ha (by simpa [step] using h)
  have hh : Layout H := layoutFlip hg.1 a b i
  have hlt := Finset.card_erase_add_one ((badMem M G a).mpr ha)
  have ha' : a ∉ badSet M H := fun he =>
    (badMem M H a).mp he (by simpa only [H, flipLeft] using h)
  have hsub : badSet M H ⊆ insert b ((badSet M G).erase a) := by
    intro k hk
    by_cases hkb : k = b
    · exact Finset.mem_insert.mpr (.inl hkb)
    have hka : k ≠ a := by rintro rfl; exact ha' hk
    have hgk := (badMem M H k).mp hk
    rw [show H k = G k from flipOther G i hka hkb] at hgk
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hka,(badMem M G k).mpr hgk⟩)
  have hcard := Finset.card_le_card hsub
  have hIns := Finset.card_insert_le b ((badSet M G).erase a)
  have hedge : Repair M G H := ⟨⟨a,b,i,ha,h,rfl⟩, by omega⟩
  have hle : (badSet M G).card ≤ (badSet M H).card :=
    hg.2 1 (by omega) (0,H) (.single ⟨rfl,hedge⟩)
  have hb : Good M (G b) := by
    by_contra hn
    have hb' := Finset.mem_erase.mpr ⟨hab.symm,(badMem M G b).mpr hn⟩
    rw [Finset.insert_eq_of_mem hb'] at hcard
    omega
  have hb' : b ∈ badSet M H := by
    by_contra hn
    have hsmall : badSet M H ⊆ (badSet M G).erase a := by
      intro k hk
      exact (Finset.mem_insert.mp (hsub hk)).resolve_left (by rintro rfl; exact hn hk)
    have := Finset.card_le_card hsmall
    omega
  refine ⟨hb, ?_, hh, fun m hm K hK => ?_⟩
  · simpa only [H, flipRight] using (badMem M H b).mp hb'
  have := hg.2 (m+1) (by omega) K (.head ⟨rfl,hedge⟩ hK)
  change (badSet M H).card ≤ _
  omega

noncomputable def offers (a b : I → I) : Finset I := by
  classical
  exact Finset.univ.filter fun j => Good M (step a b j)

theorem offerMem (a b : I → I) (i : I) :
    i ∈ offers M a b ↔ Good M (step a b i) := by
  classical
  simp [offers]

theorem donor (hm : Square M) (hp : RainbowCuts M) (hg : Layout G)
    (ha : ¬ Good M (G a)) (i : I) : ∃ b, b ≠ a ∧ Good M (step (G a) (G b) i) := by
  have hlt : M.r (cut (G a) i) < M.r (row i) := by
    rw [hm.2]
    have := hp (G a) i
    omega
  obtain ⟨x,hx,hr⟩ := rankExchange M hlt
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,rfl⟩ := (hg i).2 y
  have h := (freeStep M hp (G a) (G b) i).mpr (ne_of_gt hr)
  exact ⟨b, by rintro rfl; exact ha (by simpa [step] using h), h⟩

theorem twoOffers (hm : Square M) (hp : RainbowCuts M) (hg : Layout G)
    (ha : ¬ Good M (G a)) : ∃ b, 2 ≤ (offers M (G a) (G b)).card := by
  choose f hf hf' using donor M hm hp hg ha
  have hn : ¬ Function.Injective f := fun hinj => by
    obtain ⟨i,hi⟩ := (Finite.surjective_of_injective hinj) a
    exact hf i hi
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,hij,hne⟩ := hn
  refine ⟨f j, Finset.one_lt_card.mpr ⟨i, ?_, j, (offerMem M _ _ _).mpr (hf' j), hne⟩⟩
  rw [← hij]
  exact (offerMem M _ _ _).mpr (hf' i)

theorem neverTwo (hp : RainbowCuts M) (hg : Best M G (t+1)) (ha : ¬ Good M (G a))
    (h : 2 ≤ (offers M (G a) (G b)).card) : 3 ≤ (offers M (G a) (G b)).card := by
  by_contra! hlt
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp h
  have hpair : offers M (G a) (G b) = {i,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hi, hj]
    simp [hne]
    omega
  refine (transfer M hg ha ((offerMem M _ _ _).mp hi)).2.1
    (twoRepair M hp ha ((offerMem M _ _ _).mp hj) hne ?_)
  intro k hk
  have hm := (offerMem M _ _ _).mpr hk
  simpa [hpair] using hm

end RotaLorentzianAndAbsorption
