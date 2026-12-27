import RotaLorentzianAndAbsorption.RlaMatroid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

def cells (b : I → I) (S : Finset I) : Finset (I × I) :=
  S.image fun i => (i, b i)

def row (i : I) : Finset (I × I) := Finset.univ.image fun j => (i, j)

def Square : Prop :=
  M.r Finset.univ = Fintype.card I ∧ ∀ i : I, M.r (row i) = Fintype.card I

def Good (b : I → I) : Prop := M.r (cells b Finset.univ) = Fintype.card I

def step (a b : I → I) (i : I) : I → I := Function.update a i (b i)

def cut (b : I → I) (i : I) : Finset (I × I) := cells b (Finset.univ.erase i)

def FreeAt (b : I → I) (i : I) (x : I × I) : Prop := ¬ InSpan M (cut b i) x

-- Exclude two disjoint partial transversals of the same k rows in a single rank-k flat.
def DistinctFlats : Prop :=
  ∀ (a b : I → I) (S : Finset I), S.Nonempty → S.card + 3 ≤ Fintype.card I →
    (∀ j ∈ S, a j ≠ b j) → S.card < M.r (cells a S ∪ cells b S)

def RainbowCuts : Prop := ∀ b : I → I, ∀ i : I, M.r (cut b i) + 1 = Fintype.card I

def LocalGirth : Prop := RainbowCuts M ∧ DistinctFlats M

def Paving : Prop := ∀ S, S.card < Fintype.card I → M.r S = S.card

def NearlyPaving : Prop := ∀ S, S.card + 1 < Fintype.card I → M.r S = S.card

def Layout (G : I → I → I) : Prop := ∀ i, Function.Bijective fun a => G a i

def Solved (G : I → I → I) : Prop := Layout G ∧ ∀ a, Good M (G a)

omit [Fintype I] in
theorem cellsMem {b : I → I} {S : Finset I} {i j : I} :
    (i,j) ∈ cells b S ↔ i ∈ S ∧ b i = j := by
  simp [cells]

omit [Fintype I] in
theorem cellsCard (b : I → I) (S : Finset I) : (cells b S).card = S.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

omit [Fintype I] in
theorem cellsMono (b : I → I) {S T : Finset I} (h : S ⊆ T) :
    cells b S ⊆ cells b T := Finset.image_mono _ h

omit [Fintype I] in
theorem cellsInter (b : I → I) (S T : Finset I) :
    cells b (S ∩ T) = cells b S ∩ cells b T := by
  ext ⟨i,j⟩
  simp only [cellsMem, Finset.mem_inter]
  tauto

omit [Fintype I] in
theorem stepEq (a b : I → I) (i : I) : step a b i i = b i := by simp [step]

omit [Fintype I] in
theorem stepNe (a b : I → I) {i j : I} (h : j ≠ i) : step a b i j = a j :=
  Function.update_of_ne h _ _

omit [Fintype I] in
theorem stepBack (a b : I → I) (i : I) :
    step (step a b i) (step b a i) i = a := by
  simp [step]

theorem cutStep (a b : I → I) (i : I) : cut (step a b i) i = cut a i := by
  ext ⟨j,k⟩
  by_cases h : j = i
  · simp [cut, cellsMem, h]
  simp [cut, cellsMem, h, stepNe a b h]

theorem stepCells (a b : I → I) (i : I) :
    cells (step a b i) Finset.univ = insert (i,b i) (cut a i) := by
  ext ⟨j,k⟩
  by_cases h : j = i
  · simp [cut, cellsMem, h, stepEq, eq_comm]
  simp [cut, cellsMem, h, stepNe a b h]

theorem cutFull (a : I → I) (i : I) :
    cells a Finset.univ = insert (i,a i) (cut a i) := by
  simpa [step] using stepCells a a i

theorem rowCard (i : I) : (row i).card = Fintype.card I :=
  (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).trans
    Finset.card_univ

theorem rowMem (i j : I) : (i,j) ∈ row i := by simp [row]

theorem nearLocal (hn : NearlyPaving M)
    (hr : ∀ b : I → I, ∀ i : I, M.r (cut b i) + 1 = Fintype.card I) :
    LocalGirth M := by
  refine ⟨hr, ?_⟩
  intro a b S hne hs hdiff
  obtain ⟨j,hj⟩ := hne
  have h : (j,a j) ∉ cells b S := fun h => hdiff j hj (cellsMem.mp h).2.symm
  have he := Finset.card_insert_of_notMem h
  rw [cellsCard] at he
  have hr := (hn _ (by omega)).trans he
  have hu : insert (j,a j) (cells b S) ⊆ cells a S ∪ cells b S :=
    Finset.insert_subset (Finset.mem_union_left _ (cellsMem.mpr ⟨hj,rfl⟩)) Finset.subset_union_right
  have := M.mono hu
  omega

theorem pavingLocal (hp : Paving M) : LocalGirth M := by
  apply nearLocal M (fun S h => hp S (by omega))
  intro b i
  have hc : (cut b i).card + 1 = Fintype.card I := by
    rw [cut, cellsCard, Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]
  rw [hp _ (by omega)]
  exact hc

theorem freeStep (hp : RainbowCuts M) (a b : I → I) (i : I) :
    Good M (step a b i) ↔ FreeAt M a i (i,b i) := by
  unfold Good FreeAt InSpan
  rw [stepCells]
  have := hp a i
  have := rankStep M (cut a i) (i,b i)
  have := M.mono (Finset.subset_insert (i,b i) (cut a i))
  omega

theorem badSpan (hp : RainbowCuts M) {a : I → I} (ha : ¬ Good M a)
    (i : I) (x : I × I) :
    InSpan M (cells a Finset.univ) x ↔ InSpan M (cut a i) x := by
  apply spanEqual M (cellsMono a (Finset.subset_univ _))
  have := hp a i
  have := rankStep M (cut a i) (i,a i)
  have := M.mono (Finset.subset_insert (i,a i) (cut a i))
  unfold Good at ha
  rw [cutFull a i] at ha ⊢
  unfold cut at *
  omega

theorem migrate (hp : RainbowCuts M) {a b : I → I} {i : I}
    (h : ¬ Good M (step b a i)) (j : I) (x : I × I) :
    FreeAt M (step b a i) j x ↔ FreeAt M b i x := by
  unfold FreeAt
  rw [← badSpan M hp h j, badSpan M hp h i, cutStep]

end RotaLorentzianAndAbsorption
