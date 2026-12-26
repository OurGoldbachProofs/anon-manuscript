import GraphMatroidUltimateCore.ShearPath

/-!
A plane-invariant map is determined by one column position and one orbit
label for each row label. Column and symbol injectivity become exactly the
two permutation conditions.
-/

namespace GraphMatroidUltimate
open GraphMatroidFrontier Function
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def shearInput (a : ShearData p) : Point K ≃ Point K :=
  let f := shearFrame (shearR a) (fun _ => 0) id
  have hi : Injective f := (shearFrame_inj _ _ _).mpr injective_id
  Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

def shearLaw (a : ShearData p) (f : Point K → Point K) (Y : K → V K) (π : K → K) : Prop :=
  ∀ (q : V K) (i : K), f (shearPath (shearR a) 0 i q) = shearPath (shearC a) (Y i) (π i) q

def shearRead (f : Point K → Point K) (i : K) := (f (0,i)).1

def shearLabel (a : ShearData p) (f : Point K → Point K) (i : K) :=
  (f (0,i)).2 - shearPhase (shearC a) (shearRead f i)

def shearThird (a : ShearData p) (Y : K → V K) (π : K → K) (i : K) :=
  i + π i + shearWeight a (Y i)

def shearRealize (a : ShearData p) (Y : K → V K) (π : K → K) : Point K → Point K :=
  shearFrame (shearC a) Y π ∘ (shearInput a).symm

theorem shearRealize_law (a : ShearData p) (Y : K → V K) (π : K → K) :
    shearLaw a (shearRealize a Y π) Y π := by
  intro q i
  change shearFrame (shearC a) Y π ((shearInput a).symm (shearInput a (q,i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem shearRead_law (hp : 5 ≤ p) (a : ShearData p) (f : FlatMap p)
    (ht : flatStable f (shearFirst a)) (hl : flatStable f (shearSecond a)) :
    shearLaw a f.val (shearRead f.val) (shearLabel a f.val) := by
  intro q i
  exact shearStableAt hp a f ht hl _ i _ (by simp [shearRead,shearLabel]) q

theorem shearFrame_map (a : ShearData p) (z : ShearChart p)
    (f : Point K → Point K) (Y : K → V K) (π : K → K)
    (h : ∀ q i, f (shearPath (shearR a) 0 i q) = shearPath z (Y i) (π i) q) :
    Injective f ↔ Injective π := by
  have e (t : Point K) : f (shearInput a t) = shearFrame z Y π t := h t.1 t.2
  rw [← shearFrame_inj z Y]
  constructor
  · intro hf t v he
    rw [← e,← e] at he
    exact (shearInput a).injective (hf he)
  · intro hg x y he
    obtain ⟨t,rfl⟩ := (shearInput a).surjective x
    obtain ⟨v,rfl⟩ := (shearInput a).surjective y
    rw [e,e] at he
    rw [hg he]

theorem shearColumn_inj {a : ShearData p} {Y : K → V K} {π : K → K} {f : Point K → Point K}
    (h : shearLaw a f Y π) : Injective f ↔ Injective π :=
  shearFrame_map a (shearC a) f Y π h

theorem shearSymbol_inj {a : ShearData p} {Y : K → V K} {π : K → K} {f : Point K → Point K}
    (hp : 5 ≤ p) (h : shearLaw a f Y π) :
    Injective (fun x => op (factor 0 0) x (f x)) ↔ Injective (shearThird a Y π) := by
  apply shearFrame_map a (shearS a) _ Y
  intro q i
  rw [h q i]
  exact shearProductAt hp a _ _ _ _

theorem shearLaw_unique {a : ShearData p} {Y : K → V K} {π : K → K} {f : Point K → Point K}
    {g : Point K → Point K}
    (h : shearLaw a f Y π) (k : shearLaw a g Y π) : f = g := by
  funext x
  obtain ⟨t,rfl⟩ := (shearInput a).surjective x
  exact (h t.1 t.2).trans (k t.1 t.2).symm

theorem shearLaw_values {a : ShearData p} {Y : K → V K} {π : K → K} {f : Point K → Point K}
    (h : shearLaw a f Y π) :
    shearRead f = Y ∧ shearLabel a f = π := by
  have e (i : K) : f (0,i) = (Y i,π i+shearPhase (shearC a) (Y i)) := by
    simpa [shearPath_zero,shearPhase_zero] using h 0 i
  constructor <;> funext i <;> simp [shearRead,shearLabel,e]

theorem shearLaw_fixed {a : ShearData p} {Y : K → V K} {π : K → K}
    (hp : 5 ≤ p) (g : FlatMap p) (h : shearLaw a g.val Y π) :
    flatStable g (shearFirst a) ∧ flatStable g (shearSecond a) := by
  constructor
  · intro x
    obtain ⟨⟨q,i⟩,rfl⟩ := (shearInput a).surjective x
    change g.val (cubeRow 0 _ (shearPath (shearR a) 0 i q)) =
      cubeCol 0 _ (g.val (shearPath (shearR a) 0 i q))
    rw [shearRowT,shearColT,← shearPath_T,h q i,← shearPath_T,h _ i]
  · intro x
    obtain ⟨⟨q,i⟩,rfl⟩ := (shearInput a).surjective x
    change g.val (cubeRow 0 _ (shearPath (shearR a) 0 i q)) =
      cubeCol 0 _ (g.val (shearPath (shearR a) 0 i q))
    rw [shearRowL,shearColL,← shearPath_L hp,h q i,← shearPath_L hp,h _ i]

end
end GraphMatroidUltimate
