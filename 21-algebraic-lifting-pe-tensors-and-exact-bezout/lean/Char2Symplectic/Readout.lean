import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Readout

abbrev Bit := ZMod 2

inductive Axis
  | X | Y | Z
  deriving DecidableEq

def test (a : Axis) (x z : Bit) : Bit :=
  match a with
  | .X => z
  | .Y => x + z
  | .Z => x

theorem sameLine : ∀ (a : Axis) (x z u v : Bit), test a x z = 0 → test a u v = 0 →
    x*v + z*u = 0 := by intro a; cases a <;> decide

theorem separate : ∀ (a b : Axis) (x z : Bit), a ≠ b → test a x z = 0 →
    test b x z = 0 → x = 0 ∧ z = 0 := by intro a b; cases a <;> cases b <;> decide

theorem forced : ∀ (a : Axis) (x z u v : Bit), test a x z ≠ 0 →
    x*v + z*u = 0 → test a u v = 0 → u = 0 ∧ v = 0 := by intro a; cases a <;> decide

variable {ι E : Type} (X Z : E → ι → Bit)

def Blind (s : Finset ι) (a : ι → Axis) (u : E) : Prop :=
  (∀ i ∈ s, test (a i) (X u i) (Z u i) = 0) ∧
  (∀ i ∉ s, X u i = 0 ∧ Z u i = 0)

def Safe [Zero E] (s : Finset ι) (a : ι → Axis) : Prop := ∀ u, Blind X Z s a u → u = 0

def Full [Zero E] (a : ι → Axis) : Prop := ∀ u, (∀ i, test (a i) (X u i) (Z u i) = 0) → u = 0

def Two (S : Set Axis) := ∃ a ∈ S, ∃ b ∈ S, a ≠ b

variable [Fintype ι]

def Isotropic : Prop := ∀ u v, ∑ i, (X u i * Z v i + Z u i * X v i) = 0

variable [DecidableEq ι]

def FreeAt (s : Finset ι) (a : ι → Axis) (i : ι) (u : E) : Prop :=
  (∀ j ∈ s, test (a j) (X u j) (Z u j) = 0) ∧
  (∀ j ∉ insert i s, X u j = 0 ∧ Z u j = 0)

theorem localPair (h : Isotropic X Z) {s : Finset ι} {a : ι → Axis} {i : ι}
    (u v : E) (hu : FreeAt X Z s a i u) (hv : FreeAt X Z s a i v) :
    X u i * Z v i + Z u i * X v i = 0 := by
  have he := h u v
  rw [Finset.sum_eq_single i] at he
  · exact he
  · intro j _ hji
    by_cases hj : j ∈ s
    · exact sameLine _ _ _ _ _ (hu.1 _ hj) (hv.1 _ hj)
    · have he : j ∉ insert i s := by simp [hji,hj]
      simp [(hu.2 _ he).1,(hu.2 _ he).2]
  · simp

variable [Zero E]

theorem extendOne (h : Isotropic X Z) {s : Finset ι} {a : ι → Axis} (ha : Safe X Z s a)
    {i : ι} (hi : i ∉ s) {T : Set Axis} (ht : Two T) :
    ∃ b ∈ T, Safe X Z (insert i s) (Function.update a i b) := by
  obtain ⟨b,hb,d,hd,hn⟩ := ht
  have chooseAxis : ∃ r ∈ T, ∀ v, FreeAt X Z s a i v →
      test r (X v i) (Z v i) = 0 → X v i = 0 ∧ Z v i = 0 := by
    by_cases he : ∃ u, FreeAt X Z s a i u ∧ ¬ (X u i = 0 ∧ Z u i = 0)
    · obtain ⟨u,hu,hnz⟩ := he
      have hx : ∃ r ∈ T, test r (X u i) (Z u i) ≠ 0 := by
        by_cases hz : test b (X u i) (Z u i) = 0
        · exact ⟨d,hd,fun he' => hnz (separate b d _ _ hn hz he')⟩
        exact ⟨b,hb,hz⟩
      obtain ⟨r,hr,hr'⟩ := hx
      exact ⟨r,hr,fun v hv => forced r _ _ _ _ hr' (localPair X Z h u v hu hv)⟩
    · exact ⟨b,hb,fun v hv _ => Classical.byContradiction fun hz => he ⟨v,hv,hz⟩⟩
  obtain ⟨r,hr,g⟩ := chooseAxis
  refine ⟨r,hr,fun v hv => ha v ?_⟩
  have hp : FreeAt X Z s a i v := by
    refine ⟨fun j hj => ?_,hv.2⟩
    have hn' : j ≠ i := fun e => hi (e ▸ hj)
    simpa only [Function.update_of_ne hn'] using hv.1 j (Finset.mem_insert_of_mem hj)
  refine ⟨hp.1, fun j hj => ?_⟩
  by_cases he : j = i
  · subst j
    apply g v hp
    simpa using hv.1 i (Finset.mem_insert_self ..)
  exact hv.2 j (by simp [he,hj])

theorem extend (h : Isotropic X Z) (T : ι → Set Axis) {s t : Finset ι}
    (hs : Disjoint s t) (ht : ∀ i ∈ t, Two (T i))
    (ha : ∃ a, (∀ i ∈ s, a i ∈ T i) ∧ Safe X Z s a) :
    ∃ a, (∀ i ∈ s ∪ t, a i ∈ T i) ∧ Safe X Z (s ∪ t) a := by
  induction t using Finset.induction_on with
  | empty => simpa using ha
  | @insert i t hi ih =>
    rw [Finset.disjoint_insert_right] at hs
    obtain ⟨a,ha',hg⟩ := ih hs.2 (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    have hn : i ∉ s ∪ t := by simp [hs.1,hi]
    obtain ⟨b,hb,hb'⟩ := extendOne X Z h hg hn (ht i (Finset.mem_insert_self ..))
    rw [Finset.union_insert]
    refine ⟨_,?_,hb'⟩
    intro j hj
    by_cases he : j = i
    · subst j; simpa using hb
    rw [Function.update_of_ne he]
    exact ha' j ((Finset.mem_insert.mp hj).resolve_left he)

theorem twoAxes (h : Isotropic X Z) (faithful : ∀ u, (∀ i, X u i = 0 ∧ Z u i = 0) → u = 0)
    (T : ι → Set Axis) (ht : ∀ i, Two (T i)) :
    ∃ a, (∀ i, a i ∈ T i) ∧ Full X Z a := by
  have hz : Safe X Z ∅ (fun _ => .X) :=
    fun u hu => faithful u (fun i => hu.2 i (Finset.notMem_empty _))
  obtain ⟨a,ha,hg⟩ := extend X Z h T (s := ∅) (t := Finset.univ) (by simp)
    (fun i _ => ht i) ⟨_,by simp,hz⟩
  exact ⟨a,fun i => ha i (by simp),fun u hu => hg u ⟨fun i _ => hu i,by simp⟩⟩

theorem xy (h : Isotropic X Z) (faithful : ∀ u, (∀ i, X u i = 0 ∧ Z u i = 0) → u = 0) :
    ∃ a, (∀ i, a i = Axis.X ∨ a i = Axis.Y) ∧ Full X Z a :=
  twoAxes X Z h faithful (fun _ => {r | r = Axis.X ∨ r = Axis.Y})
    (fun _ => ⟨.X,Or.inl rfl,.Y,Or.inr rfl,by decide⟩)

theorem xyz (h : Isotropic X Z) (faithful : ∀ u, (∀ i, X u i = 0 ∧ Z u i = 0) → u = 0) :
    ∃ a, Full X Z a := by
  obtain ⟨a,_,ha⟩ := xy X Z h faithful
  exact ⟨a,ha⟩

theorem prescribed (h : Isotropic X Z) (T : ι → Set Axis) (s : Finset ι)
    (fixed : ι → Axis) (hs : ∀ i ∈ s, T i = {fixed i}) (ht : ∀ i ∉ s, Two (T i)) :
    (∃ a, (∀ i, a i ∈ T i) ∧ Full X Z a) ↔ Safe X Z s fixed := by
  constructor
  · rintro ⟨a,ha,hg⟩ u hu
    apply hg
    intro i
    by_cases hi : i ∈ s
    · have he : a i = fixed i := by simpa [hs i hi] using ha i
      rw [he]
      exact hu.1 i hi
    obtain ⟨hx,hz⟩ := hu.2 i hi
    rw [hx,hz]
    cases a i <;> simp [test]
  · intro ha
    obtain ⟨a,hg,hb⟩ := extend X Z h T (s := s) (t := sᶜ)
      (Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp hj hi)
      (fun i hi => ht i (Finset.mem_compl.mp hi)) ⟨fixed,fun i hi => by simp [hs i hi],ha⟩
    rw [Finset.union_compl] at hg hb
    exact ⟨a,fun i => hg i (by simp),fun u hu => hb u ⟨fun i _ => hu i,by simp⟩⟩

def pairX (u : Bit × Bit) : Fin 2 → Bit := ![u.1,u.2]
def pairZ (u : Bit × Bit) : Fin 2 → Bit := ![0,u.2]

theorem pairedFailure :
    Isotropic pairX pairZ ∧
    (∀ u, (∀ i, pairX u i = 0 ∧ pairZ u i = 0) → u = 0) ∧
    ¬Full pairX pairZ (fun _ => .X) ∧ ¬Full pairX pairZ (fun _ => .Y) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    simp [Fin.sum_univ_two,pairX,pairZ,CharTwo.add_self_eq_zero]
  · intro u hu
    exact Prod.ext (hu 0).1 (hu 1).1
  · intro h
    exact one_ne_zero (α := Bit) (congrArg Prod.fst (h (1,0) (by intro i; fin_cases i <;> rfl)))
  · intro h
    exact one_ne_zero (α := Bit) (congrArg Prod.snd (h (0,1) (by intro i; fin_cases i <;> decide)))

end Char2Symplectic.Readout
