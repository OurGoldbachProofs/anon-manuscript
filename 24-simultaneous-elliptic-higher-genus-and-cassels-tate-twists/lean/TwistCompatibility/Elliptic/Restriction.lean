import TwistCompatibility.Elliptic.Restore
import TwistCompatibility.Elliptic.Boundary.LineWitness
import TwistCompatibility.Elliptic.Boundary.TestSpaces

noncomputable section
namespace TwistCompatibility.Elliptic.Restoration
open TwistCompatibility.Upstream.Graph (Data A row)
open Boundary (V F Pair form vec colE colF colH colC Codes Profile)
variable {k n : ℕ} (D : Data F k) (f : Fin k → F) (a : Fin n ↪ Fin k)

def active := Finset.univ.map a

theorem in_active (j : Fin n) : a j ∈ active a := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩

def cut : Data F n where
  e := D.e ∘ a
  s := D.s ∘ a
  W := D.W.submatrix a a
  C := D.C ∘ a
  line := D.line
  symp i := D.symp (a i)
  reciprocity i j := by simpa using D.reciprocity (a i) (a j)

def liftZ (z : Fin n → F) : Fin k → F := Function.extend a z 0

theorem restrictRow (l : Fin k → F) (v : Fin k → Pair)
    (h : ∀ i ∉ active a, v i = 0) :
    row l v = row (l ∘ a) (v ∘ a) := by
  unfold row
  rw [← Finset.sum_subset (Finset.subset_univ (active a)) (fun i _ hi => by rw [h i hi,smul_zero])]
  exact Finset.sum_map _ a _

variable {D f a} {P : Menu D} {z : Fin n → F}

def Starts (P : Menu D) (a : Fin n ↪ Fin k) :=
  ∀ j b, P (a j) b = graph (D.s (a j)) (D.e (a j)) b

def Ends (P : Menu D) (a : Fin n ↪ Fin k) :=
  ∀ i ∉ active a, Exchange (P i)

def Isolated (D : Data F k) (f : Fin k → F) (z : Fin k → F) (s : Codes) :=
  ∀ x ∈ 0 :: s, ∀ v : Fin k → Pair,
    row D.e v = colE x → row f v = colF x →
    (∀ i, D.C i (row (D.W i) v + D.e i • colH x + f i • colC x) =
      (A (D.s i) (D.e i) (z i)).mulVec (D.C i (v i))) → v = 0 ∧ x = 0

theorem unit_outside {S : Finset (Fin k)} {w : Fin k → F} {x : X k}
    (hx : x ∈ sol D f (installed P S w)) : ∀ i ∉ S, x.1 i = 0 := by
  intro i hi
  apply (loc_unit D f x i).mp
  have h := (sol_iff _ _ _ _).mp hx i
  rw [installed,ite_eq_right hi] at h
  exact h

theorem inside {x : X k} {S : Finset (Fin k)} {w : Fin k → F}
    (hp : Starts P a) (hx : x ∈ sol D f (installed P S w))
    (hs : active a ⊆ S) (hw : ∀ j, w (a j) = z j)
    (ho : ∀ i ∉ active a, x.1 i = 0) {t : ℕ} (hb : x.2.1 = colH t) (hc : x.2.2 = colC t) :
    ∀ j, D.C (a j) (row ((cut D a).W j) (x.1 ∘ a) + D.e (a j) • colH t +
      f (a j) • colC t) = (A (D.s (a j)) (D.e (a j)) (z j)).mulVec (D.C (a j) (x.1 (a j))) := by
  intro j
  have h := (sol_iff _ _ _ _).mp hx (a j)
  rw [installed,ite_eq_left (hs (in_active _ _)),hp,hw] at h
  change D.C (a j) (row (D.W (a j)) x.1 + D.e (a j) • x.2.1 + f (a j) • x.2.2) -
    (A (D.s (a j)) (D.e (a j)) (z j)).mulVec (D.C (a j) (x.1 (a j))) = 0 at h
  rw [hb,hc,restrictRow a _ _ ho] at h
  exact sub_eq_zero.mp h

theorem all_zero {v : Fin k → Pair} (h : ∀ i ∉ active a, v i = 0) (ht : v ∘ a = 0) :
    v = 0 := by
  funext i
  by_cases hi : i ∈ active a
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact congrFun ht j
  exact h i hi

theorem choose {s : Codes} {U : Submodule F V} (hp : Starts P a) (he : Ends P a)
    (hz : Isolated (cut D a) (f ∘ a) z s)
    (hm : ∀ v, v ∈ U ↔ ∃ t ∈ 0 :: s, v = vec t)
    (hu : ∀ x ∈ U, ∀ y ∈ U, form x y = 0) :
    ∃ w : Fin k → F, Avoid D f U (fun i => P i (w i)) := by
  refine restore (S:=active a) (z:=liftZ a z) P ?_ hu he
  intro x hx ht
  obtain ⟨t,hm',ht'⟩ := (hm _).mp ht
  have ho := unit_outside hx
  obtain ⟨hE,hF,hh,hc⟩ := unroll D f x t ht'
  rw [restrictRow a _ _ ho] at hE hF
  have hw (j : Fin n) : liftZ a z (a j) = z j := a.injective.extend_apply _ _ _
  obtain ⟨hv,rfl⟩ := hz t hm' _ hE hF (inside hp hx (Finset.Subset.refl _) hw ho hh hc)
  exact out_zero _ _ _ (all_zero ho hv) (ht'.trans Boundary.vec_zero)

def Reject (D : Data F k) (f : Fin k → F) (P : Menu D) (a : Fin n ↪ Fin k) :=
  ∃ i ∉ active a, f i = 1 ∧ ∃ b, (P i b).test (0,D.C i (colC 36)) ≠ 0

theorem choosePrivate {U : Submodule F V} (hp : Starts P a) (he : Ends P a)
    (hf : ∀ j, f (a j) = 0) (hr : Reject D f P a)
    (hm : ∀ v, v ∈ U ↔ ∃ t ∈ 0 :: ([36] : Codes), v = vec t)
    (hu : ∀ x ∈ U, ∀ y ∈ U, form x y = 0) :
    ∃ w : Fin k → F, Avoid D f U (fun i => P i (w i)) := by
  obtain ⟨i,hi,fi,b,hb⟩ := hr
  obtain ⟨z,s,hs,hz⟩ := Boundary.emptyWitness (cut D a) (f ∘ a)
  obtain rfl := List.mem_singleton.mp hs
  let w := Function.update (liftZ a z) i b
  refine restore (S:=insert i (active a)) (z:=w) P ?_ hu
    (fun j hj => he j (fun h => hj (Finset.mem_insert_of_mem h)))
  intro x hx ht
  obtain ⟨t,hm',ht'⟩ := (hm _).mp ht
  obtain ⟨hE,hF,hh,hc⟩ := unroll D f x t ht'
  have H : colH t = 0 ∧ colE t = 0 ∧ colF t = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
    rcases hm' with rfl|rfl <;> decide +kernel
  rw [H.1] at hh
  rw [H.2.1] at hE
  rw [H.2.2] at hF
  have ho' := unit_outside hx
  have ho (j : Fin k) (hj : j ∉ active a) : x.1 j = 0 := by
    by_cases hji : j = i
    · subst j
      unfold row at hF
      rw [Finset.sum_eq_single i,fi,one_smul] at hF
      · exact hF
      · intro r _ hri
        by_cases h : r ∈ active a
        · obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp h
          rw [hf,zero_smul]
        rw [ho' _ (by simp [h,hri]),smul_zero]
      · simp
    exact ho' _ (by simp [hj,hji])
  have hw (j : Fin n) : w (a j) = z j := by
    have hn : a j ≠ i := fun eq => hi (eq ▸ in_active a j)
    rw [show w = Function.update (liftZ a z) i b from rfl, Function.update_of_ne hn]
    exact a.injective.extend_apply _ _ _
  have hv : x.1 = 0 := by
    rw [restrictRow a _ _ ho] at hE hF
    apply all_zero ho
    have h0 : colE 0 = 0 ∧ colF 0 = 0 ∧ colH 0 = 0 ∧ colC 0 = 0 := by decide +kernel
    refine (hz 0 (by simp) _ (hE.trans h0.1.symm) (hF.trans h0.2.1.symm) ?_).1
    intro j
    have hj := inside hp hx (Finset.subset_insert _ _) hw ho (hh.trans H.1.symm) hc j
    simpa [H.1,hf,h0.2.2.1,h0.2.2.2,cut] using hj
  rcases List.mem_cons.mp hm' with rfl | ht
  · exact out_zero D f x hv (ht'.trans Boundary.vec_zero)
  obtain rfl := List.mem_singleton.mp ht
  have h := (sol_iff _ _ _ _).mp hx i
  rw [show w = Function.update (liftZ a z) i b from rfl,atSite] at h
  exact (hb (by simpa [loc,hv,hh,hc,row,fi] using h)).elim

end TwistCompatibility.Elliptic.Restoration
