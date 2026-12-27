module
public import SymmetricTableauxAndCodingBounds.TabDualCauchy
public import SymmetricTableauxAndCodingBounds.SymTrudi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

open SymmetricTableauxAndCodingBounds.Lattice
open scoped Classical
noncomputable section

variable {m k : ℕ} {e : Bool} {a : Shape} {T : ℕ → Shape}

def rows (a : Shape) (k : ℕ) : Fin k → ℕ := fun i => a i.val

/-- A common presentation of ordinary and transposed chains.
The inequalities are written in unshifted row coordinates. -/
structure Track (e : Bool) (a : Shape) (m : ℕ) (T : ℕ → Shape) : Prop where
  start : T 0 = 0
  stop : ∀ t, m ≤ t → T t = a
  valid : ∀ t, Valid (T t)
  grow : ∀ t i, T t i ≤ T (t+1) i
  horiz : e = false → ∀ t i, T (t+1) (i+1) ≤ T t i
  vert : e = true → ∀ t i, T (t+1) i ≤ T t i + 1

lemma SSYT.track (U : SSYT a m) : Track false a m U.step :=
  ⟨U.start,U.stop,U.valid,fun t i => (U.grow t i).1,
   fun _ t i => (U.grow t i).2, by simp⟩

lemma Vertical.track (U : Vertical a m) : Track true a m U.step :=
  ⟨U.start,U.stop,U.valid,fun t i => ((U.grow t).2.2 i).1,by simp,
    fun _ t i => ((U.grow t).2.2 i).2⟩

def Track.toSSYT (h : Track false a m T) : SSYT a m :=
  ⟨T,h.start,fun t i => ⟨h.grow t i,h.horiz rfl t i⟩,h.stop⟩

def Track.toVertical (h : Track true a m T) : Vertical a m :=
  ⟨T,h.start,fun t => ⟨h.valid _,h.valid _,fun i => ⟨h.grow t i,h.vert rfl t i⟩⟩,h.stop⟩

lemma Track.le (h : Track e a m T) (t i : ℕ) : T t i ≤ a i := by
  have h₁ : Monotone (fun j => T j i) := monotone_nat_of_le_succ (fun j => h.grow j i)
  have h₂ : T t i ≤ T (max t m) i := h₁ (le_max_left _ _)
  rw [h.stop _ (le_max_right _ _)] at h₂
  exact h₂

abbrev Tracks (e : Bool) (a : Shape) (k m : ℕ) :=
  {p : Fin k → Line m (width (rows a k)) // filling e (rows a k) p}

def shifted (h : Track e a m T) (i : Fin k) (t : Fin (m+1)) :
    Fin (width (rows a k)+1) :=
  ⟨offset i + T t i, Nat.lt_succ_of_le ((Nat.add_le_add_left (h.le _ _) _).trans
    (target_bound (rows a k) i))⟩

lemma shifted_good (h : Track e a m T) (i : Fin k) :
    good e (offset i) (target (rows a k) i) (shifted h i) := by
  refine ⟨by simp [shifted,h.start],by simp [shifted,target,rows,h.stop],?_⟩
  intro t
  simp only [shifted,step,Fin.val_castSucc,Fin.val_succ]
  exact ⟨Nat.add_le_add_left (h.grow t i) _,
    fun he => by have := h.vert he t i; omega⟩

lemma shifted_filling (h : Track e a m T) (k : ℕ) :
    filling e (rows a k) (shifted h) := by
  refine ⟨shifted_good h,?_⟩
  intro i j hij t
  have hl := offset_anti hij
  have hv : T t j ≤ T t i := (h.valid t).1 (Fin.le_def.mp hij.le)
  have same : shifted h j t < shifted h i t := Nat.add_lt_add_of_lt_of_le hl hv
  unfold upper
  split
  · split
    · exact same
    · next e' =>
      have he : e = false := Bool.eq_false_iff.mpr e'
      have h1 : T (t.val+1) j ≤ T t i :=
        ((h.valid _).1 (show i.val+1 ≤ j.val from hij)).trans (h.horiz he t i)
      exact Nat.add_lt_add_of_lt_of_le hl h1
  · exact same

def level (m t : ℕ) : Fin (m+1) := ⟨min t m,Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {p : Fin k → Line m (width (rows a k))}

/-- Remove offsets, pad missing rows with zeros and freeze after m. -/
def extractRows (p : Fin k → Line m (width (rows a k))) (t : ℕ) : Shape :=
  fun i => if hi : i < k then (p ⟨i,hi⟩ (level m t)).val - offset (⟨i,hi⟩ : Fin k) else 0

lemma extractRows_eq (p : Fin k → Line m (width (rows a k))) (t : ℕ) (i : Fin k) :
    extractRows p t i = (p i (level m t)).val - offset i := by
  simp [extractRows]

lemma extractRows_start (hp : filling e (rows a k) p) : extractRows p 0 = 0 := by
  funext i
  by_cases hi : i < k
  · rw [extractRows, dite_eq_left hi]
    rw [show level m 0 = 0 by ext; simp [level], (hp.1 _).1]
    exact Nat.sub_self _
  · simp [extractRows,hi]

lemma extractRows_stop (hp : filling e (rows a k) p) (ha : Valid a) (hk : a k = 0)
    (t : ℕ) (ht : m ≤ t) : extractRows p t = a := by
  funext i
  by_cases hi : i < k
  · rw [extractRows,dite_eq_left hi,show level m t = Fin.last m by ext; simp [level,ht],
      (hp.1 _).2.1]
    exact Nat.add_sub_cancel_left _ _
  · simp [extractRows,hi,ha.row_zero hk (le_of_not_gt hi)]

lemma extractRows_valid (hp : filling e (rows a k) p) (t : ℕ) : Valid (extractRows p t) := by
  refine ⟨antitone_nat_of_succ_le fun i => ?_, k, by simp [extractRows]⟩
  by_cases hi : i+1 < k
  · let u : Fin k := ⟨i,by omega⟩
    let v : Fin k := ⟨i+1,hi⟩
    have g := hp.2 u v (show i < i+1 by omega) (level m t)
    have hh := (visits_self (hp.1 v) (level m t)).2
    have hv : (p v (level m t)).val < (p u (level m t)).val := hh.trans_lt g
    have he : offset u = offset v + 1 := by unfold offset u v; simp; omega
    change extractRows p t v ≤ extractRows p t u
    rw [extractRows_eq,extractRows_eq,he]
    omega
  · simp [extractRows,hi]

lemma extractRows_step (hp : filling e (rows a k) p) (t i : ℕ) :
    step e (extractRows p t i) (extractRows p (t+1) i) := by
  by_cases hi : i < k
  · let u : Fin k := ⟨i,hi⟩
    change step e (extractRows p t u) (extractRows p (t+1) u)
    rw [extractRows_eq,extractRows_eq]
    by_cases ht : t < m
    · let s : Fin m := ⟨t,ht⟩
      rw [show level m t = s.castSucc from Fin.ext (min_eq_left ht.le),
        show level m (t+1) = s.succ from Fin.ext (min_eq_left ht)]
      have h := (hp.1 u).2.2 s
      exact ⟨Nat.sub_le_sub_right h.1 _,fun he => by have := h.2 he; omega⟩
    · rw [show level m t = level m (t+1) by ext; simp [level]; omega]
      exact ⟨le_rfl,fun _ => Nat.le_succ _⟩
  · simp [extractRows,hi,step]

lemma extractRows_horiz (hp : filling false (rows a k) p) (ha : Valid a) (hk : a k = 0)
    (t i : ℕ) : extractRows p (t+1) (i+1) ≤ extractRows p t i := by
  by_cases ht : t < m
  · by_cases hi : i+1 < k
    · let u : Fin k := ⟨i,by omega⟩
      let v : Fin k := ⟨i+1,hi⟩
      let s : Fin m := ⟨t,ht⟩
      have g := hp.2 u v (show i < i+1 by omega) s.castSucc
      have hv : (p v s.succ).val < (p u s.castSucc).val := by
        rw [upper,dite_eq_left (show s.castSucc.val < m from s.isLt)] at g
        exact g
      have he : offset u = offset v + 1 := by unfold offset u v; simp; omega
      change extractRows p (t+1) v ≤ extractRows p t u
      rw [extractRows_eq,extractRows_eq,he,
        show level m t = s.castSucc from Fin.ext (min_eq_left ht.le),
        show level m (t+1) = s.succ from Fin.ext (min_eq_left ht)]
      omega
    · simp [extractRows,hi]
  · rw [extractRows_stop hp ha hk _ (by omega : m ≤ t+1), extractRows_stop hp ha hk t (by omega)]
    exact ha.1 (Nat.le_succ i)

lemma extractRows_track (hp : filling e (rows a k) p) (ha : Valid a) (hk : a k = 0) :
    Track e a m (extractRows p) := by
  refine ⟨extractRows_start hp,extractRows_stop hp ha hk,extractRows_valid hp,
    fun t i => (extractRows_step hp t i).1,?_,fun he t i => (extractRows_step hp t i).2 he⟩
  intro he
  subst e
  exact extractRows_horiz hp ha hk

lemma unshift_shift (h : Track e a m T) (hk : a k = 0) (t : ℕ) (ht : t < m) :
    extractRows (shifted h (k := k)) t = T t := by
  funext i
  by_cases hi : i < k
  · simp [extractRows,shifted,hi,level,min_eq_left ht.le]
  · have h₁ := h.le t k
    have h₂ := (h.valid t).1 (le_of_not_gt hi)
    simp [extractRows,hi,show T t i = 0 by omega]

lemma shift_unshift (hp : filling e (rows a k) p) (ha : Valid a) (hk : a k = 0) :
    shifted (k := k) (extractRows_track hp ha hk) = p := by
  funext i t
  apply Fin.ext
  change offset i + extractRows p t i = _
  rw [extractRows_eq,show level m t.val = t from Fin.ext (min_eq_left (Nat.le_of_lt_succ t.isLt))]
  exact Nat.add_sub_of_le (bounds (hp.1 i) t).1

def latticeEquiv (ha : Valid a) (hk : a k = 0) (m : ℕ) :
    SSYT a m ≃ Tracks false a k m where
  toFun U := ⟨shifted U.track,shifted_filling U.track k⟩
  invFun p := (extractRows_track p.property ha hk).toSSYT
  left_inv U := SSYT.ext (unshift_shift U.track hk)
  right_inv p := Subtype.ext (shift_unshift p.property ha hk)

def latticeDualEquiv (ha : Valid a) (hk : a k = 0) (m : ℕ) :
    Vertical a m ≃ Tracks true a k m where
  toFun U := ⟨shifted U.track,shifted_filling U.track k⟩
  invFun p := (extractRows_track p.property ha hk).toVertical
  left_inv U := Vertical.ext (unshift_shift U.track hk)
  right_inv p := Subtype.ext (shift_unshift p.property ha hk)

lemma Track.size_eq (h : Track e a m T) (hk : a k = 0) (t : ℕ) :
    size (T t) = ∑ i : Fin k, T t i := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (h.valid t).size_eq (Nat.eq_zero_of_le_zero ((h.le t k).trans_eq hk))

lemma Track.growth_sum (h : Track e a m T) (hk : a k = 0) (t : ℕ) :
    (∑ i : Fin k, (T (t+1) i - T t i)) = size (T (t+1)) - size (T t) := by
  rw [h.size_eq hk, h.size_eq hk]
  have he : (∑ i : Fin k, (T (t+1) i - T t i)) + (∑ i : Fin k, T t i) =
      ∑ i : Fin k, T (t+1) i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h.grow t i)
  omega

variable {R : Type*} [CommRing R]

lemma shifted_weight (h : Track e a m T) (hk : a k = 0) (x : Fin m → R) :
    (∏ i : Fin k, mon x (shifted h i)) =
    ∏ t : Fin m, x t ^ (size (T (t.val+1)) - size (T t)) := by
  unfold mon
  rw [prod_comm]
  refine prod_congr rfl fun t _ => ?_
  simp only [shifted,Fin.val_castSucc,Fin.val_succ,Nat.add_sub_add_left,
    prod_pow_eq_pow_sum, h.growth_sum hk]

lemma generating_tracks (e : Bool) (a : Shape) (k : ℕ) (x : Fin m → R) :
    generating e (rows a k) x = ∑ p : Tracks e a k m, ∏ i, mon x (p.val i) := by
  unfold generating
  apply sum_subtype
  simp

theorem lattice_schur (ha : Valid a) (hk : a k = 0) (x : Fin m → R) :
    Lattice.schur (fun i : Fin k => a i) x = Tableau.schur a x := by
  change generating false (rows a k) x = _
  rw [generating_tracks,Tableau.schur]
  symm
  apply Fintype.sum_equiv (latticeEquiv ha hk m)
  exact fun U => (shifted_weight U.track hk x).symm

theorem lattice_conjugate (ha : Valid a) (hk : a k = 0) (x : Fin m → R) :
    conjugateSchur (fun i : Fin k => a i) x = Tableau.schur (conjugate a) x := by
  change generating true (rows a k) x = _
  rw [generating_tracks,← verticalSum x ha]
  symm
  apply Fintype.sum_equiv (latticeDualEquiv ha hk m)
  exact fun U => (shifted_weight U.track hk x).symm

theorem schur_jacobi_trudi (ha : Valid a) (hk : a k = 0) (x : Fin m → R) :
    Tableau.schur a x =
      (Matrix.of fun i j : Fin k => complete x ((a i : ℤ) - i.val + j.val)).det := by
  rw [← lattice_schur ha hk]
  exact jacobi_trudi _ (fun _ _ h => ha.1 (Fin.le_def.mp h))

theorem schur_dual_jacobi_trudi (ha : Valid a) (hk : a k = 0) (x : Fin m → R) :
    Tableau.schur (conjugate a) x =
      (Matrix.of fun i j : Fin k => elementary x ((a i : ℤ) - i.val + j.val)).det := by
  rw [← lattice_conjugate ha hk]
  exact dual_jacobi_trudi _ (fun _ _ h => ha.1 (Fin.le_def.mp h))

end

end SymmetricTableauxAndCodingBounds.Tableau
