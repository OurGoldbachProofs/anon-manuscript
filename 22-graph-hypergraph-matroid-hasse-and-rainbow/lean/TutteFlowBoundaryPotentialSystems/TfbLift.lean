import TutteFlowBoundaryPotentialSystems.TfbCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

variable {V E : Type} [DecidableEq V] [Fintype E]

def Within (k : ℕ) (f : E → ℤ) : Prop :=
  ∀ e, f e ≠ 0 ∧ -(k : ℤ) < f e ∧ f e < k

def Lift {k : ℕ} (a : E → ZMod k) (f : E → ℤ) : Prop :=
  Within k f ∧ ∀ e, (f e : ZMod k) = a e

def tail (G : Network V E) (f : E → ℤ) (e : E) : V :=
  if 0 < f e then G.src e else G.tgt e

def head (G : Network V E) (f : E → ℤ) (e : E) : V :=
  if 0 < f e then G.tgt e else G.src e

variable {k : ℕ} {G : Network V E} {a : E → ZMod k} {f : E → ℤ} {s : V}

inductive Reached (G : Network V E) (a : E → ZMod k) (f : E → ℤ) (s : V) : V → Prop
  | visit (v : V) (g : E → ℤ) (ok : Lift a g)
      (net : boundary G g = boundary G f - point s (k : ℤ) + point v (k : ℤ))
      (prev : ∀ e, g e ≠ f e → Reached G a f s (tail G f e)) :
      Reached G a f s v

theorem start_reached (G : Network V E) (s : V) (hf : Lift a f) : Reached G a f s s :=
  .visit s f hf (by abel) (fun _ h => False.elim (h rfl))

theorem first_visit {v : V} (h : Reached G a f s v) :
    ∃ g : E → ℤ, Lift a g ∧
      boundary G g = boundary G f - point s (k : ℤ) + point v (k : ℤ) ∧
      (∀ e, g e ≠ f e → Reached G a f s (tail G f e)) ∧
      (∀ e, tail G f e = v → g e = f e) := by
  induction h with
  | visit v g ok net prev ih =>
    by_cases ht : ∀ e, tail G f e = v → g e = f e
    · exact ⟨g, ok, net, prev, ht⟩
    push Not at ht
    obtain ⟨e, he, ne⟩ := ht
    rw [← he]
    exact ih e ne

theorem next_reached (e : E) (h : Reached G a f s (tail G f e)) :
    Reached G a f s (head G f e) := by
  classical
  obtain ⟨g, ok, net, prev, fresh⟩ := first_visit h
  have eg := fresh e rfl
  let t : ℤ := if 0 < f e then -(k : ℤ) else k
  let d : E → ℤ := fun i => if i = e then t else 0
  have changeAt : g e + t ≠ 0 ∧ -(k : ℤ) < g e + t ∧ g e + t < k := by
    have he := ok.1 e
    dsimp [t]
    split <;> omega
  have step : boundary G d = -point (tail G f e) (k : ℤ) + point (head G f e) (k : ℤ) := by
    have eq : boundary G d = col (edge G e) t := by
      unfold boundary
      rw [Finset.sum_eq_single e]
      · simp [d]
      · intro i _ ne
        funext x
        simp [col, point, d, ne]
      · simp
    rw [eq]
    funext x
    simp only [col, edge, point, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, tail, head, t]
    split_ifs <;> abel
  refine Reached.visit _ (g + d) ⟨?_, ?_⟩ ?_ ?_
  · intro i
    by_cases hi : i = e
    · subst i
      simpa [d] using changeAt
    · simpa [d, hi] using ok.1 i
  · intro i
    have hd : (d i : ZMod k) = 0 := by
      dsimp [d, t]
      split_ifs <;> simp
    rw [Pi.add_apply, Int.cast_add, hd, add_zero, ok.2]
  · rw [boundary_add, net, step]
    abel
  · intro i ne
    by_cases hi : i = e
    · subst i
      exact h
    apply prev
    simpa [d, hi] using ne

def excess [Fintype V] (G : Network V E) (f : E → ℤ) : ℕ :=
  ∑ v, (boundary G f v).toNat

theorem lift_dvd (hf : Lift a f) (ha : boundary G a = 0) (s : V) :
    (k : ℤ) ∣ boundary G f s := by
  have cast := boundary_map G f (Int.castRingHom (ZMod k)).toAddMonoidHom s
  have he : (fun i => (Int.castRingHom (ZMod k)).toAddMonoidHom (f i)) = a :=
    funext hf.2
  rw [he, ha] at cast
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cast.symm

variable [Fintype V]

theorem no_deficit (hf : Lift a f) (ha : boundary G a = 0) (s : V)
    (hs : (k : ℤ) ≤ boundary G f s) (hk : 0 < k)
    (best : ∀ g, Lift a g → excess G f ≤ excess G g)
    {v : V} (h : Reached G a f s v) : 0 ≤ boundary G f v := by
  by_contra! neg
  obtain ⟨g,ok,net,_⟩ := first_visit h
  have ne : v ≠ s := by intro e; subst v; omega
  apply (Nat.not_lt_of_ge (best g ok))
  unfold excess
  apply Finset.sum_lt_sum
  · intro u _
    rw [net, Pi.add_apply, Pi.sub_apply]
    by_cases huv : v = u
    · subst u
      simp only [point, Ne.symm ne, ↓reduceIte]
      have le := Int.le_of_dvd (neg_pos.mpr neg) (dvd_neg.mpr (lift_dvd hf ha v))
      omega
    · simp only [point, huv, ↓reduceIte]
      split <;> omega
  · refine ⟨s, Finset.mem_univ _, ?_⟩
    rw [net, Pi.add_apply, Pi.sub_apply]
    simp only [point, ne, ↓reduceIte]
    omega

theorem no_source (hf : Lift a f) (ha : boundary G a = 0)
    (hk : 0 < k) (best : ∀ g, Lift a g → excess G f ≤ excess G g) (s : V) :
    boundary G f s ≤ 0 := by
  classical
  by_contra! pos
  have hs := Int.le_of_dvd pos (lift_dvd hf ha s)
  let R := Finset.univ.filter (Reached G a f s)
  have mem (v : V) : v ∈ R ↔ Reached G a f s v := by simp [R]
  have p : 0 < ∑ v ∈ R, boundary G f v := by
    exact Finset.sum_pos' (fun v hv => no_deficit hf ha s hs hk best ((mem v).mp hv))
      ⟨s, (mem s).mpr (start_reached G s hf), pos⟩
  apply (not_le_of_gt p)
  simp only [boundary_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro e _
  have h : tail G f e ∈ R → head G f e ∈ R :=
    fun ht => (mem _).mpr (next_reached e ((mem _).mp ht))
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases ht : 0 < f e
  · simp only [tail, head, ht, ↓reduceIte] at h
    split_ifs <;> grind
  · simp only [tail, head, ht, ↓reduceIte] at h
    split_ifs <;> grind

theorem integral_lift [NeZero k] (G : Network V E) (a : E → ZMod k)
    (hn : ∀ e, a e ≠ 0) (ha : boundary G a = 0) :
    ∃ f, Lift a f ∧ boundary G f = 0 := by
  classical
  let g : E → ℤ := fun e => (a e).val
  have hg : Lift a g := by
    constructor
    · intro e
      have lb : (a e).val ≠ 0 := fun eq => hn e ((ZMod.val_eq_zero (a e)).mp eq)
      have ub := (a e).val_lt
      dsimp [g]
      omega
    · intro e
      simp [g]
  have ex : ∃ m : ℕ, ∃ f, Lift a f ∧ excess G f = m := ⟨_, g, hg, rfl⟩
  obtain ⟨f,hf,eq⟩ := Nat.find_spec ex
  have best : ∀ h, Lift a h → excess G f ≤ excess G h := by
    intro h hl
    rw [eq]
    exact Nat.find_min' ex ⟨h,hl,rfl⟩
  have neg := no_source hf ha (NeZero.pos k) best
  refine ⟨f,hf,?_⟩
  funext s
  change boundary G f s = 0
  apply le_antisymm (neg s)
  by_contra! hs
  have h : (∑ v, boundary G f v) < ∑ _v : V, (0 : ℤ) :=
    Finset.sum_lt_sum (fun v _ => neg v) ⟨s, Finset.mem_univ _, hs⟩
  rw [boundary_total, Finset.sum_const_zero] at h
  exact lt_irrefl _ h

theorem cyclic_integer_iff [NeZero k] (G : Network V E) :
    HasFlow G (ZMod k) ↔ IntegerFlow G k := by
  constructor
  · rintro ⟨a,hn,ha⟩
    obtain ⟨f,hf,he⟩ := integral_lift G a hn ha
    exact ⟨f,hf.1,he⟩
  · rintro ⟨f,hf,he⟩
    refine ⟨fun i => (f i : ZMod k), ?_, ?_⟩
    · intro e hz
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      obtain ⟨ne,lo,hi⟩ := hf e
      by_cases h : 0 < f e
      · have := Int.le_of_dvd h hd
        omega
      · have := Int.le_of_dvd (show 0 < -f e by omega) (dvd_neg.mpr hd)
        omega
    · funext v
      have h := boundary_map G f (Int.castRingHom (ZMod k)).toAddMonoidHom v
      rw [he] at h
      exact h.trans (map_zero _)

theorem tutte_equivalence {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [NeZero k] (G : Network V E) (order : Fintype.card A = k) :
    HasFlow G A ↔ IntegerFlow G k :=
  (group_order_iff (B := ZMod k) G (order.trans (ZMod.card k).symm)).trans
    (cyclic_integer_iff G)

end Tfb
