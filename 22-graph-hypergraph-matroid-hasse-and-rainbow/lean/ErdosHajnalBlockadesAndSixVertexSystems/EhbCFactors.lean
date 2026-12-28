import ErdosHajnalBlockadesAndSixVertexSystems.EhbCPairs
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAModules
import ErdosHajnalBlockadesAndSixVertexSystems.EhbASmall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def prime5 : List ℕ := [86, 87, 236, 237]

theorem verify_five : table5.filter (fun x => !splitCode 5 x) = prime5 := by
  decide +kernel

/-- For a decomposable six-vertex representative, this records the only
possible prime five-vertex deletion. Zero marks absence of such a deletion. -/
def factor5 (x : ℕ) : ℕ :=
  if [86, 1110, 1182, 1214, 1268, 1457, 1468, 3451].contains x then 86
  else if [87, 1111, 1183, 1215, 1269, 1467, 1471, 3455].contains x then 87
  else if [236, 3308, 3948, 7915].contains x then 236
  else if [237, 3309, 3310, 3578, 3949, 3950, 3966, 7919].contains x then 237
  else 0

def rowLabels (y : ℕ) (tape : List ℕ) : Bool :=
  tape.all (fun w => prime6.contains (w % 32768) || factor5 (w % 32768) == y)

theorem labels_tested : rowLabels 86 tape5_86 = true ∧ rowLabels 87 tape5_87 = true ∧
    rowLabels 236 tape5_236 = true ∧ rowLabels 237 tape5_237 = true := by
  decide +kernel

variable {x y t : ℕ}

theorem recover_factor (hx : x ∈ table6) (dm : HasModule (graph 6 x))
    (ht : t < 2^5) (iso : Same (graph 6 (appendCode 5 y t)) (graph 6 x))
    (tape : List ℕ) (r : rowCheck 5 y table6 tape = true)
    (labels : rowLabels y tape = true) : factor5 x = y := by
  unfold rowCheck at r
  rw [Bool.and_eq_true, beq_iff_eq] at r
  have h := every_iff.mp r.2 _ ht
  have hl : t < tape.length := r.1.symm ▸ ht
  simp only [List.getElem?_eq_getElem hl, Option.getD_some, Bool.and_eq_true] at h
  obtain ⟨u⟩ := match_iso h.2
  obtain ⟨v⟩ := iso
  have q := only_once (List.contains_iff_mem.mp h.1) hx ⟨u.symm.trans v⟩
  have l := List.all_eq_true.mp labels _ (List.getElem_mem hl)
  change (prime6.contains (tape[t] % 32768) || factor5 (tape[t] % 32768) == y) = true at l
  rw [q, Bool.or_eq_true, List.contains_iff_mem, prime_representative, beq_iff_eq] at l
  exact l.resolve_left fun a => a.2 dm

theorem factor_constraint (hx : x ∈ table6) (dm : HasModule (graph 6 x))
    (hy : y ∈ prime5) (ht : t < 2^5)
    (iso : Same (graph 6 (appendCode 5 y t)) (graph 6 x)) : factor5 x = y := by
  simp only [prime5, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact recover_factor hx dm ht iso _ column5_86 labels_tested.1
  · exact recover_factor hx dm ht iso _ column5_87 labels_tested.2.1
  · exact recover_factor hx dm ht iso _ column5_236 labels_tested.2.2.1
  · exact recover_factor hx dm ht iso _ column5_237 labels_tested.2.2.2

theorem five_composite {H : SimpleGraph (Fin 5)} (h : HasModule H) : HasEH H :=
  eh_module_succ (m := 4) (by simp) h (fun _ hn G => eh_four_labels hn G)

theorem eh_delete (hx : x ∈ table6) (dm : HasModule (graph 6 x))
    (base : factor5 x ≠ 0 → HasEH (graph 5 (factor5 x))) (G : SimpleGraph (Fin 6))
    (e : SimpleGraph.Iso G (graph 6 x)) :
    HasEH (G.comap (Fin.castSucc : Fin 5 → Fin 6)) := by
  obtain ⟨y, hy, ⟨u⟩⟩ := cover5 (G.comap Fin.castSucc)
  apply eh_mono u.symm.toEmbedding
  by_cases h : HasModule (graph 5 y)
  · exact five_composite h
  have a : y ∈ prime5 := by
    rw [← verify_five, List.mem_filter, Bool.not_eq_true', ← prime_iff]
    exact ⟨hy,h⟩
  have sz : table5.all (fun k => k < 2 ^ start 5) = true := by decide +kernel
  obtain ⟨t, ht, ⟨v⟩⟩ := column_lift G (of_decide_eq_true (List.all_eq_true.mp sz y hy)) u
  have f := factor_constraint hx dm a ht ⟨v.trans e⟩
  rw [← f]
  apply base
  rw [f]
  intro ey
  rw [ey] at a
  exact (by decide : 0 ∉ prime5) a

theorem eh_from_factor (hx : x ∈ table6) (dm : HasModule (graph 6 x))
    (base : factor5 x ≠ 0 → HasEH (graph 5 (factor5 x))) : HasEH (graph 6 x) := by
  apply eh_of_module dm
  intro S hs
  obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
    by_contra! h
    have : S = Set.univ := Set.eq_univ_of_forall h
    subst S
    simp at hs
  let e := Equiv.swap a (Fin.last 5)
  let u := SimpleGraph.Iso.comap e.symm (graph 6 x)
  have avoid (z : S) : e z ≠ Fin.last 5 := by
    rw [← show e a = Fin.last 5 from Equiv.swap_apply_left _ _]
    exact fun h => ha ((e.injective h : z.val = a) ▸ z.property)
  let f : S → Fin 5 := fun z => ⟨(e z).val, by
    have h := avoid z
    have hp := (e z).isLt
    exact Nat.lt_of_le_of_ne (by omega) (fun q => h (Fin.ext q))⟩
  have fe (z : S) : (f z).castSucc = e z := rfl
  refine eh_mono ?_ (eh_delete hx dm base _ u)
  refine ⟨⟨f, fun i j h => Subtype.ext (e.injective (congrArg Fin.castSucc h))⟩, ?_⟩
  intro i j
  change (graph 6 x).Adj (e.symm (f i).castSucc) (e.symm (f j).castSucc) ↔
    (graph 6 x).Adj i j
  rw [fe, fe, e.symm_apply_apply, e.symm_apply_apply]

def fromFour : List ℕ := table6.filter (fun x => !prime6.contains x && factor5 x == 0)

theorem four_bank_size : fromFour.length = 102 ∧ fromFour.Nodup := by
  decide +kernel

theorem four_bank {a : ℕ} (h : a ∈ fromFour) : HasEH (graph 6 a) := by
  simp only [fromFour, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  apply eh_from_factor h.1
  · by_contra n
    have hm := List.contains_iff_mem.mpr (prime_representative.mpr ⟨h.1, n⟩)
    exact Bool.false_ne_true (h.2.1.symm.trans hm)
  exact fun t => (t h.2.2).elim

end Ehb
