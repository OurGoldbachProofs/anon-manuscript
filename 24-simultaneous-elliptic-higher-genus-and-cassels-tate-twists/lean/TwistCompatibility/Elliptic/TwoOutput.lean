import TwistCompatibility.Elliptic.Injection
import TwistCompatibility.Elliptic.Schur.Line
import TwistCompatibility.Elliptic.Schur.Reduction

noncomputable section
namespace TwistCompatibility.Elliptic.Ports
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Elliptic.Phase.System (uniformCost)
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] [Fintype K] {k n : ℕ}
    (P : Ports K n) (D : Data K k) (f : Fin k → K)

def threshold (k : ℕ) := 2^(k+1) * 2^k * uniformCost k

theorem contradiction {q : ℕ} (hp : 2 ≤ q) (hq : threshold k < q)
    (h : (q-1)^(k+1) ≤ 2^k * (uniformCost k * q^k)) : False := by
  have e : q^(k+1) ≤ threshold k * q^k := by
    calc
      _ ≤ (2*(q-1))^(k+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by
        rw [mul_pow]
        exact (Nat.mul_le_mul_left _ h).trans (le_of_eq (by unfold threshold; ring))
  rw [pow_succ, mul_comm (q^k)] at e
  exact hq.not_ge (le_of_mul_le_mul_right e (pow_pos (by omega : 0 < q) k))

/-- Count solutions directly over a large finite binary extension. The argument
records unused parameters and works even for empty supports. -/
theorem large (h : Normal D) (hr : P.Ready D f) (he : ∀ i, D.e i = 0 ∨ D.e i = 1)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hq : threshold k < Fintype.card K) :
    P.Avoid D f := by
  by_contra hn
  have bad (z : Fin k → Kˣ) : ∃ p v, P.output D f p v ∧
      (∀ i, P.site D f p v i (z i)) ∧ v ≠ 0 := by
    have t : ¬ P.Good D f (fun i => z i) := fun e => hn ⟨_,e⟩
    unfold Good at t
    push Not at t
    obtain ⟨p,v,ho,hv,ht⟩ := t
    exact ⟨p,v,ho,hv,no_empty hr (z := fun i => z i) ho hv (fun e => ht e.1 e.2)⟩
  choose p v hv using bad
  let color (z : Fin k → Kˣ) := Finset.univ.filter fun i => v z i ≠ 0
  let fiber (S : Finset (Fin k)) := Finset.univ.filter fun z => color z = S
  obtain ⟨S,_,hm⟩ := Finset.univ.exists_max_image (fun S => (fiber S).card) Finset.univ_nonempty
  let Z := fiber S
  have hs (z : Z) (i : Fin k) : i ∈ S ↔ v z i ≠ 0 := by
    have hc : color z = S := (Finset.mem_filter.mp z.property).2
    rw [← hc]
    simp [color]
  have hc : (Fintype.card K - 1)^k ≤ 2^k * Z.card := by
    have ht : Fintype.card (Fin k → Kˣ) ≤ Fintype.card (Finset (Fin k)) * Z.card := by
      by_contra! hh
      obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color hh
      exact (hm y (Finset.mem_univ _)).not_gt hy
    simpa only [Fintype.card_fun,Fintype.card_finset,Fintype.card_units,Fintype.card_fin] using ht
  have hnZ : Z.Nonempty := by
    have ha := pow_pos (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))) k
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (ha.trans_le hc))
  obtain ⟨z,hz⟩ := hnZ
  have ha := activeRows hr h (z := z) (hv z).2.1 (hv z).2.2 (hs ⟨z,hz⟩)
  obtain ⟨B⟩ := frames hr he hf ha
  have lo := injection h he Z (fun z => p z) (fun z => v z)
    (fun z => (hv z).2.2) (fun z => (hv z).1) (fun z => (hv z).2.1) hs
  have hi := total_upper h he B
  apply contradiction Fintype.one_lt_card hq
  rw [pow_succ]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ (lo.trans ((Nat.mul_le_mul_left _ hi).trans (le_of_eq ?_)))
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (by simpa using S.card_le_univ)]

theorem reduced {k n : ℕ} (D : Data (ZMod 2) k) (f : Fin k → ZMod 2) (P : Ports (ZMod 2) n)
    (h : Normal D) (hr : P.Ready D f) : P.Avoid D f := by
  let a := threshold k + 1
  let L := GaloisField 2 a
  let : Fintype L := Fintype.ofFinite L
  let : Algebra (ZMod 2) L := ZMod.algebra L 2
  let g := algebraMap (ZMod 2) L
  have size : threshold k < Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (Nat.succ_ne_zero _)]
    exact lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
  have norm : Normal (D.extend g) := by
    refine ⟨fun i => ?_, fun i j hi hj => ?_⟩
    · exact (congrArg g (h.1 i)).trans (map_zero _)
    change g (D.W i j) = 0
    exact (map_eq_zero_iff _ g.injective).mpr (h.2 i j
      ((map_eq_zero_iff _ g.injective).mp hi) ((map_eq_zero_iff _ g.injective).mp hj))
  have dich : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have bin (t : ZMod 2) : g t = 0 ∨ g t = 1 := by
    rcases dich t with ht|ht <;> simp [ht]
  have ready := P.ready_extend (K := L) D f hr
  have existsGood := (P.extend L).large (D.extend g) (g ∘ f) norm ready
    (fun i => bin (D.e i)) (fun i => bin (f i)) size
  obtain ⟨z,hz⟩ := (P.extend L).binary (D.extend g) (g ∘ f) ready.1 existsGood
  have eq : (fun i => if z i = 0 then (0 : L) else 1) = g ∘ z := by
    funext i
    rcases dich (z i) with ht|ht <;> simp [ht]
  rw [eq] at hz
  exact ⟨z,P.restrictGood (K := L) D f hz⟩

/-- Arbitrary reciprocity matrix and local changes of basis. -/
theorem twoOutput (P : Ports (ZMod 2) 2) (D : Data (ZMod 2) k) (f : Fin k → ZMod 2)
    (hi : P.Isotropic) (ht : ∀ a b, (P.adjusted a b).regular) : P.Avoid D f := by
  refine P.schur D f (fun _ => reduced) hi (Or.inl fun b => ?_)
  simpa [adjusted,shift] using ht 0 b

theorem line (P : Ports (ZMod 2) n) (D : Data (ZMod 2) k) (f : Fin k → ZMod 2)
    (hv : P.vertical) (hf : ∃ i, f i ≠ 0) : P.Avoid D f := by
  by_cases hl : ∃ i, f i ≠ 0 ∧ D.e i = 0
  · exact P.lowerLine D f hv hl
  have hi : P.Isotropic := by simp [Isotropic,hv.2.1,hv.2.2.1,pair]
  refine P.schur D f (fun _ => reduced) hi (Or.inr ⟨hv,hf,?_⟩)
  exact fun i h => by_contra fun hn => hl ⟨i,hn,h⟩

end TwistCompatibility.Elliptic.Ports
