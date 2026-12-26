import TwistCompatibility.Elliptic.Boundary.EqChart

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n m g l d r : ℕ}

def chartCost (n m g : ℕ) := (2 + 2 * (n + (g + m))) ^ n

def frequencyCost (n m g : ℕ) := 2^(n+m) * chartCost n m g

namespace Family
variable (A : Family K n m g l)

theorem cost_le (I : Finset (Fin m)) (P : Finset (Fin n)) :
    (1 + 2 * Fintype.card (Idx g I P) + 1) ^ Fintype.card (Pencil.Free P) ≤ chartCost n m g := by
  have hm : I.card ≤ m := by simpa using I.card_le_univ
  have hn : P.card ≤ n := by simpa using P.card_le_univ
  have hc : Pᶜ.card ≤ n := by simpa using Pᶜ.card_le_univ
  simp only [Idx,Pencil.Free,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,chartCost]
  exact (Nat.pow_le_pow_left (by omega : 1+2*(P.card+(g+I.card))+1 ≤ 2+2*(n+(g+m))) _).trans
    (Nat.pow_le_pow_right (by omega) hc)

/-- For fixed coefficients on the independent lower rows, the t-parameters on
one chart have the expected exponent γ + d + r. -/
theorem upper_parameters {S : Type} [Fintype S] (f : S → Freq K n m) (hf : Function.Injective f)
    (I : Finset (Fin m)) (P : Finset (Fin n)) (hi : I.card = d) (hp : P.card = g+d+r)
    (hstr : ∀ s, A.stratum d r (f s)) (hsel : ∀ s, A.selected (f s) I)
    (he : ∀ s, (A.block I P (f s)).det ≠ 0)
    (hw : ∀ s t, ∀ i : ↥I, (f s).2 i = (f t).2 i) :
    Fintype.card S ≤ chartCost n m g * Fintype.card K ^ (g+d+r) := by
  let z (s : S) (i : ↥P) := (f s).1 i
  have hb (y) : Fintype.card {s // z s = y} ≤ chartCost n m g := by
    refine le_trans ?_ (cost_le I P)
    refine A.isolated I P (fun a : {s // z s = y} => f a) (hf.comp Subtype.val_injective)
      hi hp (fun a => hstr a) (fun a => hsel a) (fun a => he a) (fun a b => hw a b) ?_
    exact fun a b i => congrFun (a.property.trans b.property.symm) i
  refine (countByFibers z _ hb).trans ?_
  rw [Fintype.card_fun,Fintype.card_coe,hp,mul_comm]

theorem all_parameters {S : Type} [Fintype S] (f : S → Freq K n m) (hf : Function.Injective f)
    (I : Finset (Fin m)) (P : Finset (Fin n)) (hi : I.card = d) (hp : P.card = g+d+r)
    (hstr : ∀ s, A.stratum d r (f s)) (hsel : ∀ s, A.selected (f s) I)
    (he : ∀ s, (A.block I P (f s)).det ≠ 0) :
    Fintype.card S ≤ chartCost n m g * Fintype.card K ^ (g+2*d+r) := by
  let z (s : S) (i : ↥I) := (f s).2 i
  have hb (y) : Fintype.card {s // z s = y} ≤ chartCost n m g * Fintype.card K ^ (g+d+r) := by
    refine A.upper_parameters (fun a : {s // z s = y} => f a) (hf.comp Subtype.val_injective)
      I P hi hp (fun a => hstr a) (fun a => hsel a) (fun a => he a) ?_
    exact fun a b i => congrFun (a.property.trans b.property.symm) i
  refine (countByFibers z _ hb).trans ?_
  rw [Fintype.card_fun,Fintype.card_coe,hi,mul_left_comm,← pow_add,
    show d+(g+d+r) = g+2*d+r by omega]

theorem stratum_count (d r : ℕ) :
    Fintype.card {p // A.stratum d r p} ≤ frequencyCost n m g * Fintype.card K ^ (g+2*d+r) := by
  let S := {p // A.stratum d r p}
  let T := Finset (Fin n) × Finset (Fin m)
  have charts (s : S) : ∃ c : T, c.2.card = d ∧ c.1.card = g+d+r ∧
      A.selected s.val c.2 ∧ (A.block c.2 c.1 s.val).det ≠ 0 := by
    obtain ⟨I,h,hs⟩ := A.select s
    have hi : I.card = d := Nat.add_left_cancel (h.symm.trans s.property.1)
    obtain ⟨P,hp,he⟩ := A.principal I s.property hi hs
    exact ⟨(P,I),hi,hp,hs,he⟩
  choose z hz using charts
  have hb (c : T) : Fintype.card {s // z s = c} ≤
      chartCost n m g * Fintype.card K ^ (g+2*d+r) := by
    cases isEmpty_or_nonempty {s // z s = c} with
    | inl h => simp
    | inr h =>
      obtain ⟨s, rfl⟩ := h
      refine A.all_parameters (fun a : {s' // z s' = z s} => a.val.val)
        (Subtype.val_injective.comp Subtype.val_injective) (z s).2 (z s).1
        (hz s).1 (hz s).2.1 (fun a => a.val.property) ?_ ?_
      · rintro ⟨a,ha⟩
        dsimp only
        rw [← ha]
        exact (hz a).2.2.1
      · rintro ⟨a,ha⟩
        dsimp only
        rw [← ha]
        exact (hz a).2.2.2
  refine (countByFibers z _ hb).trans ?_
  simp only [T,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← pow_add,
    frequencyCost,mul_assoc,le_refl]

end Family
end TwistCompatibility.Elliptic.Boundary.EqNine
