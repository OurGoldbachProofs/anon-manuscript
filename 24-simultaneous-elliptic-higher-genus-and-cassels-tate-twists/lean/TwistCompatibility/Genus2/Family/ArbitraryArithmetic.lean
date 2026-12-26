import TwistCompatibility.Genus2.Family.PrimeModels

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Many
open TwistCompatibility.Genus2.Curves.Pullback

def Good (p : ℕ) : Prop :=
  p.Prime ∧ p % 8 = 1 ∧ ∀ a ∈ sources model.old, jacobiSym a p = 1

structure Admissible (ps : List ℕ) : Prop where
  nodup : ps.Nodup
  good : ∀ p ∈ ps, Good p
  mutualSq : ∀ p ∈ ps, ∀ q ∈ ps, q ≠ p → jacobiSym q p = 1

variable {ps : List ℕ} {p q : ℕ}

theorem Good.not_old (hp : Good p) : p ∉ places model.old := by
  have ho := hp.2.1
  change p ∉ [0,2,3,7,31]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem Good.odd (hp : Good p) : p ≠ 2 := fun h => hp.not_old (h ▸ (by decide : 2 ∈ places model.old))

theorem Admissible.sub {ts : List ℕ} (hs : Admissible ps) (ht : ts.Sublist ps) :
    Admissible ts :=
  ⟨hs.nodup.sublist ht,fun _ h => hs.good _ (ht.subset h),
    fun _ h _ k => hs.mutualSq _ (ht.subset h) _ (ht.subset k)⟩

theorem append_iff : Admissible (ps ++ [p]) ↔ Admissible ps ∧ Good p ∧ p ∉ ps ∧
    ∀ q ∈ ps, jacobiSym q p = 1 := by
  constructor
  · intro hs
    have hp : p ∉ ps := by
      intro h
      exact (List.nodup_append.mp hs.nodup).2.2 _ h p (by simp) rfl
    have ht : p ∈ ps ++ [p] := by simp
    exact ⟨hs.sub (List.sublist_append_left _ _),hs.good p ht,hp,fun q h =>
      hs.mutualSq p ht _ (List.mem_append_left _ h) (fun e => hp (e ▸ h))⟩
  rintro ⟨hs,hp,hn,hq⟩
  refine ⟨List.nodup_append.mpr ⟨hs.nodup,by simp,?_⟩,?_,?_⟩
  · simpa using (show ∀ a ∈ ps, a ≠ p from fun a ha e => hn (e ▸ ha))
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hs.good _ h
    · rwa [List.mem_singleton.mp h]
  intro a ha b hb hne
  simp only [List.mem_append,List.mem_singleton] at ha hb
  rcases ha with ha|rfl <;> rcases hb with hb|rfl
  · exact hs.mutualSq _ ha _ hb hne
  · let : Fact b.Prime := ⟨hp.1⟩
    let : Fact a.Prime := ⟨(hs.good a ha).1⟩
    have h4 : b % 4 = 1 := by have := hp.2.1; omega
    rw [← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.quadratic_reciprocity_one_mod_four h4 (hs.good _ ha).odd,
      jacobiSym.legendreSym.to_jacobiSym]
    exact hq a ha
  · exact hq b hb
  exact (hne rfl).elim

theorem square_character {a : ℤ} (hp : p.Prime) (h : jacobiSym a p = 1) :
    ¬p ∣ a.natAbs ∧ IsSquare (a : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have hn : (a : ZMod p) ≠ 0 := by
    intro he
    have hz := (legendreSym.eq_zero_iff p a).mpr he
    omega
  exact ⟨by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd] at hn,
    (legendreSym.eq_one_iff p hn).mp h⟩

theorem scalar_zero {a : ℤ} (hp : p.Prime) (ho : p ≠ 2) (h : jacobiSym a p = 1) :
    scalar p a = 0 := by
  rw [Fresh.unit_code hp (square_character hp h).1]
  simp [SquareClass.unit,ho,CurveH.symbol,h]

theorem Good.incoming (hp : Good p) (a : ℤ) (ha : a ∈ sources model.old) :
    scalar p a = 0 := scalar_zero hp.1 hp.odd (hp.2.2 a ha)

theorem Good.reciprocal (hp : Good p) (hq : q ∈ model.old) : jacobiSym p q = 1 := by
  have hq' := Fresh.support.2.1.2.1 q (List.mem_cons_of_mem _ hq)
  have hn : q ≠ 2 := by
    intro h
    subst q
    exact (by decide : 2 ∉ model.old) hq
  let : Fact p.Prime := ⟨hp.1⟩
  let : Fact q.Prime := ⟨hq'⟩
  have h4 : p % 4 = 1 := by have := hp.2.1; omega
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.quadratic_reciprocity_one_mod_four h4 hn,
    jacobiSym.legendreSym.to_jacobiSym]
  exact hp.2.2 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)))

theorem Good.outgoing (hp : Good p) (hq : q ∈ places model.old) : scalar q p = 0 := by
  rcases List.mem_cons.mp hq with rfl|h
  · simp [scalar]
  rcases List.mem_cons.mp h with rfl|h
  · have hn : ¬2 ∣ (p:ℤ).natAbs := by
      rw [Int.natAbs_natCast]; have := hp.2.1; omega
    rw [Fresh.unit_code Nat.prime_two hn]
    simp [SquareClass.unit]
    have := hp.2.1
    omega
  · exact scalar_zero (Fresh.support.2.1.2.1 _ (List.mem_cons_of_mem _ h))
      (by intro he; subst q; exact (by decide : 2 ∉ model.old) h) (hp.reciprocal h)

theorem chi_prod (p : ℕ) (as : List ℤ) (ha : ∀ a ∈ as, jacobiSym a p = 1) :
    jacobiSym as.prod p = 1 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.prod_cons,jacobiSym.mul_left,ha a List.mem_cons_self,one_mul]
    exact ih (fun b h => ha b (List.mem_cons_of_mem _ h))

theorem Good.lead (hp : Good p) : jacobiSym model.lead p = 1 := by
  change jacobiSym (2*7*31) p = 1
  rw [jacobiSym.mul_left,jacobiSym.mul_left,hp.2.2 2 (by decide),hp.2.2 7 (by decide),
    hp.2.2 31 (by decide),mul_one,mul_one]

theorem Good.root (hp : Good p) (i : Fin 4) (j : Fin 5) (h : i.val ≠ j.val) :
    jacobiSym (Fresh.difference model i j) p = 1 := by
  have ht : ∃ s : List ℤ, (∀ a ∈ s, a ∈ sources model.old) ∧
      Fresh.difference model i j = s.prod := by
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact ⟨[-1],by decide,by decide⟩
    · exact ⟨[-1,2,2],by decide,by decide⟩
    · exact ⟨[-1,2,2,7],by decide,by decide⟩
    · exact ⟨[-1,2,2,2,2,2],by decide,by decide⟩
    · exact ⟨[],by decide,by decide⟩
    · exact (h rfl).elim
    · exact ⟨[-1,3],by decide,by decide⟩
    · exact ⟨[-1,3,3,3],by decide,by decide⟩
    · exact ⟨[-1,31],by decide,by decide⟩
    · exact ⟨[2,2],by decide,by decide⟩
    · exact ⟨[3],by decide,by decide⟩
    · exact (h rfl).elim
    · exact ⟨[-1,2,2,2,3],by decide,by decide⟩
    · exact ⟨[-1,2,2,7],by decide,by decide⟩
    · exact ⟨[2,2,7],by decide,by decide⟩
    · exact ⟨[3,3,3],by decide,by decide⟩
    · exact ⟨[2,2,2,3],by decide,by decide⟩
    · exact (h rfl).elim
    · exact ⟨[-1,2,2],by decide,by decide⟩
  obtain ⟨s,hs,he⟩ := ht
  rw [he]
  exact chi_prod _ _ (fun a ha => hp.2.2 a (hs a ha))

end TwistCompatibility.Genus2.Curves.CurveF.Many
