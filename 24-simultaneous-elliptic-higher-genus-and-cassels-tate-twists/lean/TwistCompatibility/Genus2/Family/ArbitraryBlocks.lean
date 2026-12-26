import TwistCompatibility.Genus2.Family.ArbitraryGraphs

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Many
open TwistCompatibility.Genus2.Curves.Pullback
variable {ps : List ℕ} {p : ℕ}

def width (ps : List ℕ) := 4*(model.old.length+ps.length+2)

theorem fold_digits (f : ℤ → ℕ) (s : List ℤ) (a : ℕ) :
    s.foldr (fun x n => f x + 16*n) a =
      s.foldr (fun x n => f x + 16*n) 0 + 16^s.length*a := by
  induction s with
  | nil => simp
  | cons b t ih =>
    rw [List.foldr_cons,List.foldr_cons,ih,List.length_cons,pow_succ]
    ring

theorem project_append (ps : List ℕ) (p q r : ℕ) :
    project (model.old ++ ps ++ [p]) q r = project (model.old ++ ps) q r +
      2^(width ps)*restrictScalar (dual q r) (scalar q p) := by
  let f := fun (a : ℤ) => restrictScalar (dual q r) (scalar q a)
  let s := sources (model.old ++ ps)
  have he : sources (model.old ++ ps ++ [p]) = s ++ [(p : ℤ)] := by simp [sources,s]
  have hw : 2^width ps = 16^s.length := by
    have ht : width ps = 4*s.length := by simp [s,sources,width]
    rw [ht,pow_mul]
    rfl
  change (sources (model.old ++ ps ++ [p])).foldr (fun x n => f x + 16*n) 0 = _
  rw [he,List.foldr_append,List.foldr_cons,List.foldr_nil,mul_zero,add_zero,fold_digits,hw]
  rfl

theorem scalar_self (g : Good p) : scalar p p = 2 := by
  have h := Fresh.leading_code g.1 (show ¬p ∣ (1 : ℤ).natAbs from g.1.not_dvd_one)
  simpa [SquareClass.marker,g.odd,SquareClass.unit,CurveH.symbol] using h

theorem previous_zero (hs : Admissible (ps ++ [p])) (x : ℕ) :
    project (model.old ++ ps) p x = 0 := by
  obtain ⟨_,g,_,hq⟩ := append_iff.mp hs
  have hsrc : ∀ a ∈ sources (model.old ++ ps), scalar p a = 0 := by
    intro a ha
    have ht : sources (model.old ++ ps) = sources model.old ++ ps.map Int.ofNat := by
      simp [sources]
    rw [ht] at ha
    rcases List.mem_append.mp ha with h|h
    · exact g.incoming _ h
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h
    exact scalar_zero g.1 g.odd (hq _ hq')
  let f (a : ℤ) (n : ℕ) := restrictScalar (dual p x) (scalar p a) + 16*n
  change (sources (model.old ++ ps)).foldr f 0 = 0
  generalize sources (model.old ++ ps) = L at hsrc ⊢
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldr_cons,ih (fun b hb => hsrc b (List.mem_cons_of_mem _ hb))]
    unfold f
    rw [hsrc a List.mem_cons_self]
    simp [restrictScalar]

def high (n : ℕ) (z : Fin 2) : List ℕ :=
  if z = 0 then [0,0,0,0] else [2^n,2^(n+1),2^(n+2),2^(n+3)]

theorem projected (hs : Admissible (ps ++ [p])) (z : Fin 2) :
    (block z).map (project (model.old ++ ps ++ [p]) p) = high (width ps) z := by
  have g := (append_iff.mp hs).2.1
  have h4 : p % 4 ≠ 3 := by have := g.2.1; omega
  have he : project (model.old ++ ps ++ [p]) p =
      fun x => 2^width ps * restrictScalar (dual 17 x) 2 := by
    funext x
    rw [project_append,previous_zero hs,zero_add,scalar_self g]
    simp only [dual,beq_iff_eq,g.1.ne_zero,g.odd,h4,show 17%4 ≠ 3 by decide,show 17 ≠ 0 by decide,
      show 17 ≠ 2 by decide,↓reduceIte]
  rw [he]
  generalize width ps = n
  fin_cases z
  · change [2^n * 0,2^n * 0,2^n * 0,2^n * 0] = [0,0,0,0]
    simp
  · change [2^n * 1,2^n * 2,2^n * 4,2^n * 8] = [2^n,2^(n+1),2^(n+2),2^(n+3)]
    simp [pow_add]

theorem new_system (hs : Admissible (ps ++ [p])) (d : ℤ) :
    equations (ps ++ [p]) d = equations ps d ++ high (width ps) (CurveH.symbol p d) := by
  obtain ⟨ho,g,hn,_⟩ := append_iff.mp hs
  rw [normalize hs,normalize ho,assemble,assemble,← List.append_assoc]
  have he : places (model.old ++ ps ++ [p]) = places (model.old ++ ps) ++ [p] := rfl
  rw [he,List.flatMap_append]
  congr 1
  · rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro q hq
    apply List.map_congr_left
    intro r _
    have hz : scalar q p = 0 := by
      change q ∈ places model.old ++ ps at hq
      rcases List.mem_append.mp hq with h|h
      · exact g.outgoing h
      exact scalar_zero (ho.good _ h).1 (ho.good _ h).odd
        (hs.mutualSq q (List.mem_append_left _ h) p (by simp) (fun e => hn (e.symm ▸ h)))
    rw [project_append,hz,show restrictScalar (dual q r) 0 = 0 by simp [restrictScalar],mul_zero,add_zero]
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,normalizedBasis,g.not_old,↓reduceIte]
    exact projected hs _

end TwistCompatibility.Genus2.Curves.CurveF.Many
