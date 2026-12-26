import TwistCompatibility.Genus2.Family.ArbitraryArithmetic

noncomputable section
namespace TwistCompatibility.Genus2.Curves.CurveF.Many
open TwistCompatibility.Genus2.Curves.Pullback

variable {ps : List ℕ} {p : ℕ}

def extend (ps : List ℕ) : Curve :=
  {model with lead := model.lead * ps.prod, active := model.active ++ ps, old := model.old ++ ps}

theorem multiplier (hs : Admissible ps) : ps.prod % 8 = 1 := by
  induction ps with
  | nil => decide
  | cons a as ih =>
    rw [List.prod_cons,Nat.mul_mod,(hs.good a List.mem_cons_self).2.1,
      ih (hs.sub (List.tail_sublist (a::as)))]

theorem old_class (hs : Admissible ps) (hp : p ∈ places model.old) :
    scalar p ps.prod = 0 := by
  rcases List.mem_cons.mp hp with rfl|h
  · simp [scalar,-Nat.cast_list_prod]
  rcases List.mem_cons.mp h with rfl|h
  · have hm := multiplier hs
    have hn : ¬2 ∣ (ps.prod:ℤ).natAbs := by rw [Int.natAbs_natCast]; omega
    rw [Fresh.unit_code Nat.prime_two hn]
    simp [SquareClass.unit,-Nat.cast_list_prod]
    omega
  apply scalar_zero (Fresh.support.2.1.2.1 _ (List.mem_cons_of_mem _ h))
      (by intro he; subst p; exact (by decide : 2 ∉ model.old) h)
  rw [Nat.cast_list_prod]
  apply chi_prod
  rw [List.forall_mem_map]
  exact fun q hq => (hs.good _ hq).reciprocal h

theorem others (hs : Admissible ps) (hp : p ∈ ps) :
    jacobiSym (ps.erase p).prod p = 1 := by
  rw [Nat.cast_list_prod]
  apply chi_prod
  rw [List.forall_mem_map]
  intro q hq
  obtain ⟨hn,hm⟩ := hs.nodup.mem_erase_iff.mp hq
  exact hs.mutualSq p hp q hm hn

theorem adjusted_unit (hs : Admissible ps) (hp : p ∈ ps) (d : ℤ) (i : Fin 4) (j : Fin 5)
    (h : i.val ≠ j.val) :
    Fresh.unitBit model p (ps.prod * d) i j = CurveH.symbol p d := by
  have g := hs.good _ hp
  have he : (ps.prod : ℤ) * d / p = (ps.erase p).prod * d := by
    rw [← List.prod_erase hp,Nat.cast_mul,mul_assoc,Int.mul_ediv_cancel_left _ (by exact_mod_cast g.1.ne_zero)]
  rw [Fresh.unitBit,he,CurveH.symbol,CurveH.symbol,jacobiSym.mul_left,jacobiSym.mul_left,
    jacobiSym.mul_left,g.lead,g.root i j h,others hs hp,mul_one,one_mul,one_mul]

def block (i : Fin 2) :=
  List.ofFn fun k => CurveH.rootRow k
    (fun a b => if a.val = b.val then 0 else 2+i.val)

theorem new_rows (hs : Admissible ps) (hp : p ∈ ps) (d : ℤ) :
    Fresh.images model p (ps.prod * d) = block (CurveH.symbol p d) := by
  have hc : Fresh.cell model p (ps.prod * d) = fun i j =>
      if i.val = j.val then 0 else 2+(CurveH.symbol p d).val := by
    funext i j
    unfold Fresh.cell
    split
    · rfl
    rw [adjusted_unit hs hp d i j (by assumption)]
  rw [Fresh.images,hc,block]

theorem endpoints :
    rowSpace 8 (block 0) = rowSpace 8 (graph [0,0,0,0]) ∧
    rowSpace 8 (block 1) = rowSpace 8 (graph [1,2,4,8]) ∧
    rank (block 0 ++ block 1) = 8 := by
  exact ⟨Pencil.matching (by decide +kernel),Pencil.matching (by decide +kernel),by decide +kernel⟩

/-- The new leading unit contains all the other factors of the enlarged
coefficient, and every nonzero root difference contributes a unit square. -/
theorem local_code (hs : Admissible ps) (hp : p ∈ ps) {d : ℤ} (hu : ¬p ∣ d.natAbs)
    (i : Fin 4) (j : Fin 5) (h : i.val ≠ j.val) :
    SquareClass.FiniteCode p ((extend ps).lead * d * Fresh.difference model i j)
      (2+(CurveH.symbol p d).val) := by
  have g := hs.good _ hp
  let w := model.lead * ((ps.erase p).prod * d) * Fresh.difference model i j
  have he : (extend ps).lead * d * Fresh.difference model i j = (p:ℤ)^1 * w := by
    change model.lead * (ps.prod:ℤ) * d * _ = _
    rw [← List.prod_erase hp,Nat.cast_mul]
    unfold w
    ring
  have hh : jacobiSym w p = jacobiSym d p := by
    simp only [w,jacobiSym.mul_left,g.lead,g.root i j h,others hs hp,one_mul,mul_one]
  refine ⟨1,w,he,?_,?_⟩
  · simp only [w,Int.natAbs_mul,g.1.dvd_mul,not_or]
    exact ⟨⟨(square_character g.1 g.lead).1, (square_character g.1 (others hs hp)).1,hu⟩,
      (square_character g.1 (g.root i j h)).1⟩
  · simp [SquareClass.marker,SquareClass.unit,g.odd,CurveH.symbol,hh]

/-- Raw projected system for a twist prime to the added support. -/
def localBasis (ps : List ℕ) (d : ℤ) (p : ℕ) :=
  if p ∈ places model.old then localRows charts p (scalar p ps.prod ^^^ scalar p d)
  else Fresh.images model p (ps.prod * d)

def normalizedBasis (d : ℤ) (p : ℕ) :=
  if p ∈ places model.old then localRows charts p (scalar p d)
  else block (CurveH.symbol p d)

def assemble (ps : List ℕ) (L : ℕ → List ℕ) :=
  (places (model.old ++ ps)).flatMap fun p => (L p).map (project (model.old ++ ps) p)

def equations (ps : List ℕ) (d : ℤ) := assemble ps (localBasis ps d)

theorem normalize (hs : Admissible ps) (d : ℤ) :
    equations ps d = assemble ps (normalizedBasis d) := by
  rw [equations,assemble,assemble,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q hq
  change q ∈ places model.old ++ ps at hq
  simp only [localBasis,normalizedBasis]
  split
  · rename_i ho
    rw [old_class hs ho,Nat.zero_xor]
  · rename_i ho
    rw [new_rows hs ((List.mem_append.mp hq).resolve_left ho)]

end TwistCompatibility.Genus2.Curves.CurveF.Many
