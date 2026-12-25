import TwistCompatibility.Genus2.Family.FreshRamification

noncomputable section
namespace TwistCompatibility.Genus2.Curves.Fresh

open SquareClass

theorem unit_code {p : ℕ} {a : ℤ} (hp : p.Prime) (hu : ¬p ∣ a.natAbs) :
    scalar p a = unit p a := by
  have hn : a % (p : ℤ) ≠ 0 := by rwa [Ne,← Int.dvd_iff_emod_eq_zero,Int.natCast_dvd]
  rw [scalar,ite_eq_right (by simpa using hp.ne_zero),scalarAux,
    ite_eq_right (by simpa using hn),euler hp hu]

theorem leading_code {p : ℕ} (hp : p.Prime) {a : ℤ} (hu : ¬p ∣ a.natAbs) :
    scalar p ((p:ℤ) * a) = marker p + unit p a := by
  have hn : a % (p : ℤ) ≠ 0 := by rwa [Ne,← Int.dvd_iff_emod_eq_zero,Int.natCast_dvd]
  rw [scalar,ite_eq_right (by simpa using hp.ne_zero),scalarAux,
    ite_eq_left (by simp), Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero),
    scalarAux,ite_eq_right (show ¬ (a % p == 0) = true by simpa using hn),euler hp hu]
  have h := toggle p 0 _ (unit_bound p a)
  simp only [Nat.zero_mod,mul_zero,zero_add] at h
  simpa [marker] using h

theorem unit_one {p : ℕ} (hp : p.Prime) : scalar p 1 = 0 := by
  rw [unit_code (a := 1) hp hp.not_dvd_one]
  by_cases h : p = 2
  · subst p; decide +kernel
  · simp [unit,h,CurveH.symbol]

theorem coefficient {E : Curve} (hs : Supported E) {d : ℤ} {p : ℕ}
    (hp : p.Prime) (hn : p ∉ 2 :: E.old) (hd : d.natAbs = p) :
    ¬p ∣ (E.lead * (d/p)).natAbs ∧
    scalar p (E.lead*d) = marker p + unit p (E.lead * (d/p)) := by
  have hd' : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (hd.symm ▸ dvd_refl _)
  have hunit : (d / p).natAbs = 1 := by
    rw [Int.natAbs_ediv_of_dvd hd',Int.natAbs_natCast,hd,Nat.div_self hp.pos]
  have hl : ¬p ∣ (E.lead * (d/p)).natAbs := by
    rw [Int.natAbs_mul,hunit,mul_one]
    exact unit_of_support hs hp hn hs.2.2.1
  have h := leading_code hp hl
  rw [mul_left_comm,Int.mul_ediv_cancel' hd'] at h
  exact ⟨hl,h⟩

def pointAt (E : Curve) (i : Fin 4) : Point :=
  ⟨E.roots[i.val]!,1,0,0,1,0⟩

theorem root_list {E : Curve} (hs : Supported E) (d : ℤ) (p : ℕ) :
    (AddedPlace.roots E d p).pts = List.ofFn (pointAt E) := by
  apply List.ext_getElem
  · simp [AddedPlace.roots,hs.1]
  · intro i hi hj
    have h : i < E.roots.length := by rw [hs.1]; simp [AddedPlace.roots,hs.1] at hi; omega
    rw [List.getElem_ofFn]
    simp [AddedPlace.roots,pointAt,h]

theorem diagonal {E : Curve} (hs : Supported E) {p : ℕ} (hp : p.Prime)
    (hn : p ∉ 2 :: E.old) (i : Fin 4) (j : Fin 5) :
    difference E i j = 0 ↔ i.val = j.val := by
  constructor
  · intro h
    by_contra hij
    have ht := unit_of_support hs hp hn (hs.2.2.2 i j hij)
    exact ht (by simp [h])
  · intro h
    simp [difference,h]

theorem off_root {E : Curve} (hs : Supported E) {d : ℤ} {p : ℕ}
    (hp : p.Prime) (hn : p ∉ 2 :: E.old) (hd : d.natAbs = p)
    (i : Fin 4) (j : Fin 5) :
    (if difference E i j == 0 then 0 else
      scalar p (E.lead*d) ^^^ scalar p 1 ^^^ scalar p (difference E i j)) =
      cell E p d i j := by
  simp only [cell,beq_iff_eq,diagonal hs hp hn,unit_one hp,Nat.xor_zero]
  split
  · rfl
  · rename_i h
    have hq := unit_of_support hs hp hn (hs.2.2.2 i j h)
    obtain ⟨hu,hlead⟩ := coefficient hs hp hn hd
    have h2 : p ≠ 2 := fun h' => hn (List.mem_cons.mpr (.inl h'))
    rw [hlead,unit_code hp hq]
    have hx := encode_add p 1 0 (E.lead * (d/p)) (difference E i j)
    rw [unit_mul hp hu hq] at hx
    simpa [unitBit,unit,marker,h2] using hx

theorem labels {E : Curve} (hs : Supported E) {d : ℤ} {p : ℕ}
    (hp : p.Prime) (hn : p ∉ 2 :: E.old) (hd : d.natAbs = p) (i : Fin 4) :
    pack (classes E p d (pointAt E i)) = CurveH.rootRow i (cell E p d) := by
  let f := fun a => if a == (0:ℤ) then 0 else
    scalar p (E.lead*d) ^^^ scalar p 1 ^^^ scalar p a
  have hr : E.roots.map (fun a => (pointAt E i).num - (pointAt E i).den * a) =
      List.ofFn (difference E i) := by
    apply List.ext_getElem
    · simp [hs.1]
    · intro j hj hj'
      have h : j < E.roots.length := by simpa using hj
      rw [List.getElem_ofFn]
      simp [difference,pointAt,h]
  have hu : (List.ofFn (difference E i)).map f = List.ofFn (cell E p d i) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (off_root hs hp hn hd i))
  simp only [classes,hr]
  change pack (List.zipWith (fun a y => if a == 0 then sumBits ((List.ofFn
    (difference E i)).map f) else y) (List.ofFn (difference E i))
    ((List.ofFn (difference E i)).map f)) = _
  rw [hu]
  apply congrArg pack
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [diagonal hs hp hn]

theorem actual_images {E : Curve} (hs : Supported E) {d : ℤ}
    (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: E.old) :
    (AddedPlace.roots E d d.natAbs).rows = images E d.natAbs d := by
  change ((AddedPlace.roots E d d.natAbs).pts.map
    (fun w => pack (classes E d.natAbs d w))) = _
  rw [root_list hs,List.map_ofFn,images]
  exact congrArg List.ofFn (funext (labels hs hp hn rfl))

theorem valuation_bijective {E : Curve} (hs : Supported E) {d : ℤ}
    (hp : d.natAbs.Prime) (hn : d.natAbs ∉ 2 :: E.old) :
    Function.Bijective (matrix 4
      ((AddedPlace.roots E d d.natAbs).rows.map (· >>> 4))).mulVecLin := by
  rw [actual_images hs hp hn]
  exact (transverse hs hp hn).2

end TwistCompatibility.Genus2.Curves.Fresh
