module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace SymmetricTableauxAndCodingBounds.Franklin


def Desc (l : List ℕ) : Prop :=
  l.Pairwise (· > ·) ∧ ∀ x ∈ l, 0 < x

noncomputable def staircase (y : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (y+k) :: staircase y k

noncomputable def slope : List ℕ → ℕ
  | [] => 0
  | x :: t => if t ≠ [] ∧ t.headD 0 + 1 = x then slope t + 1 else 1

def base (l : List ℕ) := l.reverse.headD 0

@[simp]
lemma base_last (l : List ℕ) (x : ℕ) : base (l ++ [x]) = x := by
  simp [base]

variable {x y k : ℕ} {t l : List ℕ}

@[simp]
lemma stair_length (y k : ℕ) : (staircase y k).length = k := by
  induction k <;> simp [staircase, *]

lemma stair_mem : x ∈ staircase y k ↔ y ≤ x ∧ x < y+k := by
  induction k with
  | zero => simp [staircase]
  | succ k ih => rw [staircase, List.mem_cons, ih]; omega

lemma stair_append (y a b : ℕ) :
    staircase y (a+b) = staircase (y+a) b ++ staircase y a := by
  induction b with
  | zero => simp [staircase]
  | succ b ih => simp [staircase, ih, ← Nat.add_assoc]

lemma stair_sum (y k : ℕ) :
    2*(staircase y k).sum + k = k*(2*y+k) := by
  induction k with
  | zero => simp [staircase]
  | succ k ih => rw [staircase, List.sum_cons]; nlinarith only [ih]

lemma stair_desc (hy : 0 < y) (ht : Desc t) (hlt : ∀ z ∈ t, z < y) (k : ℕ) :
    Desc (staircase y k ++ t) := by
  have hp : (staircase y k).Pairwise (· > ·) := by
    induction k with
    | zero => simp [staircase]
    | succ k ih =>
      rw [staircase, List.pairwise_cons]
      exact ⟨fun _ h => (stair_mem.mp h).2, ih⟩
  refine ⟨List.pairwise_append.mpr ⟨hp, ht.1, fun _ ha _ hb =>
    lt_of_lt_of_le (hlt _ hb) (stair_mem.mp ha).1⟩, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact hy.trans_le (stair_mem.mp h).1
  · exact ht.2 _ h

lemma slope_ge (y k : ℕ) (t : List ℕ) :
    k ≤ slope (staircase y k ++ t) := by
  induction k with
  | zero => exact zero_le
  | succ k ih =>
    rw [staircase, List.cons_append, slope]
    cases k with
    | zero => split <;> omega
    | succ k =>
      rw [ite_eq_left (by simp [staircase, Nat.add_assoc])]
      exact Nat.succ_le_succ ih

lemma slope_eq (hlt : ∀ z ∈ t, z < y) (hk : 0 < k) :
    slope (staircase (y+1) k ++ t) = k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      rw [staircase, staircase, List.cons_append, List.nil_append, slope]
      rw [ite_eq_right]
      rintro ⟨ht, h⟩
      cases t with
      | nil => contradiction
      | cons z t => simpa using (hlt z (by simp)).ne (by simpa using h)
    | succ k ih =>
      rw [staircase, List.cons_append, slope, ite_eq_left (by simp [staircase, Nat.add_assoc])]
      rw [ih (by omega)]

lemma head_stair (hk : 0 < k) (y : ℕ) (t : List ℕ) :
    (staircase y k ++ t).headD 0 + 1 = y+k := by
  cases k with
  | zero => omega
  | succ k => simp [staircase, Nat.add_assoc]

lemma base_stair (hk : 0 < k) (y : ℕ) : base (staircase y k) = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one, Nat.add_comm k, stair_append]
  simp [staircase]

lemma base_mem (h : l ≠ []) : base l ∈ l := by
  rcases List.eq_nil_or_concat l with rfl|⟨t,z,rfl⟩
  · contradiction
  · simp [List.concat_eq_append]

lemma decompose (h : Desc l) (hne : l ≠ []) :
    ∃ y k t, 0 < y ∧ 0 < k ∧ l = staircase y k ++ t ∧ ∀ z ∈ t, z+1 < y := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    have hx := h.2 x (by simp)
    have hl := (List.pairwise_cons.mp h.1).1
    by_cases hgap : ∀ z ∈ l, z+1 < x
    · exact ⟨x,1,l,hx,by decide,by simp [staircase],hgap⟩
    push Not at hgap
    obtain ⟨z,hz,hxz⟩ := hgap
    obtain ⟨y,k,t,hy,hk,he,ht⟩ :=
      ih ⟨(List.pairwise_cons.mp h.1).2, fun z hz => h.2 z (by simp [hz])⟩
        (List.ne_nil_of_mem hz)
    subst l
    have hm := hl (y+k-1) (List.mem_append_left _ (stair_mem.mpr (by omega)))
    have e : x = y+k := by
      rcases List.mem_append.mp hz with h₁|h₁
      · have := (stair_mem.mp h₁).2; omega
      · have := ht _ h₁; omega
    exact ⟨y,k+1,t,hy,by omega,by simp [staircase, e],ht⟩

/-- When the last row is longer than the slope, shave the leading staircase
and append the removed boxes as a new bottom row. In the reverse direction,
remove the last row and place its boxes on the first rows. -/
def mate (l : List ℕ) : List ℕ :=
  let k := slope l
  let b := base l
  if k < b then
    if b = k+1 ∧ k = l.length then l
    else staircase (l.headD 0 - k) k ++ (l.drop k ++ [k])
  else
    if b = l.length then l
    else staircase (l.headD 0 + 2 - b) b ++ (l.drop b).dropLast

/-- The two sides share the middle rows. After removing one box from each
of the leading k rows there is room to append a row of length k. -/
def Fits (y k : ℕ) (t : List ℕ) : Prop :=
  0 < k ∧ k < y ∧ t.Pairwise (· > ·) ∧ ∀ z ∈ t, k < z ∧ z < y

lemma move_down (h : Fits y k t) :
    mate (staircase (y+1) k ++ t) = staircase y k ++ (t ++ [k]) := by
  obtain ⟨hk, hky, _, h⟩ := h
  have hb : k < base (staircase (y+1) k ++ t) := by
    have hm := base_mem (l:=staircase (y+1) k ++ t)
      (by intro he; apply_fun List.length at he; simp at he; omega)
    rcases List.mem_append.mp hm with hl|hr
    · exact hky.trans_le (Nat.le_succ y |>.trans (stair_mem.mp hl).1)
    · exact (h _ hr).1
  have hex : ¬ (base (staircase (y+1) k ++ t) = k+1 ∧
      k = (staircase (y+1) k ++ t).length) := by
    rintro ⟨be, le⟩
    have ht : t = [] := by simpa using le
    rw [ht, List.append_nil, base_stair hk] at be
    omega
  simp only [mate, slope_eq (fun z hz => (h z hz).2) hk, ite_eq_left hb, ite_eq_right hex]
  rw [show (staircase (y+1) k ++ t).headD 0 - k = y by have := head_stair hk (y+1) t; omega,
      show (staircase (y+1) k ++ t).drop k = t by
        simp]

lemma move_up (h : Fits y k t) :
    mate (staircase y k ++ (t ++ [k])) = staircase (y+1) k ++ t := by
  have hb : base (staircase y k ++ (t ++ [k])) = k := by
    rw [← List.append_assoc, base_last]
  have he := head_stair h.1 y (t ++ [k])
  simp only [mate, hb, ite_eq_right (not_lt_of_ge (slope_ge _ _ _))]
  rw [ite_eq_right (by simp), show (staircase y k ++ (t ++ [k])).headD 0 + 2 - k = y+1 by omega,
      show (staircase y k ++ (t ++ [k])).drop k = t ++ [k] by
        simp, List.dropLast_concat]

lemma fits_data (h : Fits y k t) :
    Desc (staircase (y+1) k ++ t) ∧ Desc (staircase y k ++ (t ++ [k])) ∧
    (staircase (y+1) k ++ t).sum = (staircase y k ++ (t ++ [k])).sum := by
  obtain ⟨hk,hky,hd,h⟩ := h
  have hp : ∀ z ∈ t, 0 < z := fun z hz => hk.trans (h _ hz).1
  refine ⟨stair_desc (by omega) ⟨hd,hp⟩ (fun z hz => (h _ hz).2.trans (by omega)) _,
    stair_desc (by omega) ⟨List.pairwise_append.mpr ⟨hd, by simp, ?_⟩, ?_⟩ ?_ _, ?_⟩
  · simpa using show ∀ z ∈ t, z > k from fun z hz => (h z hz).1
  · simp only [List.mem_append, List.mem_singleton]
    rintro z (hz|rfl)
    · exact hp z hz
    · exact hk
  · simp only [List.mem_append, List.mem_singleton]
    rintro z (hz|rfl)
    · exact (h z hz).2
    · exact hky
  · simp only [List.sum_append, List.sum_cons, List.sum_nil]
    nlinarith only [stair_sum y k, stair_sum (y+1) k]

lemma base_le (h : Desc l) (hx : x ∈ l) : base l ≤ x := by
  rcases List.eq_nil_or_concat l with rfl|⟨t,z,rfl⟩
  · contradiction
  · rw [List.concat_eq_append, base_last]
    rw [List.concat_eq_append] at hx h
    rcases List.mem_append.mp hx with hm|hm
    · exact le_of_lt ((List.pairwise_append.mp h.1).2.2 _ hm z (by simp))
    · exact le_of_eq ((List.mem_singleton.mp hm).symm)

/-- The two families have k rows and smallest part k or k+1. -/
def exception (m : ℤ) :=
  staircase (m.natAbs + if m < 0 then 1 else 0) m.natAbs

@[simp]
lemma exception_nat (k : ℕ) : exception k = staircase k k := by
  simp [exception, show ¬ (k : ℤ) < 0 by omega]

lemma exception_neg (hk : 0 < k) : exception (- (k : ℤ)) = staircase (k+1) k := by
  simp [exception,hk]

lemma classify (h : Desc l) :
    (∃ m : ℤ, l = exception m) ∨
      ∃ y k t, Fits y k t ∧
        (l = staircase (y+1) k ++ t ∨ l = staircase y k ++ (t ++ [k])) := by
  by_cases hn : l = []
  · exact .inl ⟨0, by simp [hn,exception,staircase]⟩
  have hb := h.2 _ (base_mem hn)
  obtain ⟨y,k,t,hy,hk,rfl,ht⟩ := decompose h hn
  let b := base (staircase y k ++ t)
  change 0 < b at hb
  have hby : b ≤ y := base_le h (List.mem_append_left _ (stair_mem.mpr (by omega)))
  by_cases hkb : k < b
  · by_cases hky : y = k+1
    · have he : t = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have hl : b ≤ z := base_le h (List.mem_append_right _ hz)
        have := ht _ hz
        omega
      exact .inl ⟨-(k : ℤ), by rw [exception_neg hk, hky, he, List.append_nil]⟩
    refine .inr ⟨y-1,k,t,⟨hk,by omega,(List.pairwise_append.mp h.1).2.1,?_⟩,
      .inl (by rw [Nat.sub_add_cancel hy])⟩
    intro z hz
    have hl : b ≤ z := base_le h (List.mem_append_right _ hz)
    have := ht _ hz
    omega
  · have hd : staircase y k ++ t =
        staircase (y+(k-b)) b ++ (staircase y (k-b) ++ t) := by
      rw [← List.append_assoc, ← stair_append, Nat.sub_add_cancel (by omega)]
    rcases List.eq_nil_or_concat (staircase y (k-b) ++ t) with hu|⟨u,c,hu⟩
    · have hk' := congrArg List.length hu
      simp only [List.length_append, stair_length, List.length_nil] at hk'
      rw [hu,List.append_nil,show k-b=0 by omega, Nat.add_zero] at hd
      have e : b = y := by
        change base (staircase y k ++ t) = y
        rw [hd,base_stair hb]
      exact .inl ⟨b, by rw [hd,exception_nat,e]⟩
    rw [List.concat_eq_append] at hu
    rw [hu] at hd
    have e : c = b := by
      change c = base (staircase y k ++ t)
      rw [hd,← List.append_assoc,base_last]
    subst c
    have hlt : ∀ z ∈ u ++ [b], z < y + (k-b) := by
      rw [← hu]
      intro z hz
      rcases List.mem_append.mp hz with hm|hm
      · exact (stair_mem.mp hm).2
      · have := ht z hm; omega
    rw [hd] at h
    have hpair := List.pairwise_append.mp (List.pairwise_append.mp h.1).2.1
    exact .inr ⟨y+(k-b),b,u,⟨hb,hlt _ (by simp),hpair.1, fun z hz =>
      ⟨hpair.2.2 z hz b (by simp), hlt _ (List.mem_append_left _ hz)⟩⟩, .inr hd⟩

lemma exception_fixed (m : ℤ) : mate (exception m) = exception m := by
  by_cases hm : m = 0
  · subst m; rfl
  let k := m.natAbs
  have hk : 0 < k := Int.natAbs_pos.mpr hm
  have hs : ∀ y, 0 < y → slope (staircase y k) = k := by
    rintro (_|y) hy
    · omega
    · simpa using slope_eq (t:=[]) (y:=y) (by simp) hk
  change mate (staircase (k + if m < 0 then 1 else 0) k) =
    staircase (k + if m < 0 then 1 else 0) k
  split
  · simp [mate,base_stair hk,hs (k+1) (by omega)]
  · simp [mate,base_stair hk,hs _ hk]

def sign (l : List ℕ) := (-1 : ℤ)^l.length

lemma move_sign (h : Fits y k t) :
    sign (staircase (y+1) k ++ t) + sign (mate (staircase (y+1) k ++ t)) = 0 := by
  rw [move_down h]
  simp [sign, ← Nat.add_assoc, pow_succ]

theorem involution (h : Desc l) :
    Desc (mate l) ∧ (mate l).sum = l.sum ∧ mate (mate l) = l ∧
      ((∃ m : ℤ, l = exception m) ∨ sign l + sign (mate l) = 0) := by
  rcases classify h with he|⟨y,k,t,hf,rfl|rfl⟩
  · obtain ⟨m,rfl⟩ := he
    simp only [exception_fixed]
    exact ⟨h,trivial,trivial,.inl ⟨m,rfl⟩⟩
  · have hd := fits_data hf
    refine ⟨?_,?_,?_,.inr (move_sign hf)⟩
    · rw [move_down hf]; exact hd.2.1
    · rw [move_down hf]; exact hd.2.2.symm
    · rw [move_down hf,move_up hf]
  · have hd := fits_data hf
    refine ⟨?_,?_,?_,.inr ?_⟩
    · rw [move_up hf]; exact hd.1
    · rw [move_up hf]; exact hd.2.2
    · rw [move_up hf,move_down hf]
    · rw [move_up hf, add_comm]
      simpa only [move_down hf] using move_sign hf

end SymmetricTableauxAndCodingBounds.Franklin
