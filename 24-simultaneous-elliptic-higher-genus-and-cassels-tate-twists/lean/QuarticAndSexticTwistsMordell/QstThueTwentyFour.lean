module
public import QuarticAndSexticTwistsMordell.QstOrbitHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def short24 : List Trio :=
  [(1,-1,0),(2,0,0),(0,0,1),(-2,-1,0),(3,1,0),(-2,0,2),(2,-1,1),(-4,-2,-1),(4,-2,1)]

lemma short24Check : ∀ a : Fin 11, ∀ b c : Fin 7,
    let w : Trio := ((a.val:ℤ)-5, (b.val:ℤ)-3, (c.val:ℤ)-3)
    cubicNorm w = 8 → w ∈ short24 := by decide +kernel

lemma short24Orbit {w : Trio} (h : w ∈ short24) : ∃ s, seed24 s ∧ inOrbit w s := by
  simp only [short24,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,Or.inl rfl,orbit_refl _⟩
  · exact ⟨_,Or.inr (.inl rfl),orbit_refl _⟩
  · exact ⟨_,Or.inr (.inr (.inl rfl)),orbit_refl _⟩
  · exact ⟨_,Or.inr (.inr (.inr rfl)),orbit_refl _⟩
  · exact ⟨_,Or.inl rfl,0,1,by decide⟩
  · exact ⟨_,Or.inr (.inl rfl),0,1,by decide⟩
  · exact ⟨_,Or.inr (.inr (.inr rfl)),1,0,by decide⟩
  · exact ⟨_,Or.inr (.inr (.inl rfl)),0,1,by decide⟩
  · exact ⟨_,Or.inr (.inr (.inl rfl)),1,0,by decide⟩

lemma all24Orbits (w : Trio) (h : cubicNorm w = 8) : ∃ s, seed24 s ∧ inOrbit w s := by
  obtain ⟨x,e,hl,hu⟩ := tRealRoot
  have hn (v : Trio) : 0 ≤ tHeight x v :=
    le_trans (by positivity) (tHeightLow hl hu v)
  induction w using (measure (fun v : Trio => ⌊tHeight x v⌋₊)).wf.induction with
  | h w ih =>
    by_cases small : tHeight x w ≤ 96
    · apply short24Orbit
      rcases w with ⟨a,b,c⟩
      have hb : 3*a^2+9*b^2+9*c^2 ≤ 96 := by
        exact_mod_cast (tHeightLow hl hu (a,b,c)).trans small
      have ha : -5 ≤ a ∧ a ≤ 5 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
      have hb' : -3 ≤ b ∧ b ≤ 3 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
      have hc : -3 ≤ c ∧ c ≤ 3 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
      have he := short24Check ⟨(a+5).toNat,by omega⟩ ⟨(b+3).toNat,by omega⟩
        ⟨(c+3).toNat,by omega⟩
      dsimp only at he
      rw [show ((a+5).toNat:ℤ)-5 = a by omega,show ((b+3).toNat:ℤ)-3 = b by omega,
        show ((c+3).toNat:ℤ)-3 = c by omega] at he
      exact he h
    have step (v : Trio) (hv : tHeight x v + 1 < tHeight x w) (hc : cubicNorm v = 8) :
        ∃ s, seed24 s ∧ inOrbit v s := by
      apply ih v _ hc
      change ⌊tHeight x v⌋₊ < ⌊tHeight x w⌋₊
      exact_mod_cast (show (⌊tHeight x v⌋₊:ℝ) < ⌊tHeight x w⌋₊ by
        linarith [Nat.floor_le (hn v),Nat.lt_floor_add_one (tHeight x w)])
    rcases tHeightReduce e hl hu w h (lt_of_not_ge small) with h'|h'
    · obtain ⟨s,hs,hw⟩ := step _ h' ((uNorm w).trans h)
      exact ⟨s,hs,orbit_u hw⟩
    · obtain ⟨s,hs,hw⟩ := step _ h' ((vNorm w).trans h)
      exact ⟨s,hs,orbit_v hw⟩

theorem thue24_exact (a b : ℤ) :
    form24 a b = 2 ↔ (a,b) ∈ ([(1,0),(-2,1),(4,-1),(118,-31)] : List (ℤ × ℤ)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · intro he
    have hn : cubicNorm (2*a+5*b,-b,0) = 8 := by
      simp only [cubicNorm]
      unfold form24 at he
      linear_combination 4*he
    obtain ⟨s,hs,ho⟩ := all24Orbits _ hn
    have ha := orbitZero hs ho rfl
    simp only [zeroAccept, Prod.mk.injEq] at ha
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem thue24_complete : ThueBound24 := by
  intro a b h
  rw [thue24_exact] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rw [abs_le]
  omega

end QuarticAndSexticTwistsMordell
