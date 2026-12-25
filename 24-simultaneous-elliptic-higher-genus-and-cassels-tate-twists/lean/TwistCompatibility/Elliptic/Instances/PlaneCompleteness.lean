import TwistCompatibility.Elliptic.Boundary.PlaneSpaces
import TwistCompatibility.Elliptic.Boundary.TestSpaces

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary

def outE : V →ₗ[F] Pair where
  toFun v := ![v 0 + v 6, v 3 + v 7]
  map_add' v w := by ext i; fin_cases i <;> simp <;> abel
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add]

def outF (a b : F) : V →ₗ[F] Pair where
  toFun v := ![v 0 + v 1, v 3 + v 4] + a • ![v 6,v 7] + b • ![v 2,v 5]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add] <;> abel
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add] <;> ring

/-- Intrinsic eligibility of a two-dimensional isotropic subspace. -/
def Admissible (W : Isotropic 2) : Prop :=
  ∀ a b : F, Function.Injective (fun v : ↥W.val => (outE v.val, outF a b v.val)) ∧
    outE.comp W.val.subtype ≠ 0 ∧ (outF a b).comp W.val.subtype ≠ 0 ∧
    (outE + outF a b).comp W.val.subtype ≠ 0

theorem nonzero_code {x : ℕ} (hx : x < 256) (hn : 0 < x) : vec x ≠ 0 :=
  fun he => hn.ne' (vec_inj hx (by decide : 0 < 256) (he.trans vec_zero.symm))

theorem on_codes {W : Isotropic 2} {s : Codes} (hs : imageSet (0 :: s) = (W.val : Set V))
    (g : V →ₗ[F] Pair) (hg : g.comp W.val.subtype ≠ 0) :
    ∃ x ∈ s, g (vec x) ≠ 0 := by
  by_contra! h
  apply hg
  apply LinearMap.ext
  intro v
  have hv : v.val ∈ imageSet (0 :: s) := hs.symm ▸ (show v.val ∈ (W.val : Set V) from v.property)
  obtain ⟨x,hx,he⟩ := hv
  change g v.val = 0
  rw [← he]
  rcases List.mem_cons.mp hx with rfl|hx
  · rw [vec_zero,map_zero]
  · exact h x hx

theorem outE_code (x : ℕ) : outE (vec x) = read₂ (e x) := (read_e x).symm

theorem outF_code (a b x : ℕ) (ha : a ∈ [0,1]) (hb : b ∈ [0,1]) :
    outF a b (vec x) = read₂ (f x a b) := (read_f x a b ha hb).symm

theorem all_eligible (W : Isotropic 2) (h : Admissible W) :
    ∃ s ∈ planes, imageSet (0 :: s) = (W.val : Set V) := by
  obtain ⟨x,y,hx,hxy,hyz,hc⟩ := canonical W
  have hs := codes_exact W x y hc
  have hm (z : ℕ) (hz : z ∈ triple x y) : z < 256 ∧ vec z ∈ W.val := by
    apply (codes_mem W _).mp
    rw [hc]
    simp [triple] at hz
    simp [hz]
  have hhx := hm x (by simp [triple])
  have hhy := hm y (by simp [triple])
  refine ⟨_, (plane_mem x y).mpr ⟨hhx.1,hhy.1,?_⟩,hs⟩
  have ho : ox x y = false := by
    have hh : form (vec x) (vec y) = 0 := W.property.2 hhy.2 _ hhx.2
    rw [ox_eq] at hh
    cases hu : ox x y
    · rfl
    · rw [hu] at hh
      exact (one_ne_zero hh).elim
  simp only [planeOK,planeOutputs,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.any_eq_true,List.all_eq_true,Bool.or_eq_true,bne_iff_ne]
  refine ⟨⟨⟨⟨hx,hxy⟩,hyz⟩,ho⟩,?_,?_⟩
  · obtain ⟨z,hz,hne⟩ := on_codes hs _ (h 0 0).2.1
    exact ⟨z,hz,fun he => hne (by rw [outE_code,he,read_zero])⟩
  intro a ha b hb
  obtain ⟨hi,_,hf,hg⟩ := h a b
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    have hzz : 0 < z := by
      simp [triple] at hz
      rcases hz with rfl | rfl | rfl <;> omega
    have hnp := nonzero_code (hm _ hz).1 hzz
    by_contra! hh
    have hEq : (⟨vec z,(hm _ hz).2⟩ : ↥W.val) = 0 := by
      apply hi
      change (outE (vec z), outF a b (vec z)) = (outE 0, outF a b 0)
      rw [outE_code,outF_code a b z ha hb,hh.1,hh.2,map_zero,map_zero,read_zero]
    exact hnp (congrArg Subtype.val hEq)
  · obtain ⟨z,hz,hne⟩ := on_codes hs _ hf
    exact ⟨z,hz,fun he => hne (by rw [outF_code a b z ha hb,he,read_zero])⟩
  · obtain ⟨z,hz,hne⟩ := on_codes hs _ hg
    refine ⟨z,hz,fun he => hne ?_⟩
    rw [LinearMap.add_apply,outE_code,outF_code a b z ha hb,he]
    funext i
    exact CharTwo.add_self_eq_zero _

end TwistCompatibility.Elliptic.Boundary
