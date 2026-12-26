import TwistCompatibility.Genus2.MumfordV6.Pairs

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Residue

open Elliptic.Odd PadicGeneral PadicGeneral.Mumford Matrix Module
local notation "F" => ZMod 2
local notation "V" => (Fin 4 → ZMod 2)

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ZMod p} {d : ZMod p}

def total (x y z w : F) : Fin 6 → F := ![x,y,z,w,x+y+z+w,0]

/-- The fifteen nonzero linear functionals on the even words of length
five are the single entries and the sums of two distinct entries. -/
theorem fifteen (a b c d : F) :
    (∀ x y z w : F, a*x+b*y+c*z+d*w = 0) ∨
    ∃ i : Fin 5, ∃ j : Fin 6, i.castSucc ≠ j ∧
      ∀ x y z w : F, a*x+b*y+c*z+d*w = total x y z w i.castSucc + total x y z w j := by
  revert a b c d
  decide +kernel

theorem expand (f : V →ₗ[F] F) :
    ∃ a b c d : F, ∀ x : V, f x = a*x 0 + b*x 1 + c*x 2 + d*x 3 := by
  let e : Fin 4 → V := fun i => Pi.single i 1
  refine ⟨f (e 0),f (e 1),f (e 2),f (e 3),?_⟩
  intro x
  have he : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := by
    funext i
    fin_cases i <;> simp [e]
  refine (congrArg f he).trans ?_
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem full (hp : p ≠ 2) (hr : Function.Injective r) (hd : d ≠ 0)
    (S : Submodule F V)
    (hl : ∀ z, code r d z → (fun i : Fin 4 => z i.castSucc) ∈ S) : S = ⊤ := by
  by_contra ht
  obtain ⟨f,hf,hk⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ht)
  obtain ⟨a,b,c,d',he⟩ := expand f
  rcases fifteen a b c d' with h|⟨i,j,hij,h⟩
  · exact hf (LinearMap.ext fun x => (he x).trans (h _ _ _ _))
  have hh (z : Fin 5 → F) (hz : code r d z) :
      z i = total (z 0) (z 1) (z 2) (z 3) j := by
    have h₀ := hz.1
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h₀
    have h₁ : z 4 = z 0 + z 1 + z 2 + z 3 := by
      rw [eq_comm,← CharTwo.add_eq_zero,add_assoc,add_assoc,add_assoc]
      exact h₀
    have h₂ : total (z 0) (z 1) (z 2) (z 3) i.castSucc = z i := by
      fin_cases i <;> simp [total,h₁]
    have hv := he (fun i => z i.castSucc)
    have hw : f (fun i : Fin 4 => z i.castSucc) = 0 := hk (hl z hz)
    have hq : a*z 0+b*z 1+c*z 2+d'*z 3 = 0 := hv.symm.trans hw
    rw [h,h₂,CharTwo.add_eq_zero] at hq
    exact hq
  cases j using Fin.lastCases with
  | last =>
    obtain ⟨z,hz,hn⟩ := single hp hr hd i
    exact hn (hh z hz)
  | cast j =>
    obtain ⟨z,hz,hn⟩ := pair hp hr hd (show i ≠ j from fun h => hij (congrArg Fin.castSucc h))
    apply hn
    rw [hh z hz]
    have h₁ : z 4 = z 0 + z 1 + z 2 + z 3 := by
      have h₀ := hz.1
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h₀
      rw [eq_comm,← CharTwo.add_eq_zero,add_assoc,add_assoc,add_assoc]
      exact h₀
    fin_cases j <;> simp [total,h₁]

end TwistCompatibility.Genus2.MumfordV6.Residue
