import TwistCompatibility.Elliptic.DyadicPadic.Image
import TwistCompatibility.Elliptic.DyadicPadic.Angular
import TwistCompatibility.Elliptic.Dyadic.Table

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (Distinct)
open TwistCompatibility.Elliptic.Dyadic (exactCode unboundedGenerators putTrial trial_factors
  trialVal trialUnit scaledTorsion torsion_eq)
open Boundary (candidates)
open Normalized (tail)

variable {h k x : ℚ_[2]} {i j v t : ℕ} {a b d u : ℤ}

theorem distinct (hh : Rep i h a) (hk : Rep j k b) (hne : i ≠ j) : Distinct h k := by
  exact ⟨rep_ne hh,rep_ne hk,sub_ne_zero.mp (rep_ne (rep_sub hh hk hne))⟩

theorem torsion_members (s : Distinct h k) (ht : 0 < t) (hh : Rep (v+t) h (u*d))
    (hk : Rep v k d) (hu : Odd u) :
    let H := 2^(v+t)*(u*d)
    let K := 2^v*d
    ∀ z ∈ [exactCode (H*K)+8*exactCode (-H),exactCode H+8*exactCode (H*(H-K))], z ∈ codes s := by
  dsimp only
  rw [torsion_eq ht hu hk.1,scaledTorsion]
  have he : Rep v (h-k) (2^t*(u*d)-d) := by
    have h₀ := rep_sub hh hk (by omega)
    simpa only [min_eq_right (by omega : v ≤ v+t),Nat.add_sub_cancel_left,
      Nat.sub_self,pow_zero,one_mul] using h₀
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · have hm := pack_hit s (root_zero h k)
    rw [root_product s,pack,rep_digit (rep_mul hh hk),rep_digit (rep_neg hh)] at hm
    exact hm
  · have hm := pack_hit s (root_left h k)
    rw [← cl_mul s.left (sub_ne_zero.mpr s.apart),pack,rep_digit hh,rep_digit (rep_mul hh he)] at hm
    exact hm

theorem quarter {x : ℚ_[2]} (hx : x ≠ 0) : cl2 (x/4) = cl2 x := by
  have hf : (4:ℚ_[2]) ≠ 0 := by norm_num
  have hs : IsSquare (4:ℚ_[2]) := ⟨2,by norm_num⟩
  rw [cl_div hx hf,cl_square hf hs,add_zero]

theorem ordinary (s : Distinct h k) (hx : x ≠ 0) (hh : x-4*h ≠ 0) (hk : x-4*k ≠ 0)
    {z : ℕ} (he : putTrial (code (cl2 x)) (code (cl2 (x-4*h))) (code (cl2 (x-4*k))) = some z) :
    z ∈ codes s := by
  unfold putTrial at he
  split at he
  · rename_i ht
    rw [beq_iff_eq,← code_add,← code_add,← code_zero] at ht
    obtain rfl := Option.some.inj he
    refine pack_hit s (a := cl2 x) (b := cl2 (x-4*h)) (c := cl2 (x-4*k))
      (Or.inr ⟨x/4,code_inj ht,fun _ => (quarter hx).symm,?_,?_⟩)
    · intro _
      rw [show x/4-h = (x-4*h)/4 by ring,quarter hh]
    · intro _
      rw [show x/4-k = (x-4*k)/4 by ring,quarter hk]
  contradiction

theorem trial_member (s : Distinct h k) (hv : v < 2) (ht : 0 < t)
    (hh : Rep (v+t) h (u*d)) (hk : Rep v k d) {n z : ℕ}
    (hn : n ∈ candidates v (tail t))
    (he : putTrial (exactCode n) (exactCode (n-4*(2^(v+t)*(u*d))))
      (exactCode (n-4*(2^v*d))) = some z) : z ∈ codes s := by
  obtain ⟨hf,ho,_,hj,hi⟩ := trial_factors hv ht hn
  have hr := rep_int (trialVal n) ho
  rw [hf,show 4*(2^(v+t)*(u*d)) = 2^(v+t+2)*(u*d) by ring,
    show 4*(2^v*d) = 2^(v+2)*d by ring,
    ← rep_exact hr,← sub_exact hr (rep_four hh) hi.ne,← sub_exact hr (rep_four hk) hj] at he
  exact ordinary s (rep_ne hr) (rep_ne (rep_sub hr (rep_four hh) hi.ne))
    (rep_ne (rep_sub hr (rep_four hk) hj)) he

theorem generators (s : Distinct h k) (hv : v < 2) (ht : 0 < t)
    (hh : Rep (v+t) h (u*d)) (hk : Rep v k d) (hu : Odd u) :
    ∀ z ∈ unboundedGenerators v t u d, z ∈ codes s := by
  intro z hz
  unfold unboundedGenerators at hz
  rcases List.mem_append.mp hz with h₀|h₀
  · exact torsion_members s ht hh hk hu z h₀
  obtain ⟨n,hn,he⟩ := List.mem_filterMap.mp h₀
  exact trial_member s hv ht hh hk hn he

end TwistCompatibility.Elliptic.DyadicPadic
