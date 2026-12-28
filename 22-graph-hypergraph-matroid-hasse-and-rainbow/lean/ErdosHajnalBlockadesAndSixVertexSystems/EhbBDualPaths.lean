import ErdosHajnalBlockadesAndSixVertexSystems.EhbBGyarfas
import ErdosHajnalBlockadesAndSixVertexSystems.EhbBRodl
import ErdosHajnalBlockadesAndSixVertexSystems.EhbBPureGrowth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- In a path-free graph a sufficiently sparse shore contains an anticomplete
pair with both sides at least the specified fraction of the shore. -/
theorem path_sparse_pair {G : SimpleGraph V} {k r q : ℕ} {T : Finset V}
    (hf : InducedFree (SimpleGraph.pathGraph (k+1)) G)
    (hr : 4+3*k ≤ r) (hq : 0 < q) (ht : r*q ≤ T.card) (h : SparseRows G T T r) :
    ∃ A ⊆ T, ∃ B ⊆ T, q ≤ A.card ∧ q ≤ B.card ∧ FullCross Gᶜ A B := by
  let t := T.card/r
  have ht' : q ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hp : 0 < t := hq.trans_le ht'
  have hd : ∀ y ∈ T, (rowIn G y T).card < t+1 := by
    intro y hy
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact (h y hy).le)
  have hl : 4*t + k*(t+1+t) ≤ T.card := by
    calc
      _ ≤ 4*t + k*(3*t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (4+3*k)*t := by ring
      _ ≤ r*t := Nat.mul_le_mul_right _ hr
      _ ≤ T.card := Nat.mul_div_le _ _
  obtain ⟨A,ha,B,hb,ca,cb,hc⟩ := gyarfas_pair hf hp hd hl
  exact ⟨A,ha,B,hb,ht'.trans ca,ht'.trans cb,hc⟩

/-- The strong Erdős–Hajnal property under path exclusion in *both* colors.
The two forbidden paths may have different orders. -/
theorem dual_path_pairs {G : SimpleGraph V} {k l r a : ℕ}
    (hf : InducedFree (SimpleGraph.pathGraph (k+1)) G)
    (hf' : InducedFree (SimpleGraph.pathGraph (l+1)) Gᶜ)
    (hk : 4+3*k ≤ r) (hl : 4+3*l ≤ r) (ha : 0 < a) (hpow : 8*r ≤ 2^a) :
    LinearPairs G (2 * treeCost (Fintype.card (Fin (k+1))) a (2*a) * r) := by
  intro S q hq hs
  obtain ⟨F,hF,T,ht,hT,hsp⟩ := rodl_integral hf S ha (by omega) hpow
  have hc : r*q ≤ T.card := by
    rw [mul_assoc (2 * treeCost _ _ _)] at hs
    exact Nat.le_of_mul_le_mul_left (hs.trans hT) (Nat.mul_pos (by decide) (treeCost_pos _ _ _))
  rcases hF with rfl|rfl
  · obtain ⟨A,ha',B,hb,ca,cb,hc'⟩ := path_sparse_pair hf hk hq hc hsp
    exact ⟨A,ha'.trans ht,B,hb.trans ht,ca,cb,Or.inr hc'⟩
  · obtain ⟨A,ha',B,hb,ca,cb,hc'⟩ := path_sparse_pair hf' hl hq hc hsp
    exact ⟨A,ha'.trans ht,B,hb.trans ht,ca,cb,Or.inl (by rwa [compl_compl] at hc')⟩

/-- A uniform power law for the class with an excluded path in each color. -/
theorem dual_path_eh (k l : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      InducedFree (SimpleGraph.pathGraph (k+1)) G →
      InducedFree (SimpleGraph.pathGraph (l+1)) Gᶜ →
      ∃ T : Finset V, Homogeneous G T ∧ (Fintype.card V : ℝ) ^ c ≤ T.card := by
  let r := 4 + 3*k + 3*l
  have hr : 0 < r := by unfold r; omega
  let a := 8*r
  have ha : 0 < a := Nat.mul_pos (by decide) hr
  let R := 2 * treeCost (Fintype.card (Fin (k+1))) a (2*a) * r
  have hR : 0 < R := Nat.mul_pos (Nat.mul_pos (by decide) (treeCost_pos _ _ _)) hr
  refine ⟨((3*R : ℕ) : ℝ)⁻¹,by positivity,?_⟩
  intro V inst G hf hf'
  have h : LinearPairs G R := dual_path_pairs hf hf' (by unfold r; omega) (by unfold r; omega)
    ha Nat.lt_two_pow_self.le
  exact linear_pair_eh h hR Nat.lt_two_pow_self.le hR

end Ehb
