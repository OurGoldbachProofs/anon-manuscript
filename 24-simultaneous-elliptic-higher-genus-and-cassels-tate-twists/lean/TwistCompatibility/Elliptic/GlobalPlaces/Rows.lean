import TwistCompatibility.Elliptic.GlobalPlaces.Columns

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces

open Descent
open TwistCompatibility.Genus2.Curves (bits)
variable {p : ℕ} [Fact p.Prime] {c : Curve} {d u : ℤ}

theorem local_bound (p : ℕ) [Fact p.Prime] (x : Pair) : localPair p x < radix p ^ 2 := by
  by_cases hp : p = 2
  · subst p
    rw [localPair_two]
    exact DyadicPadic.pack_lt _ _
  rw [localPair_odd hp]
  simp only [radix,beq_iff_eq,hp,↓reduceIte]
  exact (by decide +kernel : ∀ a b : Odd.Class, packOdd a b < 4^2) _ _

theorem generator_hit (hc : c ∈ examples) (hp : p ∈ 2 :: c.ps) (hu : u ∈ layers p)
    {w : ℕ} (hw : w ∈ generators p (u*c.H) (u*c.K)) :
    w ∈ localImage p (u*c.H) (u*c.K) := by
  have h := point_certificates c hc p hp u hu
  simp only [verified,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  exact samples_subset (distinct_twist hc (layer_ne c hc p hp u hu)) (h.1 w hw)

def equations (c : Curve) (p : ℕ) (u : ℤ) (v : Fin (dim c) → F) :=
  ∀ w ∈ generators p (u*c.H) (u*c.K), bits (dim c) (project c p w) ⬝ᵥ v = 0

theorem equations_iff (hc : c ∈ examples) (hp : p ∈ 2 :: c.ps) (hu : u ∈ layers p)
    (v : Fin (dim c) → F) :
    equations c p u v ↔ allowed p (u*c.H) (u*c.K) (localPair p (input c v)) = true := by
  simp only [equations,allowed,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,
    local_bound,true_and]
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  have ht := generator_hit hc hp hu hw
  rw [project_apply hc hp ht,← functional_val ht,ZMod.val_eq_zero]

def signPair (x : Pair) := (signBit x.1,signBit x.2)

def atInfinity (r : ℕ) (x : Pair) := realTest r (signBit x.1) (signBit x.2)

theorem infinity_add (r : ℕ) : AdditiveOnPairs (atInfinity r) := by
  intro x y hx hy
  simp only [atInfinity,realTest,Prod.fst_mul,Prod.snd_mul,sign_mul hx.1 hy.1,sign_mul hx.2 hy.2]
  split_ifs <;> abel

theorem real_columns : ∀ c ∈ examples, ∀ r ∈ [1,2,3], ∀ i : Fin (dim c),
    bits (dim c) r i = atInfinity r (basis c i) := by decide +kernel

theorem real_apply (hc : c ∈ examples) (v : Fin (dim c) → F) (h k : ℤ) :
    bits (dim c) (realRow h k) ⬝ᵥ v = atInfinity (realRow h k) (input c v) := by
  have hrow : realRow h k ∈ [1,2,3] := by unfold realRow; split_ifs <;> simp
  rw [eval_input hc v (infinity_add _)]
  exact congrArg (fun w => w ⬝ᵥ v) (funext (real_columns c hc _ hrow))

def direction (l : ℕ) : ℤ := if l < 4 then 1 else -1

theorem real_twist (hd : unitInput c d) :
    realRow (direction (actualLabel d)*c.H) (direction (actualLabel d)*c.K) =
      realRow (d*c.H) (d*c.K) := by
  unfold direction
  simp only [(signed_residue hd.1).1]
  split
  · rename_i h
    simp [realRow,mul_pos_iff_of_pos_left h,mul_lt_mul_iff_right₀ h]
  rename_i h
  have ht : d < 0 := lt_of_le_of_ne (not_lt.mp h) (unit_ne hd)
  rw [show d*c.H = -d * (-c.H) by ring,show d*c.K = -d * (-c.K) by ring]
  simp only [realRow,neg_one_mul,mul_pos_iff_of_pos_left (neg_pos.mpr ht),
    mul_lt_mul_iff_right₀ (neg_pos.mpr ht),gt_iff_lt]

def finiteCondition (p : ℕ) [Fact p.Prime] (c : Curve) (d : ℤ) (v : Fin (dim c) → F) :=
  localPair p (input c v) ∈ localImage p (d*c.H) (d*c.K)

def oldConditions (c : Curve) (d : ℤ) : Set (Fin (dim c) → F) :=
  {v | signPair (input c v) ∈ Set.range (realMap (d*c.H) (d*c.K)) ∧
       ∀ p ∈ 2 :: c.ps, ∀ [Fact p.Prime], finiteCondition p c d v}

theorem two_conditions (hc : c ∈ examples) (hd : unitInput c d) (v : Fin (dim c) → F) :
    equations c 2 (twoLayer (actualLabel d)) v ↔ finiteCondition 2 c d v := by
  rw [equations_iff hc List.mem_cons_self (two_layer_mem _),finiteCondition,actual_two hc hd]

theorem odd_conditions (hc : c ∈ examples) (hd : unitInput c d) (hp : p ∈ c.ps)
    (v : Fin (dim c) → F) :
    equations c p (oddLayer c p (word d c.ps)) v ↔ finiteCondition p c d v := by
  rw [equations_iff hc (List.mem_cons_of_mem 2 hp)
    (odd_layer_mem c p _ (hd.2 p hp).2.1),finiteCondition,actual_odd hc hd hp]

theorem old_iff (hc : c ∈ examples) (hd : unitInput c d) (v : Fin (dim c) → F) :
    v ∈ solutions c (actualLabel d) (word d c.ps) ↔ v ∈ oldConditions c d := by
  rw [solutions,rows_zero,rows,List.forall_mem_append,boundaryRows,oddRows]
  simp only [List.forall_mem_cons,List.forall_mem_map,List.forall_mem_flatMap]
  have hodd (p : ℕ) (hp : p ∈ c.ps) :
      (∀ w ∈ odd p (oddLayer c p (word d c.ps)*c.H) (oddLayer c p (word d c.ps)*c.K),
        bits (dim c) (project c p w) ⬝ᵥ v = 0) ↔
        ∀ [Fact p.Prime], finiteCondition p c d v := by
    let : Fact p.Prime := ⟨(hd.2 p hp).1⟩
    have ht := odd_conditions hc hd hp v
    rw [equations,generators,ite_eq_right (hd.2 p hp).2.1] at ht
    exact ⟨fun hm _ => ht.mp hm,fun hm => ht.mpr hm⟩
  change (bits (dim c)
    (realRow (direction (actualLabel d)*c.H) (direction (actualLabel d)*c.K)) ⬝ᵥ v = 0 ∧
    equations c 2 (twoLayer (actualLabel d)) v) ∧ _ ↔ _
  rw [real_twist hd,real_apply hc,two_conditions hc hd,and_assoc]
  simp only [oldConditions,Set.mem_ofPred_eq,signPair,real_iff (distinct_twist hc (unit_ne hd)),
    List.forall_mem_cons]
  refine and_congr Iff.rfl (and_congr ⟨fun hm _ => hm,fun hm => hm⟩ ?_)
  exact forall_congr' fun p => forall_congr' fun hp => hodd p hp

theorem kernel_iff (hc : c ∈ examples) (hd : unitInput c d) (v : Fin (dim c) → F) :
    v ∈ newKernel c d ↔ v ∈ oldConditions c d := by
  rw [newKernel_eq (List.mem_append.mpr (Or.inl hc)) hd,old_iff hc hd]

end TwistCompatibility.Elliptic.GlobalPlaces
