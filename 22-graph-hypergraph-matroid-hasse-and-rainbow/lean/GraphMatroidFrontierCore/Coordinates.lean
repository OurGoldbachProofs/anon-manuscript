import GraphMatroidFrontierCore.CubeGroup

namespace GraphMatroidFrontier
open Function
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def spill {n : ℕ} (a b : ZMod n) : ZMod n := ↑((a.val + b.val) / n)
def factor {n : ℕ} (u v : ZMod n) : Twist (ZMod n) := fun a b =>
  a.1*b.2 + u*spill a.1 b.1 + v*spill a.2 b.2

variable {G : Type*} [Group G]
noncomputable def Total (G : Type*) [Group G] : ℕ :=
  Nat.card {f : G → G // Injective f ∧ Injective fun x => x * f x}

namespace PairData
variable (D : PairData p G)

def word {p : ℕ} (D : PairData p G) (x : Point (ZMod p)) :=
  D.y^x.1.2.val * D.x^x.1.1.val * D.Z x.2

theorem wrapped {a : G} {u : K} (h : a^p = D.Z u) (i j : K) :
    a^i.val * a^j.val = a^(i+j).val * D.Z (u * spill i j) := by
  rw [← pow_add,ZMod.val_add]
  have he : D.Z (u*spill i j) = (a^p)^((i.val+j.val)/p) := by
    have hpow (n : ℕ) : D.Z (u * n) = (a^p)^n := by
      induction n with
      | zero => simp [Z]
      | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,D.za,ih,pow_succ,h]
    exact hpow _
  rw [he,← pow_mul,← pow_add,Nat.mod_add_div]

theorem swapPair (a b : K) :
    D.x^a.val * D.y^b.val = D.y^b.val * D.x^a.val * D.Z (a*b) := by
  unfold Z
  rw [ZMod.val_mul,D.zmodPower,D.pass]

theorem wordInj : Injective D.word := by
  have hx (a : Point K) :
      D.x * D.word a = D.word a * D.x * D.Z a.1.2 := by
    have e : D.x * D.y^a.1.2.val = D.y^a.1.2.val * D.x * D.Z a.1.2 := by
      simpa [Z] using D.pass 1 a.1.2.val
    unfold word
    rw [← mul_assoc,← mul_assoc,e,(D.zc _ _).right_comm,
      (D.zc _ _).right_comm (D.y^_ * D.x * _),
      (Commute.self_pow D.x _).right_comm,(D.zc _ D.x).right_comm]
  have hy (a : Point K) :
      D.word a * D.y = D.y * D.word a * D.Z a.1.1 := by
    have e : D.x^a.1.1.val * D.y = D.y * D.x^a.1.1.val * D.Z a.1.1 := by
      simpa [Z] using D.pass a.1.1.val 1
    unfold word
    rw [(D.zc _ D.y).right_comm,mul_assoc (D.y^_) (D.x^_),e,
      ← mul_assoc, (D.zc _ _).right_comm,← mul_assoc,
      (Commute.self_pow D.y _).symm.eq]
    simp only [mul_assoc]
  intro a b e
  have ea := hx a
  have eb := hy a
  rw [e,hx b] at ea
  rw [e,hy b] at eb
  have h₁ := D.zi (mul_left_cancel eb)
  have h₂ := D.zi (mul_left_cancel ea)
  unfold word at e
  rw [h₁,h₂] at e
  exact Prod.ext (Prod.ext h₁.symm h₂.symm) (D.zi (mul_left_cancel e))

theorem wordMul {u v : K} (hx : D.x^p = D.Z u) (hy : D.y^p = D.Z v)
    (a b : Point K) : D.word a * D.word b = D.word (op (factor u v) a b) := by
  have e (i j k l : K) :
      D.y^i.val * D.x^j.val * (D.y^k.val * D.x^l.val) =
      D.y^(i+k).val * D.x^(j+l).val * D.Z (j*k + u*spill j l + v*spill i k) := by
    rw [← mul_assoc,mul_assoc (D.y^_) (D.x^_),D.swapPair,← mul_assoc,← mul_assoc,
      (D.zc _ _).right_comm,mul_assoc (D.y^_ * D.y^_),D.wrapped hx,D.wrapped hy,
      (D.zc _ _).right_comm, (D.zc _ _).right_comm, D.za,D.za]
    simp only [mul_assoc]
    rw [(D.zc (u*spill j l) (D.Z (j*k))).left_comm]
  unfold word
  rw [← mul_assoc, (D.zc _ _).right_comm,e]
  simp only [op,factor,Prod.fst_add,Prod.snd_add,mul_assoc,← D.za]
  congr 3
  ring

end PairData

theorem byCoords (n : Nat.card G = p^3) [Finite G] (D : PairData p G)
    {u v : K} (hx : D.x^p = D.Z u) (hy : D.y^p = D.Z v) :
    Total G = Nat.card (MapSet (factor u v)) := by
  let a := Equiv.ofBijective D.word
    (D.wordInj.bijective_of_nat_card_le (by rw [n]; simp [Point,V]; ring_nf; exact le_rfl))
  have hop : ∀ x y, a (op (factor u v) x y) = a x * a y :=
    fun x y => (D.wordMul hx hy x y).symm
  let h : (Point K → Point K) ≃ (G → G) := Equiv.arrowCongr a a
  symm
  apply Nat.card_congr
  refine h.subtypeEquiv fun f => ?_
  change _ ↔ Injective (fun x => a (f (a.symm x))) ∧ Injective (fun x => x*a (f (a.symm x)))
  have he : (fun x => x*a (f (a.symm x))) =
      a ∘ (fun x => op (factor u v) x (f x)) ∘ a.symm := by
    funext x
    simp [hop]
  rw [he]
  have hi (q : Point K → Point K) : Injective q ↔ Injective (a ∘ q ∘ a.symm) := by
    refine ⟨fun hi => a.injective.comp (hi.comp a.symm.injective),fun hi x y he => ?_⟩
    apply a.injective
    apply hi
    simp [he]
  exact and_congr (hi f) (hi _)

end GraphMatroidFrontier
