module
public import CubicTwistsAndSumOfTwoCubes.CtcBlocks
public import CubicTwistsAndSumOfTwoCubes.CtcProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open Finset AddCommGroup Filter

lemma square_cubeFree {n : ℕ} (h : Squarefree n) : CubeFree n :=
  ⟨Nat.pos_of_ne_zero h.ne_zero,fun p _ =>
    lt_of_le_of_lt ((Nat.squarefree_iff_factorization_le_one h.ne_zero).mp h p) (by decide)⟩

theorem exact_density (D : StrongBSD) {δ : ℝ} (h : SignStatistics δ) :
    0 < δ/2 ∧ Tendsto (freq (fun n => negative n ∧ SumCubes n)) atTop (nhds (δ/2)) := by
  have e : (fun n => negative n ∧ SumCubes n) = negative := by
    funext n
    exact propext (and_iff_left_of_imp (fun h => (cube_for_negative_sign D h.1.1 h.2).2.2))
  rw [e]
  refine ⟨half_pos h.positive, ?_⟩
  have ht := ((h.total.sub h.balance).div_const 2)
  simp only [sub_zero] at ht
  convert ht using 1
  funext N
  ring

lemma central_window {S T : Finset ℕ} {t r : ℕ}
    (W : ArtinWindow S T t r) (L : ℕ) (B : Form (Space t r)) (hb : Alternates B) :
    ∃ q : ℕ, L < q ∧ q ≤ W.upper L ∧ Admissible S T q ∧ W.tag q = B := by
  classical
  let G := (Ioc L (W.upper L)).filter (fun q => Admissible S T q ∧ W.tag q = B)
  have hg : ∀ q, q ∈ G ↔ L < q ∧ q ≤ W.upper L ∧ Admissible S T q ∧ W.tag q = B := by
    simp [G,and_assoc]
  have h := W.estimate L B hb G hg
  have hm := W.margin L
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < G.card by omega)
  exact ⟨q,(hg _).mp hq⟩

def Realized (D : StrongBSD) (k t r n : ℕ) : Prop :=
  Squarefree n ∧ CubeFree n ∧ n.primeFactors.card = k ∧ n%9 = 8^(2*t+r)*2%9 ∧
  sign n = (-1:ℤ)^r ∧ D.rank n = r ∧ (r = 1 → SumCubes n) ∧
  (∃ d : DescentData3 (Space t r) (D.Sha n) (D.rank n),
    Nat.card (Space t r) = 3^(2*t+r) ∧ Nat.card d.ct.ker = 3^r ∧
    d.kummer.ker = d.ct.ker) ∧
  Nonempty (↥(primaryComponent (D.Sha n) 3) ≃+ Vector3 (2*t))

lemma tag_to_block {S T : Finset ℕ} {t r : ℕ} {D : StrongBSD}
    {W : ArtinWindow S T t r} (C : Comparison D W) (L : ℕ) :
    ∃ q : ℕ, L < q ∧ q ≤ W.upper L ∧ ∃ h : Admissible S T q,
      (C.descent q h).ct = block t r := by
  have ha : Alternates (block t r - C.fixedPart) := by
    intro v
    rw [AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,block_alternating,C.alternating v,sub_zero]
  obtain ⟨q,hl,hu,h,e⟩ := central_window W L _ ha
  exact ⟨q,hl,hu,h,by rw [C.change,e,add_sub_cancel]⟩

theorem finite_window {S T : Finset ℕ} {t r : ℕ} {D : StrongBSD}
    {W : ArtinWindow S T t r} (C : Comparison D W)
    (hr : r ≤ 1) (hs : S.card = 2*t+r) (h : Compatible S T) (L : ℕ) :
    ∃ q : ℕ, L < q ∧ q ≤ W.upper L ∧ Admissible S T q ∧
      Realized D (2*t+r+T.card+1) t r (param S T q) := by
  obtain ⟨q,hl,hu,hq,e⟩ := tag_to_block C L
  obtain ⟨sf,hf,_⟩ := product_data h hq
  have cf := square_cubeFree sf
  have he : sign (param S T q) = (-1:ℤ)^r := by
    rw [product_sign h hq,hs,pow_add,pow_mul]
    norm_num
  obtain ⟨hR,hk,hA⟩ := block_conclusion (C.descent q hq) e hr ((bsd_parity D cf).trans he)
  refine ⟨q,hl,hu,hq,sf,cf,?_,?_,he,hR,?_,⟨C.descent q hq,space_card _ _,
    by rw [e,radical_card],hk⟩,hA⟩
  · rw [hf,card_insert_of_notMem hq.2.2.1,card_union_of_disjoint h.1,hs]
  · rw [product_residue h hq,hs]
  · intro hr'
    exact (cube_for_negative_sign D cf (by rw [he,hr',pow_one])).2.2

theorem all_k (D : StrongBSD) (W : DedekindWindow) (k t r : ℕ)
    (hr : r ≤ 1) (hk : 2*t+r+1 ≤ k)
    (supply : ∀ S T : Finset ℕ, S.card = 2*t+r → T.card = k-(2*t+r+1) →
      Compatible S T → ∃ A : ArtinWindow S T t r, Nonempty (Comparison D A)) :
    ∃ S T : Finset ℕ, ∃ A : ArtinWindow S T t r, Compatible S T ∧
      ∀ L : ℕ, ∃ q : ℕ, L < q ∧ q ≤ A.upper L ∧ Admissible S T q ∧
        L < param S T q ∧ Realized D k t r (param S T q) := by
  obtain ⟨S,hs,hp⟩ := inert_seeds W (2*t+r)
  obtain ⟨T,ht,h⟩ := pad_seeds W hp (k-(2*t+r+1))
  obtain ⟨A,⟨C⟩⟩ := supply S T hs ht h
  refine ⟨S,T,A,h,fun L => ?_⟩
  obtain ⟨q,hl,hu,hq,he⟩ := finite_window C hr hs h L
  rw [show 2*t+r+T.card+1 = k by omega] at he
  exact ⟨q,hl,hu,hq,lt_of_lt_of_le hl (product_data h hq).2.2,he⟩

end CubicTwistsAndSumOfTwoCubes
