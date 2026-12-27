import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers

namespace Eisen
abbrev Four := QuadraticAlgebra (ZMod 2) (-1) (-1)

instance no_root : Fact (∀ r : ZMod 2, r^2 ≠ -1 + -1*r) := ⟨by decide⟩

instance char_four : CharP Four 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by apply QuadraticAlgebra.ext <;> decide)

def reduce : E →+* Four := evalRoot QuadraticAlgebra.omega (by
  apply QuadraticAlgebra.ext <;> decide)

lemma reduce_w : reduce w ≠ 1 := by
  rw [reduce,eval_root]
  intro h
  exact zero_ne_one ((show (1:ZMod 2) = 0 from congrArg QuadraticAlgebra.im h).symm)

lemma reduce_cube (z : Four) (hz : z ≠ 0) : z^3=1 := by
  rcases z with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;>
    first | apply QuadraticAlgebra.ext <;> decide | exact (hz rfl).elim

lemma cast_odd {x : ℤ} (h : ¬(2:ℤ) ∣ x) : (x:Four) = 1 := by
  have e : (2:ℤ) ∣ x-1 := by omega
  obtain ⟨n,hn⟩ := e
  have hc := congrArg (fun i : ℤ => (i:Four)) hn
  have h2 : (2:Four) = 0 := by simpa using (CharP.cast_eq_zero Four 2)
  simpa [h2,sub_eq_zero] using hc

def rad (L : List ℕ) := L.prod*2^(L.length%3)

def Law (L : List ℕ) (z : E) : Prop :=
  Clean L z → reduce z ≠ 0 →
    ∃ a : E, Trace L z a ∧ reduce a = reduce z ^ (L.length%3)

variable {L : List ℕ} {x y : E}

lemma law_mul (hx : Law L x) (hy : Law L y) : Law L (x*y) := by
  intro c n
  rw [map_mul] at n
  have cc (q) (hq : q ∈ L) (ρ : E →+* ZMod q) :
      ρ (twist x) ≠ 0 ∧ ρ (twist y) ≠ 0 := by
    have e := c q hq ρ
    rw [twist_mul,map_mul] at e
    exact ⟨left_ne_zero_of_mul e,right_ne_zero_of_mul e⟩
  obtain ⟨a,e,he⟩ := hx (fun q hq ρ => (cc q hq ρ).1) (left_ne_zero_of_mul n)
  obtain ⟨b,f,hf⟩ := hy (fun q hq ρ => (cc q hq ρ).2) (right_ne_zero_of_mul n)
  exact ⟨a*b,trace_mul e f,by rw [map_mul,he,hf,map_mul,mul_pow]⟩

lemma law_power (h : Cubic.Places L) {a : E} (ha : a^3=1)
    (ht : ∃ t : E, twist x = a*t^3) (he : reduce a = reduce x) : Law L x := by
  intro c n
  refine ⟨_,trace_root h c ha ht,?_⟩
  rw [map_pow,he,← pow_mod_orderOf (reduce x) L.length]
  by_cases h1 : reduce x = 1
  · simp [h1]
  rw [orderOf_eq_prime (reduce_cube _ n) h1]

lemma law_rat (h : Cubic.Places L) (n : ℕ) : Law L (n:E) := by
  intro c ne
  rw [map_natCast] at ne
  have hodd : ¬(2:ℤ) ∣ (n:ℤ) := by
    exact_mod_cast (mt (CharP.cast_eq_zero_iff Four 2 n).mpr ne)
  have red : reduce (n:E) = 1 := by simpa using cast_odd hodd
  exact law_power h (one_pow 3) ⟨n,by
    rw [twist,QuadraticAlgebra.norm_natCast,Int.cast_pow,Int.cast_natCast,one_mul]; ring⟩
    (by rw [map_one,red]) c (by rw [map_natCast]; exact ne)

lemma law_cube (h : Cubic.Places L) (z : E) : Law L (z^3) := by
  intro c ne
  have r : reduce z ≠ 0 := by intro e; simp [e] at ne
  exact law_power h (one_pow 3) ⟨twist z,by
    rw [twist,map_pow,Int.cast_pow,one_mul,twist,mul_pow]⟩
    (by rw [map_one,map_pow,reduce_cube _ r]) c ne

lemma law_jacobi {p : ℕ} [hp : Fact p.Prime] (hp3 : p%3 = 1)
    (hc : IsCubeAt (rad L) p) (h : Cubic.Places L)
    (χ : MulChar (ZMod p) E) (hn : χ ≠ 1) (h3 : χ ^ 3 = 1) :
    Law L (jacobiSum χ χ) := by
  intro c _
  have h2 : p ≠ 2 := by omega
  have hm : (L.prod:ZMod p) ≠ 0 := by
    intro eh
    have hd := Cubic.prime_mem hp.out h ((ZMod.natCast_eq_zero_iff _ _).mp eh)
    obtain ⟨ρ,_⟩ := residue (normJacobi hn h3)
    have he := c p hd ρ
    simp [twist,normJacobi hn h3] at he
  obtain ⟨t,ht⟩ := hc
  have ht0 : t ≠ 0 := by
    intro e
    have h2' : (2:ZMod p) ≠ 0 := by
      simpa using (CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two h2)
    have nz := mul_ne_zero hm (pow_ne_zero (L.length%3) h2')
    exact nz (by simpa only [e,zero_pow (by decide : 3 ≠ 0),rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ht.symm)
  have ex : χ (L.prod:ZMod p)*χ 2^(L.length%3) = 1 := by
    have v := congrArg χ ht
    simp only [rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow] at v
    rw [← MulChar.pow_apply' _ (by decide : 3 ≠ 0),h3,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ht0)] at v
    exact v.symm
  have eq : χ (L.prod:ZMod p) ^ 2 = χ 2 ^ (L.length%3) := by
    calc
      _ = χ (L.prod:ZMod p)^2 * (χ L.prod * χ 2^(L.length%3)) := by rw [ex,mul_one]
      _ = _ := by
        rw [← mul_assoc,← pow_succ,← MulChar.pow_apply' _ (by decide : 3 ≠ 0),h3,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr hm),one_mul]
  exact ⟨_,trace_jacobi hp3 h hn h3 c,by rw [eq,map_pow,atTwo hn h3 h2 reduce reduce_w]⟩

theorem product_formula (h : Cubic.Places L) (hz : x ≠ 0) (bal : Balanced (rad L) x) :
    Law L x := by
  refine factor_induction (Law L) (fun _ _ => law_mul) ?_ ?_ ?_ ?_
    (fun p _ => law_rat h p) (law_cube h) (fun _ _ hp hc => law_jacobi hp hc h) hz bal
  · simpa using law_rat h 1
  · simpa [show (-1 : E)^3 = -1 by ring] using law_cube h (-1)
  · exact law_power h w_cube ⟨1,by apply QuadraticAlgebra.ext <;> decide⟩ rfl
  · refine law_power h (a := w^2) (by rw [← pow_mul,mul_comm,pow_mul,w_cube,one_pow])
      ⟨-(1-w),by apply QuadraticAlgebra.ext <;> decide⟩ ?_
    rw [map_pow,map_sub,map_one,reduce,eval_root]
    apply QuadraticAlgebra.ext <;> decide
end Eisen

end OddOrderTranscendentalBrauerAndEnriquesTowers
