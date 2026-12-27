import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbMatrixAtlas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cyclic
variable {K : Type*} [Field K]

def token (a b : K) := FreeAbelianGroup.of (a,b)

/-- Presentation for elementary cyclic-symbol changes over a field containing μ₃. -/
def relations (K : Type*) [Field K] : Set (FreeAbelianGroup (K × K)) :=
  {z | ∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
    (z=token a (b*c)-(token a b+token a c) ∨ z=token a b + token b a ∨
      ∃ u v l, b=norm a u v l ∧ z=token a b)}

abbrev Word (K : Type*) [Field K] := FreeAbelianGroup (K × K) ⧸ AddSubgroup.closure (relations K)

def sym (a b : K) : Word K := QuotientAddGroup.mk' _ (token a b)

variable {a b c : K}

theorem mul (x : a ≠ 0) (y : b ≠ 0) (z : c ≠ 0) :
    sym a (b*c)=sym a b+sym a c := by
  unfold sym
  rw [← map_add,← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨a,b,c,x,y,z,.inl rfl⟩)

theorem flip (x : a ≠ 0) (y : b ≠ 0) : sym a b= -sym b a := by
  unfold sym
  rw [← add_eq_zero_iff_eq_neg,← map_add]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨a,b,1,x,y,one_ne_zero,.inr (.inl rfl)⟩)

theorem kill (x : a ≠ 0) (y : b ≠ 0) (u v l : K) (e : b=norm a u v l) : sym a b=0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure ⟨a,b,1,x,y,one_ne_zero,.inr (.inr ⟨u,v,l,e,rfl⟩)⟩)

theorem leftMul (x : a ≠ 0) (y : b ≠ 0) (z : c ≠ 0) :
    sym (a*b) c=sym a c+sym b c := by
  rw [flip (mul_ne_zero x y) z,mul z x y,flip x z,flip y z]; abel

theorem cube (x : a ≠ 0) (y : b ≠ 0) : sym a (b^3)=0 :=
  kill x (pow_ne_zero 3 y) b 0 0 (by simp [norm])

theorem period (x : a ≠ 0) (y : b ≠ 0) : 3 • sym a b=0 := by
  have e := cube x y
  rw [pow_succ,mul x (pow_ne_zero 2 y) y,sq,mul x y y] at e
  rw [show 3=(2:ℕ)+1 by decide,add_smul,one_smul,two_smul,e]

theorem diagonal (x : a ≠ 0) : sym a a=0 := kill x x 0 1 0 (by simp [norm])

theorem div (x : a ≠ 0) (y : b ≠ 0) (z : c ≠ 0) : sym a (b/c)=sym a b-sym a c := by
  rw [eq_sub_iff_add_eq,← mul x (div_ne_zero y z) z,div_mul_cancel₀ _ z]

theorem rescale (x : a ≠ 0) (y : b ≠ 0) (z : c ≠ 0) : sym a (b*c^3)=sym a b := by
  rw [mul x y (pow_ne_zero 3 z),cube x z,add_zero]

theorem stein {f g t : K} (nf : f ≠ 0) (ng : g ≠ 0) (nt : t ≠ 0) (nc : c ≠ 0)
    (e : g=c+t*f) : sym f g=sym f c-sym (t/c) (g/c) := by
  have y := div_ne_zero nt nc
  have z := div_ne_zero ng nc
  have h := kill (mul_ne_zero y nf) z 1 1 0 (by simp [norm,e]; field_simp)
  rw [leftMul y nf z,div nf ng nc] at h
  rw [← sub_eq_zero]
  convert h using 1; abel

theorem transfer {f g u v t X Y : K} (hf : f ≠ 0) (hu : u ≠ 0) (hg : g ≠ 0)
    (hv : v ≠ 0) (nt : t ≠ 0) (nc : c ≠ 0) (e : g=c+t*f) (e' : v=c+t*u)
    (p : f*u=X^3) (q : g*v=Y^3) : sym f g + sym u v=sym c t := by
  have nx : X ≠ 0 := fun h => mul_ne_zero hf hu (by rw [p,h]; simp)
  have ny : Y ≠ 0 := fun h => mul_ne_zero hg hv (by rw [q,h]; simp)
  have n := div_ne_zero nt nc
  have a : sym f c + sym u c=0 := by
    rw [← leftMul hf hu nc,p,flip (pow_ne_zero 3 nx) nc,cube nc nx,neg_zero]
  have b : sym (t/c) g+sym (t/c) v=0 := by rw [← mul n hg hv,q,cube n ny]
  have d : sym (t/c) c=sym t c := by rw [flip n nc,div nc nt nc,diagonal nc,sub_zero,flip nt nc]
  rw [stein hf hg nt nc e,stein hu hv nt nc e',div n hg nc,div n hv nc,d,flip nc nt]
  have k := period nt nc
  rw [show 3=(2:ℕ)+1 by decide,add_smul,one_smul,two_smul] at k
  calc
    _ = (sym f c+sym u c)-(sym (t/c) g+sym (t/c) v)+
        (sym t c+sym t c+sym t c)-sym t c := by abel
    _ = _ := by rw [a,b,k]; abel
end Cyclic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
