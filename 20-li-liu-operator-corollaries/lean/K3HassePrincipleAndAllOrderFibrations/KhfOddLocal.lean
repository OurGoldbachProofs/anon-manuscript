import K3HassePrincipleAndAllOrderFibrations.KhfLocalConic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic
open PadicInt
variable {K : Type*} [Field K] {a b c d e f : K}

def Rank (a b c d e f : K) := Small a b c d e f →
  IsSquare a ∧ IsSquare b ∧ IsSquare c ∧ Base a b c

theorem Rank.flip (h : Rank a b c d e f) : Rank b a c d f e := by
  rintro ⟨u,v,w,l,m,n⟩
  rw [mul_comm b a] at u
  rw [mul_comm f e] at n
  obtain ⟨i,j,k,t⟩ := h ⟨u,w,v,m,l,n⟩
  exact ⟨j,i,k,fun q => t ⟨q.2.1,q.1,q.2.2⟩⟩

theorem Rank.rotate (h : Rank a b c d e f) : Rank b c a f d e := by
  rintro ⟨u,v,w,l,m,n⟩
  rw [mul_comm b a] at v
  rw [mul_comm c a] at w
  rw [mul_comm f d] at l
  rw [mul_comm f e] at m
  obtain ⟨i,j,k,t⟩ := h ⟨v,w,u,n,l,m⟩
  exact ⟨j,k,i,fun q => t ⟨q.2.2,q.1,q.2.1⟩⟩

theorem secondary (ha : a ≠ 0) (s : IsSquare a) (q : d^2-a*c=0) : IsSquare c := by
  obtain ⟨u,hu⟩ := s
  refine ⟨d/u,?_⟩
  rw [← sq,div_pow,sq u,← hu,sub_eq_zero.mp q,mul_div_cancel_left₀ _ ha]

theorem rankLocal {x y z : K} (b : Base x y z) (n : (2:K) ≠ 0) :
    Rank (qa x y z) (qb x y z) (qc x y z) (qd x y z) (qe x y z) (qf x y z) := by
  intro h
  have sa : IsSquare (qa x y z) := ⟨_,(rankDrop b h).trans (sq _)⟩
  have sb : IsSquare (qb x y z) := ⟨_,(rankDropB b h).trans (sq _)⟩
  have u : ¬ (qa x y z=0 ∧ qb x y z=0) := by
    rintro ⟨v,w⟩
    obtain ⟨i,j,k,_⟩ := h
    simp only [v,w,zero_mul,sub_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at i j k
    have ux := certVx x y z
    have uy := certVy x y z
    have uz := certVz x y z
    simp only [v,w,i,j,k,mul_zero,add_zero,mul_eq_zero,n,false_or,
      pow_eq_zero_iff (by decide : 4 ≠ 0)] at ux uy uz
    exact b ⟨ux,uy,uz⟩
  refine ⟨sa,sb,?_,fun q => u ⟨q.1,q.2.1⟩⟩
  by_cases ha : qa x y z=0
  · exact secondary (fun v => u ⟨ha,v⟩) sb h.2.2.1
  exact secondary ha sa h.2.1

section
variable {p : ℕ} [Fact p.Prime] {a b c d e f w : ℤ_[p]}

theorem collapse (hp : p ≠ 2) (eq : w^2=disc a b c d e f)
    (h : Rank (toZMod a) (toZMod b) (toZMod c) (toZMod d) (toZMod e) (toZMod f))
    (bad : ¬Iso a (d^2-a*b)) : toZMod a=0 ∧ toZMod d=0 ∧ toZMod e=0 := by
  have u : toZMod (d^2-a*b)=0 := by
    by_contra g
    exact bad (minorIso hp g)
  have v : toZMod (e^2-a*c)=0 := by
    by_contra g
    have nz : e^2-a*c ≠ 0 := fun q => g (by rw [q,map_zero])
    exact bad ((minorIso hp g).transfer nz (jacobi eq))
  rw [map_sub,map_pow,map_mul] at u v
  have z : toZMod a=0 := by
    by_contra ha
    have r := congrArg toZMod eq
    simp only [disc,map_pow,map_add,map_sub,map_mul,map_ofNat] at r
    apply bad
    apply liftIso hp ha
    by_contra ns
    exact ns (h (residual (a:=toZMod a) (b:=toZMod b) (c:=toZMod c)
      (f:=toZMod f) r ha u v ns)).1
  exact ⟨z,by simpa [z] using u,by simpa [z] using v⟩

theorem oddIso (hp : p ≠ 2) (eq : w^2=disc a b c d e f)
    (h : Rank (toZMod a) (toZMod b) (toZMod c) (toZMod d) (toZMod e) (toZMod f)) :
    Iso a (d^2-a*b) := by
  by_contra bad
  have nb : b ≠ 0 := by
    intro t
    exact bad (Iso.symm (squareIso ⟨d,by rw [t]; ring⟩))
  obtain ⟨i,j,k⟩ := collapse hp eq h bad
  have q : w^2=disc b a c d f e := by rw [eq]; unfold disc; ring
  obtain ⟨l,_,m⟩ := collapse hp q h.flip (fun g => bad
    (turnIso nb (by rw [mul_comm a b]; exact g)))
  obtain ⟨_,_,s,n⟩ := h (by simp [Small,i,j,k,l,m])
  have u : toZMod c ≠ 0 := fun t => n ⟨i,l,t⟩
  have nc : c ≠ 0 := fun t => u (by rw [t,map_zero])
  obtain ⟨r,hr⟩ := Surface.root_unit hp u s
  by_cases he : e^2-a*c=0
  · have nr : r ≠ 0 := by rintro rfl; exact nc (by simpa using hr.symm)
    exact bad ⟨e,r,0,by rw [hr,sub_eq_zero.mp he];ring,.inl nr⟩
  exact bad ((minIso nc ⟨r,by rw [← sq,hr]⟩).transfer he (jacobi eq))

theorem six (hp : p ≠ 2) (eq : w^2=disc a b c d e f)
    (h : Rank (toZMod a) (toZMod b) (toZMod c) (toZMod d) (toZMod e) (toZMod f)) :
    Iso a (d^2-a*b) ∧ Iso b (d^2-a*b) ∧ Iso a (e^2-a*c) ∧ Iso c (e^2-a*c) ∧
    Iso b (f^2-b*c) ∧ Iso c (f^2-b*c) := by
  have get {i j k u v t : ℤ_[p]} (q : w^2=disc i j k u v t)
      (g : Rank (toZMod i) (toZMod j) (toZMod k) (toZMod u) (toZMod v) (toZMod t)) :
      Iso i (u^2-i*j) ∧ Iso j (u^2-i*j) := by
    refine ⟨oddIso hp q g,?_⟩
    rw [mul_comm i j]
    exact oddIso hp (w:=w) (by rw [q]; unfold disc; ring) g.flip
  have u := get eq h
  have v := get (i:=c) (j:=a) (k:=b) (u:=e) (v:=f) (t:=d)
    (by rw [eq]; unfold disc; ring) h.rotate.rotate
  rw [mul_comm c a] at v
  exact ⟨u.1,u.2,v.2,v.1,get (by rw [eq];unfold disc;ring) h.rotate⟩

theorem oddLocal (hp : p ≠ 2) {x y z : ℤ_[p]}
    (b : Base (toZMod x) (toZMod y) (toZMod z)) (eq : w^2=form x y z) :
    Iso (qa x y z) (ab x y z) ∧ Iso (qb x y z) (ab x y z) ∧
    Iso (qa x y z) (ac x y z) ∧ Iso (qc x y z) (ac x y z) ∧
    Iso (qb x y z) (bc x y z) ∧ Iso (qc x y z) (bc x y z) := by
  rw [determinant] at eq
  rw [minor_ab,minor_ac,minor_bc]
  apply six hp eq
  have n : (2:ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero p 2 hp
  simpa only [qa,qb,qc,qd,qe,qf,map_add,map_pow,map_neg,map_mul,map_ofNat,map_one]
    using rankLocal b n
end
end Sextic

end K3HassePrincipleAndAllOrderFibrations
