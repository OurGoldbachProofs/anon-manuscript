import GraphMatroidApexCore.Free

namespace GraphMatroidApex
open Function Subgroup MulAction
noncomputable section
variable {G Q A : Type*} [Group G] [Group Q] {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

variable [Finite G]
theorem pairCenter (n : Nat.card G = p^4) (nz : Nat.card (center G) = p)
    {x y : G} (ne : x*y ≠ y*x) (t : G) (hx : Commute x t) (hy : Commute y t) :
    t ∈ center G := by
  by_contra ht
  let H := centralizer ({t} : Set G)
  have hne : H ≠ ⊤ := by
    intro hh
    exact ht (mem_center_iff.mpr fun u => mem_centralizer_singleton_iff.mp
      (show u ∈ H by rw [hh]; trivial))
  have nt : ¬IsMulCommutative H := by
    intro a
    exact ne (congrArg Subtype.val (a.is_comm.comm (⟨x,mem_centralizer_singleton_iff.mpr hx⟩ : H)
      ⟨y,mem_centralizer_singleton_iff.mpr hy⟩))
  obtain ⟨k,hk,m⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (H.card_subgroup_dvd_card.trans (dvd_of_eq n))
  have k4 : k ≠ 4 := fun e => hne (H.eq_top_of_card_eq (by rw [m,e,n]))
  have k0 : k ≠ 0 := by
    intro e
    have := isCyclic_of_card_dvd_prime (α:=H) (p:=p) (by rw [m,e,pow_zero]; exact one_dvd _)
    exact nt (IsCyclic.isMulCommutative)
  obtain ⟨j,l,hj,hl,r,d,_⟩ := centerBounds m (by omega) nt
  rw [show j=1 by omega,pow_one] at d
  let g : center G → center H := fun u =>
    ⟨⟨u.val,mem_centralizer_singleton_iff.mpr (show Commute t u.val from
      mem_center_iff.mp u.property t).symm⟩,mem_center_iff.mpr fun z =>
        Subtype.ext (mem_center_iff.mp u.property z.val)⟩
  have hi : Injective g := fun _ _ e => Subtype.ext (congrArg (fun u => u.val.val) e)
  have z : (⟨t,mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩ : H) ∈ center H :=
    mem_center_iff.mpr fun v => Subtype.ext (mem_centralizer_singleton_iff.mp v.property)
  obtain ⟨u,hu⟩ := (hi.bijective_of_nat_card_le (by rw [d,nz])).surjective ⟨_,z⟩
  have he : u.val = t := congrArg (fun v => v.val.val) hu
  exact ht (he ▸ u.property)

theorem classTwo (n : Nat.card G = p^4) (nc : ¬IsMulCommutative G)
    (hc : ∀ x y : G, x*y/(y*x) ∈ center G) : Nat.card (center G) = p^2 := by
  obtain ⟨j,k,hj,hk,r,d,b⟩ := centerBounds n (by decide) nc
  by_cases e : j = 2
  · rw [d,e]
  rw [show j = 1 by omega,pow_one] at d
  obtain ⟨x,y,ne⟩ : ∃ x y : G, x*y ≠ y*x := by
    by_contra! h
    exact nc ⟨⟨h⟩⟩
  choose g hg using (QuotientGroup.mk'_surjective (center G))
  let v (t u : G) : center G := ⟨_,hc u t⟩
  have eq (t u w : G) (h : v t u = v t w) : Commute t (u⁻¹*w) := by
    have a : u*t/u = w*t/w := by
      have he : u*t/(t*u) = w*t/(t*w) := congrArg Subtype.val h
      simp only [div_eq_mul_inv,mul_inv_rev,← mul_assoc] at he
      simp only [div_eq_mul_inv]
      exact mul_right_cancel he
    change _ * _ = _ * _
    calc
      _ = u⁻¹*(u*t/u)*w := by simp [div_eq_mul_inv,mul_assoc]
      _ = _ := by rw [a]; simp [div_eq_mul_inv,mul_assoc]
  let f : (G ⧸ center G) → center G × center G := fun i => (v x (g i),v y (g i))
  have hi : Injective f := by
    intro u w h
    have a := pairCenter n d ne _ (eq x _ _ (congrArg Prod.fst h)) (eq y _ _ (congrArg Prod.snd h))
    exact (hg u).symm.trans ((QuotientGroup.eq.mpr a).trans (hg w))
  have h := Nat.card_le_card_of_injective f hi
  rw [b,Nat.card_prod,d,← sq] at h
  exact ((Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (show 2 < k by omega)).not_ge h).elim

theorem cyclicRep (a : G) {x : G} (hx : x ∈ zpowers a) : ∃ n : ℕ, a^n = x := by
  let g (i : Fin (orderOf a)) : zpowers a := ⟨a^i.val,pow_mem (mem_zpowers a) _⟩
  have hi : Injective g := by
    intro i j he
    have h := pow_inj_mod.mp (show a^i.val = a^j.val from congrArg Subtype.val he)
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at h
    exact Fin.ext h
  obtain ⟨i,he⟩ := (hi.bijective_of_nat_card_le (by simp [Nat.card_zpowers])).surjective ⟨x,hx⟩
  exact ⟨i.val,congrArg Subtype.val he⟩

theorem zline (z : G) (hz : orderOf z = p) (central : z ∈ center G)
    [(zpowers z).Normal] :
    ∃ C : Cover p G (G ⧸ zpowers z), C.π = QuotientGroup.mk' (zpowers z) := by
  let a (u : K) := z ^ u.val
  have add (i j : K) : a (i+j) = a i*a j := by
    simp only [a,ZMod.val_add,← pow_add]
    have h := pow_mod_orderOf z (i.val+j.val)
    rwa [hz] at h
  have inj : Injective a := by
    intro u v e
    have t := pow_inj_mod.mp e
    rw [hz,Nat.mod_eq_of_lt u.val_lt,Nat.mod_eq_of_lt v.val_lt] at t
    exact ZMod.val_injective _ t
  let q := QuotientGroup.mk' (zpowers z)
  refine ⟨⟨q,QuotientGroup.mk'_surjective _,a,add,by simp [a],inj,
    fun i x => (show Commute x z from mem_center_iff.mp central x).symm.pow_left _,
    fun i => (QuotientGroup.eq_one_iff _).mpr (pow_mem (mem_zpowers z) _),?_⟩,rfl⟩
  intro x y e
  obtain ⟨n,hn⟩ := cyclicRep z (QuotientGroup.eq_iff_div_mem.mp e.symm)
  refine ⟨n,?_⟩
  simp only [a,ZMod.val_natCast]
  have ht := pow_mod_orderOf z n
  rw [hz] at ht
  rw [ht,hn,div_mul_cancel]

end
end GraphMatroidApex
