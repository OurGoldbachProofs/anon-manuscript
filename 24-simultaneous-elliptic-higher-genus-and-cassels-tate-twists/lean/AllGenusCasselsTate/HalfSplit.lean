import AllGenusCasselsTate.Extension
import AllGenusCasselsTate.Kummer
import AllGenusCasselsTate.Weil
import AllGenusCasselsTate.ShortWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusCasselsTate

open Central Finset Window
open Real (log)

namespace Central
variable {n : ℕ} {G : Type} [Group G] [Fintype G] {π : G → Input n}
    {γ : G → F} {B : LinearMap.BilinForm F (Input n)}

theorem exact_criterion (d : Data B π γ) (u : Input n) :
    (∃ x, B x x ≠ 0) ↔ ∀ z, (fiber π γ u z).card * 2 =
      (univ.filter fun a => π a = u).card := by
  constructor
  · rintro ⟨x,h⟩
    exact balance d x h u
  intro h
  by_contra! halt
  obtain ⟨a,ha⟩ := d.onto u
  have pos : 0 < (univ.filter fun b => π b = u).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  rw [← h (γ a + 1)] at pos
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_mul_pos_right pos)
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hb).2
  rw [constant d halt b a (h₁.trans ha.symm)] at h₂
  exact one_ne_zero (add_left_cancel (h₂.symm.trans (add_zero _).symm))

end Central

namespace OldPlane
open Module LinearMap
variable {m : ℕ}

def Readout (A : Descent m) (z : F) :=
  ∃ u : Vec A.dim →ₗ[F] Weil.Plane, Function.Surjective u ∧ ker u = A.torsion ∧
    ∀ x y, A.ct x y = z * Weil.cross (u x) (u y)

theorem one (A : Descent m) (h : Readout A 1) : Exact A 1 := by
  obtain ⟨u,s,k,e⟩ := h
  have size := u.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr s,finrank_top,k,A.counted,finrank_pi,Fintype.card_fin] at size
  have pl : Module.finrank F Weil.Plane = 2 := by
    unfold Weil.Plane
    simp [Module.finrank_prod]
  refine exact_of_image A (by omega) ?_
  rw [← k]
  ext x
  rw [Block.test_zero,LinearMap.mem_ker]
  constructor
  · intro ae
    have v : ∀ w, Weil.cross (u x) w = 0 := by
      intro w
      obtain ⟨y,rfl⟩ := s w
      simpa only [e,one_mul] using ae y
    exact (by decide : ∀ a : Weil.Plane, (∀ w, Weil.cross a w = 0) → a = 0) _ v
  · intro eq y
    simp [e,eq,Weil.cross]

theorem zero (A : Descent m) (h : Readout A 0) :
    rk A.ct = 0 ∧ A.image = ⊤ := by
  obtain ⟨_,_,_,e⟩ := h
  have he : A.ct = 0 := LinearMap.ext fun x => LinearMap.ext fun y => by simp [e]
  rw [← A.radical,he]
  simp [rk]

end OldPlane

/-- Endpoint estimates are normalized by the sizes of actual Frobenius fibers. -/
theorem all_genus_single_prime_ct_half_split {n g N X : ℕ} {G : Type} [Group G] [Fintype G]
    {π : G → Central.Input n} {γ : G → F} {B : LinearMap.BilinForm F (Central.Input n)}
    (d : Central.Data B π γ) (u : Central.Input n) (x : Central.Input n) (hx : B x x ≠ 0)
    (offset : F) (frob : ℕ → G) (A : ℕ → Descent (2*g))
    (localLaw : ∀ q, q.Prime → ¬ q ∣ N → π (frob q) = u →
      OldPlane.Readout (A q) (γ (frob q) + offset))
    (large : (1000*(Fintype.card G:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ)) (xx : 2 ≤ X)
    (gm : ∀ z : F, Endpoints N (Fintype.card G) X
      ((fiber π γ u z).card / (Fintype.card G:ℝ)) (fun q => frob q ∈ fiber π γ u z)) :
    ∀ b : F, ∃ P : Finset ℕ, (univ.filter fun a => π a = u).card * (X:ℝ) /
      (4 * Fintype.card G * log (2*X:ℝ)) ≤ P.card ∧
      ∀ q ∈ P, X < q ∧ q ≤ 2*X ∧ q.Prime ∧ ¬ q ∣ N ∧
        (b = 1 → Exact (A q) 1) ∧ (b = 0 → rk (A q).ct = 0 ∧ (A q).image = ⊤) := by
  intro b
  let z := b + offset
  have eq := balance d x hx u z
  obtain ⟨a,ha⟩ := d.onto u
  have pos : 0 < (univ.filter fun a => π a = u).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have dp : 0 < (fiber π γ u z).card := by omega
  refine ⟨interval N (fun q => frob q ∈ fiber π γ u z) X,?_,?_⟩
  · apply le_trans _ (lower _ _ _ _ _ xx (by positivity) large (gm z))
    rw [← eq]
    push_cast
    apply le_of_eq
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · intro q h
    obtain ⟨l,r,p,good,f⟩ := (member _ _ _ _).mp h
    obtain ⟨a',b'⟩ := (mem_filter.mp f).2
    have read := localLaw q p good a'
    rw [b',show z + offset = b by simp [z,add_assoc,CharTwo.add_self_eq_zero]] at read
    exact ⟨l,r,p,good,fun e => OldPlane.one _ (e ▸ read),fun e => OldPlane.zero _ (e ▸ read)⟩

end AllGenusCasselsTate
