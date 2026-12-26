import TwistCompatibility.Genus2.Family.Branch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2
abbrev Perm := Equiv.Perm (Fin 6)

def pull (σ : Perm) (x : EvenWords) : EvenWords :=
  ⟨x.val ∘ σ, by
    change (∑ i, x.val (σ i)) = 0
    exact (Equiv.sum_comp σ x.val).trans x.property⟩

def act (σ : Perm) : V →ₗ[F] V where
  toFun x := cut (pull σ (canon x))
  map_add' x y := by
    have h : binary (x + y) = binary x + binary y := by
      funext i
      fin_cases i <;> simp [binary]; abel
    exact (congrArg cut (show pull σ (canon (x+y)) = pull σ (canon x) + pull σ (canon y)
      from Subtype.ext (congrArg (fun w : Word => w ∘ σ) h))).trans (map_add cut _ _)
  map_smul' a x := by
    have h : binary (a • x) = a • binary x := by
      funext i
      fin_cases i <;> simp [binary,mul_add]
    exact (congrArg cut (show pull σ (canon (a • x)) = a • pull σ (canon x)
      from Subtype.ext (congrArg (fun w : Word => w ∘ σ) h))).trans (map_smul cut a _)

theorem normalized (σ : Perm) (x : V) (i : Fin 6) :
    binary (act σ x) i = binary x (σ i) + binary x (σ 5) :=
  normalize (pull σ (canon x)) i

theorem induced (σ : Perm) (x : EvenWords) : act σ (cut x) = cut (pull σ x) := by
  funext i
  change binary (cut x) (σ (i.castAdd 2)) + binary (cut x) (σ 5) = x.val _ + x.val _
  rw [normalize,normalize]
  grind

theorem compose (σ τ' : Perm) (x : V) : act (σ * τ') x = act τ' (act σ x) :=
  (induced τ' (pull σ (canon x))).symm

theorem symplectic (σ : Perm) (x y : V) : pairing (act σ x) (act σ y) = pairing x y := by
  rw [act,LinearMap.coe_mk,AddHom.coe_mk,pairing_quotient]
  exact Equiv.sum_comp σ (fun i => binary x i * binary y i)

/-- A complement-stable orbit would have weight three. No even lift has this weight. -/
theorem fixed_lift (σ : Perm) (x : V) :
    act σ x = x ↔ ∀ i, binary x (σ i) = binary x i := by
  constructor
  · intro h
    have he (i : Fin 6) := normalized σ x i
    simp only [h] at he
    by_cases h0 : binary x (σ 5) = 0
    · simpa only [h0,add_zero,eq_comm] using he
    have h1 : binary x (σ 5) = 1 := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ h0
    have hc (i : Fin 6) : (binary x i).val + (binary x (σ i)).val = 1 := by
      rw [he i,h1]
      exact (show ∀ a : F, (a+1).val + a.val = 1 by decide) _
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hc i)
    rw [Finset.sum_add_distrib,Equiv.sum_comp σ (fun i => (binary x i).val),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
    have hh : (∑ i, (binary x i).val) = 3 := by omega
    have hh' : (∑ i, binary x i) = 3 := by simpa using congrArg (Nat.cast : ℕ → F) hh
    have hz : (∑ i, binary x i) = 0 := even_binary x
    exact absurd (hh'.symm.trans hz) (by decide)
  intro h
  change cut (pull σ (canon x)) = _
  rw [show pull σ (canon x) = canon x from Subtype.ext (funext h),cut_canon]

def fixedBy (σ : Perm) := LinearMap.ker (act σ - LinearMap.id)

theorem mem_fixed (σ : Perm) (x : V) :
    x ∈ fixedBy σ ↔ ∀ i, binary x (σ i) = binary x i := by
  rw [fixedBy,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,fixed_lift]

def invariants {G : Type} (action : G → Perm) : Submodule F V := ⨅ g, fixedBy (action g)

theorem mem_invariants {G : Type} (action : G → Perm) (x : V) :
    x ∈ invariants action ↔ ∀ g i, binary x (action g i) = binary x i := by
  simp only [invariants,Submodule.mem_iInf,mem_fixed]

theorem separates (i j : Fin 6) (h : ∀ v : V, binary v i = binary v j) : i = j := by
  have key : ∀ a b : Fin 6, (∀ k : Fin 4,
      binary (fun t => if k = t then 1 else 0) a =
      binary (fun t => if k = t then 1 else 0) b) → a = b := by decide +kernel
  exact key i j (fun _ => h _)

theorem full_iff (σ : Perm) : fixedBy σ = ⊤ ↔ σ = 1 := by
  constructor
  · intro h
    apply Equiv.ext; intro i
    exact separates _ _ (fun v => (mem_fixed σ v).mp (by rw [h]; trivial) i)
  rintro rfl
  exact top_unique fun v _ => (mem_fixed _ v).mpr fun _ => rfl

theorem full_invariants {G : Type} (action : G → Perm) :
    invariants action = ⊤ ↔ ∀ g, action g = 1 := by
  simp only [invariants,iInf_eq_top,full_iff]

theorem rank_drop {G : Type} {action : G → Perm} {g : G} (h : action g ≠ 1) :
    finrank F (invariants action) < 4 := by
  have ht : invariants action ≠ ⊤ := fun ht => h ((full_invariants action).mp ht g)
  have bound := Submodule.finrank_le (invariants action)
  exact lt_of_le_of_ne (by simpa [V] using bound) fun e => ht (Submodule.eq_top_of_finrank_eq (by simpa [V] using e))

end TwistCompatibility.Genus2.NonSplit
