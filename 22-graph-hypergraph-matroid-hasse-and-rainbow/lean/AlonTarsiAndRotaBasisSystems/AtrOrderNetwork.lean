import AlonTarsiAndRotaBasisSystems.AtrOrderPaths

/-!
# Closure under arbitrary layers of a network

A layer takes a feasible predecessor list, routes each entry to an adjacent output
vertex and requires distinct outputs. Parallel copies of a vertex can model capacities.
The ordering argument is uniform in the number of slots, layers and output blocks.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order

variable {I J X : Type*}

/-- Stability under changing the enumeration. -/
def Symmetric (P : (I → X) → Prop) : Prop :=
  ∀ x, P x → ∀ e : Equiv.Perm I, P (x ∘ e)

def Distinct (P : (I → X) → Prop) (x : I → X) : Prop :=
  Function.Injective x ∧ P x

theorem Symmetric.distinct {P : (I → X) → Prop} (h : Symmetric P) :
    Symmetric (Distinct P) :=
  fun x hx e => ⟨hx.1.comp e.injective, h x hx.2 e⟩

theorem enumerate_range [Finite I] {x y : I → X} (hx : Function.Injective x)
    (h : Set.range x = Set.range y) : ∃ e : Equiv.Perm I, y = x ∘ e := by
  classical
  choose f hf using fun t => show ∃ i, x i = y t from
    Set.mem_range.mp (h.symm ▸ Set.mem_range_self (f := y) t)
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨i, hi⟩ := Set.mem_range.mp (h ▸ Set.mem_range_self (f := x) t)
    exact ⟨i, hx ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩,
    funext (fun i => (hf i).symm)⟩

/-- Imposing distinctness on an exchangeable symmetric family preserves orderability. -/
theorem Orderable.distinct [Finite I] {P : (I → X) → Prop} (hP : Orderable P)
    (hp : Symmetric P) : Orderable (Distinct P) := by
  intro x y hx hy
  obtain ⟨a, ha⟩ := hP x y hx.2 hy.2
  have hb := hy.1.comp a.injective
  obtain ⟨e, he⟩ := partners hx.1 hb
  refine ⟨e.trans a, fun s => ?_⟩
  obtain ⟨f, hf⟩ := enumerate_range (paths_injective hx.1 hb s) (path_range hb he s).symm
  change Distinct P (mix x ((y ∘ a) ∘ e) s)
  rw [hf]
  exact ⟨(paths_injective hx.1 hb s).comp f.injective, hp _ (ha _) f⟩

/-- A layer without output capacity restrictions. -/
def Route (P : (I → X) → Prop) (r : X → J → Prop) (y : I → J) : Prop :=
  ∃ x, P x ∧ ∀ i, r (x i) (y i)

/-- A layer with unit capacity at every output. -/
def Layer (P : (I → X) → Prop) (r : X → J → Prop) : (I → J) → Prop :=
  Distinct (Route P r)

theorem Symmetric.route {P : (I → X) → Prop} (hP : Symmetric P) (r : X → J → Prop) :
    Symmetric (Route P r) := by
  rintro _ ⟨x, hx, hr⟩ e
  exact ⟨x ∘ e, hP _ hx e, fun t => hr (e t)⟩

theorem Orderable.route {P : (I → X) → Prop} (hP : Orderable P) (r : X → J → Prop) :
    Orderable (Route P r) := by
  rintro _ _ ⟨x, hx, hr⟩ ⟨y, hy, hs⟩
  obtain ⟨e, he⟩ := hP x y hx hy
  refine ⟨e, fun s => ⟨_, he s, ?_⟩⟩
  intro i
  by_cases hi : i ∈ s
  · rw [mix_in _ _ hi, mix_in _ _ hi]
    exact hs (e i)
  · rw [mix_out _ _ hi, mix_out _ _ hi]
    exact hr i

/-- The two properties needed for arbitrary iteration. -/
def Stable (P : (I → X) → Prop) : Prop := Orderable P ∧ Symmetric P

theorem Stable.layer [Finite I] {P : (I → X) → Prop} (h : Stable P) (r : X → J → Prop) :
    Stable (Layer P r) :=
  ⟨(h.1.route r).distinct (h.2.route r), (h.2.route r).distinct⟩

theorem Stable.rota [Fintype I] {P : (I → X) → Prop} (h : Stable P)
    (B : I → I → X) (hB : ∀ i, P (B i)) : Rota P B :=
  h.1.rota h.2 B hB

theorem Stable.base [Finite I] {M : Matroid X} (h : StrongOrder M) :
    Stable (Base (I := I) M) :=
  ⟨h.orderable, fun _ hx => hx.permute⟩

theorem stable_free [Finite I] : Stable (Function.Injective (α := I) (β := X)) := by
  let P : (I → X) → Prop := fun _ => True
  have h : Orderable P :=
    fun _ _ _ _ => ⟨Equiv.refl _, fun _ => trivial⟩
  have hs : Symmetric P := fun _ _ _ => trivial
  have he : Distinct P = Function.Injective := by
    funext x
    exact and_true _
  rw [← he]
  exact ⟨h.distinct hs, hs.distinct⟩

/-- Uniform matroids on arbitrary ground sets, by the condition on the enumerated rows. -/
theorem uniform_rota [Fintype I] {E : Set X} (B : I → I → X)
    (hB : ∀ i, Function.Injective (B i)) (hE : ∀ i j, B i j ∈ E) :
    Rota (fun x => Function.Injective x ∧ Set.range x ⊆ E) B := by
  obtain ⟨σ, hs⟩ := stable_free.rota B hB
  refine ⟨σ, fun j => ⟨hs j, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  exact hE _ _

/-- A transversal is an injection together with distinct compatible slots.
The slot set may have cardinality greater than the rank, or be infinite. -/
def Transversal (r : J → X → Prop) : (I → X) → Prop :=
  Layer Function.Injective r

theorem stable_transversal [Finite I] (r : J → X → Prop) :
    Stable (Transversal (I := I) r) :=
  stable_free.layer r

theorem transversal_rota [Fintype I] (r : J → X → Prop)
    (B : I → I → X) (hB : ∀ i, Transversal r (B i)) :
    Rota (Transversal r) B :=
  (stable_transversal r).rota B hB

/-- Applying the network theorem to an existing matroid requires only a presentation
for bases of the given cardinality. -/
theorem represented_rota [Fintype I] {M : Matroid X} {P : (I → X) → Prop}
    (h : Stable P) (hp : ∀ x, P x ↔ Base M x)
    (B : I → I → X) (hB : ∀ i, Base M (B i)) :
    Rota (Base M) B := by
  obtain ⟨σ, hs⟩ := h.rota B (fun i => (hp _).mpr (hB i))
  exact ⟨σ, fun j => (hp _).mp (hs j)⟩

end Atr.Order
