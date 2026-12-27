import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

structure Network (V E : Type) where
  src : E → V
  tgt : E → V

variable {V E A B : Type}

section Incidence

variable [DecidableEq V] [AddCommGroup A] [AddCommGroup B]

def point (u : V) (a : A) (v : V) : A := if u = v then a else 0

def col (p : V × V) (a : A) : V → A := point p.1 a - point p.2 a

def edge (G : Network V E) (e : E) : V × V := (G.src e, G.tgt e)

variable [Fintype E]

def boundary (G : Network V E) (f : E → A) : V → A :=
  ∑ e, col (edge G e) (f e)

def Realizes (G : Network V E) (b : V → A) : Prop :=
  ∃ f : E → A, (∀ e, f e ≠ 0) ∧ boundary G f = b

def HasFlow (G : Network V E) (C : Type) [AddCommGroup C] : Prop :=
  Realizes G (0 : V → C)

def GroupConnected [Fintype V] (G : Network V E) (C : Type) [AddCommGroup C] : Prop :=
  ∀ b : V → C, ∑ v, b v = 0 → Realizes G b

def IntegerFlow (G : Network V E) (k : ℕ) : Prop :=
  ∃ f : E → ℤ, (∀ e, f e ≠ 0 ∧ -(k : ℤ) < f e ∧ f e < k) ∧ boundary G f = 0

def ModThreeOrientation (G : Network V E) (b : V → ZMod 3) : Prop :=
  ∃ d : E → Bool, boundary G (fun e => if d e then (1 : ZMod 3) else -1) = b

def cut (G : Network V E) (s : V → Bool) : ℕ :=
  ∑ e, if s (G.src e) = s (G.tgt e) then 0 else 1

def EdgeConnected (G : Network V E) (k : ℕ) : Prop :=
  ∀ s : V → Bool, (∃ u, s u = true) → (∃ v, s v = false) → k ≤ cut G s

def Bridgeless (G : Network V E) : Prop := ∀ s : V → Bool, cut G s ≠ 1

theorem boundary_apply (G : Network V E) (f : E → A) (v : V) :
    boundary G f v = ∑ e, ((if G.src e = v then f e else 0) -
      (if G.tgt e = v then f e else 0)) := by
  simp only [boundary, Finset.sum_apply, col, Pi.sub_apply, point, edge]

theorem boundary_total [Fintype V] (G : Network V E) (f : E → A) :
    ∑ v, boundary G f v = 0 := by
  simp only [boundary_apply]
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

theorem boundary_map (G : Network V E) (f : E → A) (h : A →+ B) (v : V) :
    boundary G (fun e => h (f e)) v = h (boundary G f v) := by
  simp only [boundary_apply, map_sum, map_sub, apply_ite h, map_zero]

theorem boundary_add (G : Network V E) (f g : E → A) :
    boundary G (f + g) = boundary G f + boundary G g := by
  funext v
  rw [Pi.add_apply, boundary_apply, boundary_apply, boundary_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Pi.add_apply]
  split_ifs <;> abel

theorem connected_flow [Fintype V] (G : Network V E) (h : GroupConnected G A) :
    HasFlow G A := h 0 (by simp)

theorem mod_three_iff (G : Network V E) (b : V → ZMod 3) :
    ModThreeOrientation G b ↔ Realizes G b := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨_, ?_, hd⟩
    intro e
    split <;> decide
  · rintro ⟨f, hf, he⟩
    refine ⟨fun e => decide (f e = 1), ?_⟩
    have ht : ∀ a : ZMod 3, a ≠ 0 → (if decide (a = 1) then 1 else -1) = a := by
      decide
    have eq : (fun e => if decide (f e = 1) then 1 else -1) = f :=
      funext fun e => ht (f e) (hf e)
    rw [eq, he]

theorem product_flow (G : Network V E) (f : E → A) (g : E → B)
    (hf : boundary G f = 0) (hg : boundary G g = 0)
    (h : ∀ e, f e ≠ 0 ∨ g e ≠ 0) : HasFlow G (A × B) := by
  refine ⟨fun e => (f e, g e), ?_, ?_⟩
  · intro e eq
    exact (h e).elim (fun ne => ne (congrArg Prod.fst eq)) (fun ne => ne (congrArg Prod.snd eq))
  · funext v
    apply Prod.ext
    · have q := boundary_map G (fun e => (f e, g e)) (AddMonoidHom.fst A B) v
      change boundary G f v = (boundary G (fun e => (f e, g e)) v).1 at q
      rw [hf] at q
      exact q.symm
    · have q := boundary_map G (fun e => (f e, g e)) (AddMonoidHom.snd A B) v
      change boundary G g v = (boundary G (fun e => (f e, g e)) v).2 at q
      rw [hg] at q
      exact q.symm

end Incidence

variable [Fintype E]

theorem edge_monotone (G : Network V E) {j k : ℕ} (h : EdgeConnected G k) (hj : j ≤ k) :
    EdgeConnected G j := fun s hs ht => hj.trans (h s hs ht)

theorem flow_four_to_five
    (h : ∀ (W F : Type) [Fintype W] [DecidableEq W] [Fintype F]
      (G : Network W F), EdgeConnected G 4 → HasFlow G (ZMod 3))
    [Fintype V] [DecidableEq V] (G : Network V E) (hc : EdgeConnected G 5) : HasFlow G (ZMod 3) :=
  h V E G (edge_monotone G hc (by decide))

end Tfb
