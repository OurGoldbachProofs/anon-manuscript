import AlonTarsiAndRotaBasisSystems.AtrOrderBase
import Mathlib.Data.Fin.VecNotation

/-!
# Rank three by exchange of triples

Rows can overlap as sets. The inequalities in `Tri` keep the exchange argument valid
even for overlapping rows. A bad array has no full arrangement, no two disjoint
transversal bases, or no single transversal basis, respectively.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Order.Three

variable {X : Type*} {M : Matroid X} {A B C : Set X}
variable {a b c d e f g h i : X}

/-- Three distinct entries forming a basis. -/
structure Tri (M : Matroid X) (a b c : X) : Prop where
  base : M.IsBase {a, b, c}
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

theorem Tri.bac (u : Tri M a b c) : Tri M b a c :=
  ⟨by rw [Set.insert_comm]; exact u.base, u.ab.symm, u.bc, u.ac⟩

theorem Tri.acb (u : Tri M a b c) : Tri M a c b :=
  ⟨by rw [Set.pair_comm]; exact u.base, u.ac, u.ab, u.bc.symm⟩

theorem Tri.bca (u : Tri M a b c) : Tri M b c a := u.bac.acb
theorem Tri.cab (u : Tri M a b c) : Tri M c a b := u.acb.bac
theorem Tri.cba (u : Tri M a b c) : Tri M c b a := u.bca.bac

/-- Weak exchange. The three continuations forbid all replacements of the last entry. -/
theorem Tri.branch (u : Tri M a b c) (v : Tri M d e f)
    (p : Tri M a b d → False) (q : Tri M a b e → False) (r : Tri M a b f → False) :
    False := by
  have hc : c ∉ ({d, e, f} : Set X) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact p u
    · exact q u
    · exact r u
  obtain ⟨x, ⟨hx, hn⟩, hb⟩ := u.base.exchange v.base ⟨by simp, hc⟩
  have hdiff : ({a, b, c} : Set X) \ {c} = {a, b} := by
    rw [Set.insert_sdiff_of_notMem _ (show a ∉ ({c} : Set X) from u.ac),
      Set.insert_sdiff_of_notMem _ (show b ∉ ({c} : Set X) from u.bc)]
    simp
  rw [hdiff, Set.insert_comm, Set.pair_comm] at hb
  have ux : Tri M a b x :=
    ⟨hb, u.ab, fun h => hn (by rw [← h]; simp), fun h => hn (by rw [← h]; simp)⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact p ux
  · exact q ux
  · exact r ux

/-- Exchange with one common entry. -/
theorem Tri.fork (u : Tri M a b c) (v : Tri M a e f)
    (q : Tri M a b e → False) (r : Tri M a b f → False) : False :=
  u.branch v (fun h => h.ac rfl) q r

structure Row (M : Matroid X) (A : Set X) (a b c : X) : Prop where
  tri : Tri M a b c
  eq : ({a, b, c} : Set X) = A

theorem Row.bac (u : Row M A a b c) : Row M A b a c :=
  ⟨u.tri.bac, by rw [Set.insert_comm, u.eq]⟩

theorem Row.acb (u : Row M A a b c) : Row M A a c b :=
  ⟨u.tri.acb, by rw [Set.pair_comm, u.eq]⟩

theorem Row.bca (u : Row M A a b c) : Row M A b c a := u.bac.acb
theorem Row.cab (u : Row M A a b c) : Row M A c a b := u.acb.bac
theorem Row.cba (u : Row M A a b c) : Row M A c b a := u.bca.bac

def NoPack (M : Matroid X) (A B C : Set X) : Prop :=
  ∀ ⦃a b c d e f g h i⦄, Row M A a b c → Row M B d e f → Row M C g h i →
    Tri M a d g → Tri M b e h → Tri M c f i → False

def NoPair (M : Matroid X) (A B C : Set X) : Prop :=
  ∀ ⦃a b c d e f g h i⦄, Row M A a b c → Row M B d e f → Row M C g h i →
    Tri M a d g → Tri M b e h → False

def NoSingle (M : Matroid X) (A B C : Set X) : Prop :=
  ∀ ⦃a b c d e f g h i⦄, Row M A a b c → Row M B d e f → Row M C g h i →
    Tri M a d g → False

theorem NoSingle.elim (n : NoSingle M A B C)
    (u : Row M A a b c) (v : Row M B d e f) (w : Row M C g h i) : False :=
  u.tri.branch v.tri
    (fun r => r.acb.branch w.tri (n u v w) (n u v w.bac) (n u v w.cab))
    (fun r => r.acb.branch w.tri (n u v.bac w) (n u v.bac w.bac) (n u v.bac w.cab))
    (fun r => r.acb.branch w.tri (n u v.cab w) (n u v.cab w.bac) (n u v.cab w.cab))

end Atr.Order.Three
