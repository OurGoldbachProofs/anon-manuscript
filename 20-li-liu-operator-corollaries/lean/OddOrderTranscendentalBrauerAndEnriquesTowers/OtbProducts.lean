import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbTowerSmooth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Tower
structure Block where
  p : ℕ
  [prime : Fact p.Prime]
  data : Family.Data p
attribute [instance] Block.prime

def order (M : List Block) := (M.map Block.p).prod
def Separate (M : List Block) := (M.map Block.p).Nodup

def piece (b : Block) (L : List ℕ) (K : Type*) [Field K] [CharZero K] :=
  ∃ x y z u : Option K, image b.data L x ∧ Multi.occurs y ∧ Multi.occurs z ∧
    Multi.member b.data L u x y z

def TotalComp (M : List Block) (L : List ℕ) (K : Type*) [Field K] [CharZero K] :=
  ∀ b ∈ M, piece b L K

def elliptic {K : Type*} [Field K] (a : Option (K × K)) : Prop :=
  match a with
  | none => (1:K) ≠ 0
  | some (x,y) => y^2=x^3+x

def TotalDim (d : ℕ) (M : List Block) (L : List ℕ) (K : Type*) [Field K] [CharZero K] :=
  3*M.length ≤ d ∧ TotalComp M L K ∧
    ∃ w : Fin (d-3*M.length) → Option (K × K), ∀ i, elliptic (w i)

variable {K : Type*} [Field K] [CharZero K] {M : List Block} {d : ℕ}

theorem dim_iff (h : 3*M.length ≤ d) (L : List ℕ) :
    TotalDim d M L K ↔ TotalComp M L K :=
  ⟨fun v => v.2.1,fun v => ⟨h,v,fun _ => none,fun _ => one_ne_zero⟩⟩

theorem unitBase : Multi.occurs (some (1:K)) := ⟨none,one_ne_zero,rfl⟩

theorem lift (b : Block) (L : List ℕ) (e : Family.Soluble b.data L K) : piece b L K := by
  obtain ⟨u,h⟩ := (Multi.fibre b.data L).mpr e
  exact ⟨_,_,_,u,.inl rfl,unitBase,unitBase,h⟩

theorem test (b : Block) (L : List ℕ) : piece b L ℚ ↔ b.p ∣ L.length := by
  rw [← Family.exact_divisibility b.data L]
  refine ⟨?_,lift b L⟩
  rintro ⟨x,y,z,u,a,c,d,e⟩
  rw [rational _ _ a,Multi.rational c,Multi.rational d] at e
  exact (Multi.fibre b.data L).mp ⟨u,e⟩

theorem pairwise (h : Separate M) : M.Pairwise (fun b c => Nat.Coprime b.p c.p) := by
  have k : M.Pairwise (fun b c => b.p ≠ c.p) := List.pairwise_map.mp h
  exact k.imp fun {b c} r => (Nat.coprime_primes b.prime.out c.prime.out).mpr r

theorem exact_divisibility (h : Separate M) (L : List ℕ) :
    TotalComp M L ℚ ↔ order M ∣ L.length := by
  rw [order,← Nat.modEq_zero_iff_dvd,Nat.modEq_list_map_prod_iff (pairwise h)]
  simp only [TotalComp,test,Nat.modEq_zero_iff_dvd]

def Outcome (d : ℕ) (M : List Block) (L : List ℕ) (k : ℕ) :=
  TotalDim d M L ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], TotalDim d M L ℚ_[p]) ∧
  (TotalDim d M L ℚ ↔ order M ∣ k)

theorem allPlaces (h : Separate M) (hd : 3*M.length ≤ d) (L : List ℕ) :
    Outcome d M L L.length :=
  ⟨(dim_iff hd L).mpr fun b _ => lift b L (Family.real_point _ _),
    fun p _ => (dim_iff hd L).mpr fun b _ => lift b L (Family.padic_point _ _ p),
    (dim_iff hd L).trans (exact_divisibility h L)⟩

theorem totalIndex (hd : 3*M.length ≤ d) (L : List ℕ) :
    Cycles.Index (fun E => TotalDim d M L E.K)=1 := by
  obtain ⟨F,a,hf,f,_⟩ := commonThree
  obtain ⟨G,hg,g⟩ := commonFour
  apply Cycles.minus
  · refine ⟨F,hf,(dim_iff hd L).mpr ?_⟩
    intro b _
    refine ⟨some (-1),_,_,none,.inr ⟨a,0,f,?_⟩,unitBase,unitBase,?_⟩
    · simp [Multi.s,Multi.t]
    · simp [Multi.member,Multi.eqn,Multi.weight,Multi.s,Multi.t]
  · refine ⟨G,hg,(dim_iff hd L).mpr ?_⟩
    intro b _
    refine ⟨_,_,_,none,.inl rfl,g,unitBase,?_⟩
    simp [Multi.member,Multi.eqn,Multi.weight,Multi.s,Multi.t]

theorem regular (M : List Block) (L : List ℕ) :
    ∀ b ∈ M, ∀ u x y z : Option K,
      Multi.member b.data L u x y z → ¬drop b.data L u x y z :=
  fun b _ => smooth b.data L

theorem ellipticSmooth (x y : K) (e : y^2=x^3+x) : 2*y ≠ 0 ∨ 3*x^2+1 ≠ 0 := by
  by_contra! h
  obtain ⟨a,b⟩ := h
  have l : y=0 := by simpa using a
  rw [l] at e
  have z : x=0 := by linear_combination -(3*e+x*b)/2
  norm_num [z] at b

theorem choose (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) :
    ∃ m : List Block, m.map Block.p=l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons p l ih =>
    have : Fact p.Prime := ⟨pr p List.mem_cons_self⟩
    obtain ⟨c⟩ := Family.parameters_exist p
    obtain ⟨m,rfl⟩ := ih fun q h => pr q (List.mem_cons_of_mem _ h)
    exact ⟨⟨p,c⟩::m,rfl⟩

theorem universal (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) (n : l.Nodup) :
    ∃ M : List Block, M.map Block.p=l ∧
      ∀ d ≥ 3*l.length, ∀ L, Outcome d M L L.length ∧
        Cycles.Index (fun E => TotalDim d M L E.K)=1 := by
  obtain ⟨m,rfl⟩ := choose l pr
  refine ⟨m,rfl,fun d hd L => ?_⟩
  rw [List.length_map] at hd
  exact ⟨allPlaces n hd L,totalIndex hd L⟩
end Tower
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
