import TwistCompatibility.Genus2.Local.Triples

noncomputable section
namespace TwistCompatibility.Genus2.Local.Edge
open Family Module TwistCompatibility.Genus2.Local.Star
local notation "𝔹" => ZMod 2

/-- A normed square class has valuation bit first and unit bit second. -/
def cubic (x y : Pair) : Site := (![x 0,y 0], ![x 1,y 1])
def quintic (a b c d : Pair) : H := (![a 0,b 0,c 0,d 0],![a 1,b 1,c 1,d 1])

theorem near_projection (a b c d e : Pair) (h : a+b+c+d+e = 0) :
    splitH (quintic a b c d) = (cubic (a+d+e) (b+d+e),cubic (d+e) d) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply,Pi.zero_apply] at h0 h1
  ext i <;> fin_cases i <;> simp [splitH,quintic,splitV,dissect,cubic] <;> grind

theorem far_projection (x y : Pair) :
    splitH (quintic x x x y) = (0,cubic x y) := by
  ext i <;> fin_cases i <;> simp [splitH,quintic,splitV,dissect,cubic] <;> grind

variable {K : Type} [NormedField K]

/-- For an extension field, χ includes the norm to the base field. -/
structure Symbols (K : Type) [NormedField K] where
  χ : K → Pair
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → χ (x*y) = χ x + χ y
  square : ∀ {x}, x ≠ 0 → IsSquare x → χ x = 0
  principal : ∀ {x y : K}, ‖y‖ < ‖x‖ → ∃ u : K, u ≠ 0 ∧ x-y = x*u^2

theorem close (s : Symbols K) {x y : K} (h : ‖y‖ < ‖x‖) :
    ∃ u : K, u ≠ 0 ∧ x-y = x*u^2 ∧ s.χ (x-y) = s.χ x := by
  obtain ⟨u,hu,he⟩ := s.principal h
  refine ⟨u,hu,he,?_⟩
  have hx := norm_pos_iff.mp ((norm_nonneg y).trans_lt h)
  rw [he,s.mul hx (pow_ne_zero _ hu),s.square (pow_ne_zero 2 hu) (IsSquare.sq u),add_zero]

/-- The elliptic hypotheses concern only abscissas of points on the two cubics. -/
def elliptic (s : Symbols K) (D a b : K) (L : Space) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ a → x ≠ b → IsSquare (D*x*(x-a)*(x-b)) →
    cubic (s.χ D + s.χ x) (s.χ D + s.χ (x-a)) ∈ L

def origin (s : Symbols K) (D b c : K) :=
  cubic (s.χ (-b) + s.χ (-c)) (s.χ D + s.χ (-b))

def imagePoint (s : Symbols K) (D a a' b x : K) :=
  quintic (s.χ D+s.χ x) (s.χ D+s.χ (x-a)) (s.χ D+s.χ (x-a')) (s.χ D+s.χ (x-b))

theorem square_factor {r t : K} (ht : t ≠ 0) (h : IsSquare (r*t^2)) : IsSquare r := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u/t,?_⟩
  field_simp
  simpa only [sq] using hu

theorem inner_point (s : Symbols K) {D a a' b c x : K} (hD : D ≠ 0)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hx : ‖x‖ < 1)
    (h0 : x ≠ 0) (h1 : x ≠ a) (h2 : x ≠ a')
    (h : IsSquare (D*x*(x-a)*(x-a')*(x-b)*(x-c))) {U W : Space}
    (hA : elliptic s (D*b*c) a a' U) (hB : origin s D b c ∈ W) :
    imagePoint s D a a' b x ∈ together U W := by
  obtain ⟨u,hu,hbu,hbu'⟩ := close s (x := -b) (y := -x) (by simpa [hb] using hx)
  obtain ⟨v,hv,hcv,hcv'⟩ := close s (x := -c) (y := -x) (by simpa [hc] using hx)
  rw [neg_sub_neg] at hbu hbu' hcv hcv'
  have H : IsSquare (D*b*c*x*(x-a)*(x-a')) := by
    apply square_factor (mul_ne_zero hu hv)
    convert h using 1
    rw [hbu,hcv]
    ring
  have nb : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; exact one_pos)
  have nc : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact one_pos)
  have hz := s.square (x := D*b*c*x*(x-a)*(x-a')) (by
    have h₁ := sub_ne_zero.mpr h1
    have h₂ := sub_ne_zero.mpr h2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD nb) nc) h0) h₁) h₂) H
  have hm : s.χ (-b) + s.χ (-c) = s.χ b + s.χ c := by
    rw [← s.mul (neg_ne_zero.mpr nb) (neg_ne_zero.mpr nc),neg_mul_neg,s.mul nb nc]
  have nd := mul_ne_zero (mul_ne_zero hD nb) nc
  have nx := mul_ne_zero nd h0
  rw [s.mul (mul_ne_zero nx (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2),
    s.mul nx (sub_ne_zero.mpr h1),s.mul nd h0,s.mul (mul_ne_zero hD nb) nc,s.mul hD nb] at hz
  have hp := near_projection (s.χ D+s.χ x) (s.χ D+s.χ (x-a)) (s.χ D+s.χ (x-a'))
    (s.χ D+s.χ (-b)) (s.χ D+s.χ (-c)) (by
      ext i
      have h' := congrFun hz i
      have h'' := congrFun hm i
      simp only [Pi.add_apply,Pi.zero_apply] at h' h'' ⊢
      grind only)
  have he (y : Pair) : s.χ D+y+(s.χ D+s.χ (-b))+(s.χ D+s.χ (-c)) = s.χ (D*b*c)+y := by
    rw [s.mul (mul_ne_zero hD nb) nc,s.mul hD nb,add_assoc (s.χ D) (s.χ b),← hm]
    ext i; simp; grind
  have hf : s.χ D+s.χ (-b)+(s.χ D+s.χ (-c)) = s.χ (-b)+s.χ (-c) := by ext i; simp; grind
  rw [together_iff,imagePoint,hbu',hp,he,he,hf]
  exact ⟨hA x h0 h1 h2 H,hB⟩

theorem outer_point (s : Symbols K) {D a a' b c x : K}
    (ha : ‖a‖ < 1) (ha' : ‖a'‖ < 1) (hx : 1 ≤ ‖x‖)
    (h0 : x ≠ 0) (hb : x ≠ b) (hc : x ≠ c)
    (h : IsSquare (D*x*(x-a)*(x-a')*(x-b)*(x-c))) {U W : Space}
    (hB : elliptic s D b c W) :
    imagePoint s D a a' b x ∈ together U W := by
  obtain ⟨u,hu,he,hh⟩ := close s (ha.trans_le hx)
  obtain ⟨v,hv,he',hh'⟩ := close s (ha'.trans_le hx)
  have H : IsSquare (D*x*(x-b)*(x-c)) := by
    apply square_factor (mul_ne_zero (mul_ne_zero h0 hu) hv)
    convert h using 1
    rw [he,he']
    ring
  rw [together_iff,imagePoint,hh,hh',far_projection]
  exact ⟨U.zero_mem,hB x h0 hb hc H⟩

/-- A generator may live over its own field. Only the three indicated
elliptic point tests and the open-unit square property are used. -/
def fromPoint (U W : Space) (v : H) : Prop :=
  ∃ (F : Type) (_ : NormedField F) (s : Symbols F) (D a a' b c x : F),
    D ≠ 0 ∧ ‖a‖ < 1 ∧ ‖a'‖ < 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧
    x ≠ 0 ∧ x ≠ a ∧ x ≠ a' ∧ x ≠ b ∧ x ≠ c ∧
    IsSquare (D*x*(x-a)*(x-a')*(x-b)*(x-c)) ∧
    elliptic s (D*b*c) a a' U ∧ elliptic s D b c W ∧ origin s D b c ∈ W ∧
    v = imagePoint s D a a' b x

theorem direct_sum (A B : Block) (t : Bool) (l : ℕ) (z : Bool) (S : Set H)
    (hgen : ∀ v ∈ S, fromPoint (A.L (inner t l) z) (B.L t z) v)
    (hd : finrank 𝔹 (Submodule.span 𝔹 S) = 4) :
    Submodule.span 𝔹 S = conditions A B t l z := by
  apply Submodule.eq_of_le_of_finrank_eq _ (hd.trans (dimension_four _ _ _ _ _).symm)
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨F,inst,s,D,a,a',b,c,x,hD,ha,ha',hb,hc,h0,h1,h2,h3,h4,h,hA,hB,hO,rfl⟩ := hgen v hv
  rcases lt_or_ge ‖x‖ 1 with hx|hx
  · exact inner_point s hD hb hc hx h0 h1 h2 h hA hO
  · exact outer_point s ha ha' hx h0 h3 h4 h hB

theorem exact_rank (A B : Block) (t : Bool) (l : ℕ) (S : Bool → Set H)
    (hgen : ∀ z v, v ∈ S z → fromPoint (A.L (inner t l) z) (B.L t z) v)
    (hd : ∀ z, finrank 𝔹 (Submodule.span 𝔹 (S z)) = 4) :
    updateRank (Submodule.span 𝔹 (S false)) (Submodule.span 𝔹 (S true)) =
      A.r (inner t l) + B.r t := by
  rw [direct_sum A B t l false _ (hgen false) (hd false),
    direct_sum A B t l true _ (hgen true) (hd true),edge_rank]

end TwistCompatibility.Genus2.Local.Edge
