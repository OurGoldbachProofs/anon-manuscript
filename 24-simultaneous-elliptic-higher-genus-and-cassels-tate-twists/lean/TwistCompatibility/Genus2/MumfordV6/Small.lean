import TwistCompatibility.Genus2.MumfordV6.Octic

namespace TwistCompatibility.Genus2.MumfordV6.Residue

variable {p : ℕ} [Fact p.Prime]

def fieldList (p : ℕ) : List (ZMod p) := (List.range p).map (fun x : ℕ => (x : ZMod p))

def nonsquares (p : ℕ) [Fact p.Prime] : List (ZMod p) :=
  let S := fieldList p
  S.filter fun a => S.all fun b => decide (a ≠ b*b)

def test (p : ℕ) [Fact p.Prime] : Bool :=
  let N := nonsquares p
  N.all fun a => N.all fun b => N.all fun c => N.all fun d =>
    decide (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) ||
    (fieldList p).any fun x => let y := x*x
                               decide ((y-a)*(y-b)*(y-c)*(y-d) ∈ N)

theorem field_mem (a : ZMod p) : a ∈ fieldList p := by
  rw [fieldList,List.mem_map]
  exact ⟨a.val,List.mem_range.mpr a.val_lt,ZMod.natCast_zmod_val a⟩

theorem nonsquare_mem (a : ZMod p) : a ∈ nonsquares p ↔ ¬IsSquare a := by
  rw [nonsquares,List.mem_filter]
  simp only [field_mem,true_and,List.all_eq_true,forall_const,decide_eq_true_eq,IsSquare,not_exists]

set_option maxHeartbeats 6000000 in
theorem test3 : @test 3 ⟨by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test5 : @test 5 ⟨by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test7 : @test 7 ⟨by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test11 : @test 11 ⟨by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test13 : @test 13 ⟨by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test17 : @test 17 ⟨by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test19 : @test 19 ⟨by decide⟩ = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem test23 : @test 23 ⟨by decide⟩ = true := by decide +kernel

theorem small (hp : p ≠ 2) (h : p ≤ 28) : test p = true := by
  have ht := (Fact.out : p.Prime)
  have h' : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p
    all_goals first | decide +kernel | contradiction
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact test3
  · exact test5
  · exact test7
  · exact test11
  · exact test13
  · exact test17
  · exact test19
  · exact test23

theorem small_octic (hp : p ≠ 2) (h : p ≤ 28)
    {a b c d : ZMod p} (ha : ¬IsSquare a) (hb : ¬IsSquare b)
    (hc : ¬IsSquare c) (hd : ¬IsSquare d)
    (hne : ¬(a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d)) :
    ∃ x : ZMod p, ¬IsSquare ((x^2-a)*(x^2-b)*(x^2-c)*(x^2-d)) := by
  have hs := small hp h
  simp only [test,List.all_eq_true,nonsquare_mem,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true] at hs
  obtain ⟨x,_,hw⟩ := (hs a ha b hb c hc d hd).resolve_left hne
  exact ⟨x,by simpa [pow_two] using hw⟩

end TwistCompatibility.Genus2.MumfordV6.Residue
