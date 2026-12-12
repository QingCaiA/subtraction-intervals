import Basic

namespace Band

/-- Every nonnegative value strictly below the label occurs on a legal option. -/
def Covers (S : Nat → Prop) (g : Nat → Nat) (n : Nat) : Prop :=
  ∀ k, k < g n → ∃ d, S d ∧ d ≤ n ∧ g (n-d) = k

namespace Params
variable (w : Params)

/-- Every length-x window of internal moves contains an available move. -/
def mesh (S : Nat → Prop) : Prop :=
  ∀ j, w.x ≤ j → j < w.y → ∃ d, S d ∧ w.b+j < d+w.x ∧ d ≤ w.b+j

def core (S : Nat → Prop) : Prop :=
  S w.a ∧ S w.b ∧ S w.c ∧ (S (2*w.a+w.b) ∨ w.mesh S)

private theorem sizes :
    w.start = w.a+w.c ∧
    ((w.y ≤ w.z ∧ w.span = w.a+w.b) ∨ (w.z < w.y ∧ w.span = w.b+w.c)) := by
  unfold span start
  split <;> omega

local macro "facts" : tactic => `(tactic| (
  have := Params.hx ‹Params›
  have := Params.hy ‹Params›
  have := Params.hz ‹Params›
  have := Params.ha ‹Params›
  have := Params.hb ‹Params›
  have := Params.hc ‹Params›
  have := sizes ‹Params›))

private theorem early (n : Nat) (h : n < w.start+w.span) :
    w.g n = if n < w.start then w.head n else
       if 2*w.a+w.b+w.x ≤ n ∧ n < 2*w.a+w.c then 4 else w.cycle (n-w.start) := by
  unfold g
  rw [Nat.mod_eq_of_lt (by have := w.span_pos; omega : n-w.start < w.span)]

private theorem shifted (k i d : Nat) (hi : i < w.span)
    (hd : d+w.a ≤ w.span+i) :
    w.g (w.start+(k+1)*w.span+i-d) =
      w.cycle (if d ≤ i then i-d else w.span+i-d) := by
  rw [Nat.succ_mul]
  facts
  unfold g
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [show w.start+(k*w.span+w.span)+i-d-w.start = w.span+i-d+k*w.span by omega,
      Nat.add_mul_mod_self_right]
  split
  · rw [show w.span+i-d = i-d+w.span by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- Cases requiring only the three endpoint moves, plus the exceptional zero option. -/
private def pattern (v u r s : Nat) : Prop :=
  v = 0 ∨ (v = 1 ∧ u = 0) ∨ (v = 2 ∧ r = 0 ∧ (u = 1 ∨ s = 1)) ∨
    (v = 3 ∧ u = 2 ∧ r = 1 ∧ s = 0) ∨ (v = 4 ∧ u = 3 ∧ r = 2 ∧ s = 1)

set_option maxHeartbeats 4000000 in
private theorem tailPattern (i : Nat) (hi : i < w.span) :
    pattern (w.cycle i)
      (w.cycle (if w.a ≤ i then i-w.a else w.span+i-w.a))
      (w.cycle (if w.b ≤ i then i-w.b else w.span+i-w.b))
      (w.cycle (if w.c ≤ i then i-w.c else w.span+i-w.c)) := by
  facts
  rw [cycle]
  repeat' first | (apply Or.inl; rfl) | (split <;> try omega)
  all_goals simp only [pattern, Nat.reduceEqDiff, false_or, true_and, false_and, or_false]
  all_goals unfold cycle
  all_goals grind (splits := 50)

private theorem headCoverage {S : Nat → Prop} (hs : w.core S)
    (n : Nat) (hn : n < w.start) : Covers S w.g n := by
  obtain ⟨ha,hb,hc,_⟩ := hs
  facts
  intro k hk
  have hh (d : Nat) : w.g (n-d) = w.head (n-d) := by
    rw [g, ite_eq_left (by omega)]
  suffices (w.a ≤ n ∧ w.head (n-w.a) = k) ∨ (w.b ≤ n ∧ w.head (n-w.b) = k) ∨
      (w.c ≤ n ∧ w.head (n-w.c) = k) by
    rcases this with h|h|h
    · exact ⟨_,ha,h.1,(hh _).trans h.2⟩
    · exact ⟨_,hb,h.1,(hh _).trans h.2⟩
    · exact ⟨_,hc,h.1,(hh _).trans h.2⟩
  rw [g, ite_eq_left hn] at hk
  unfold head at *
  grind (splits := 40)

set_option maxHeartbeats 4000000 in
private theorem firstPattern (n : Nat) (hn : w.start ≤ n) (hu : n < w.start+w.span) :
    pattern (w.g n) (w.g (n-w.a)) (w.g (n-w.b)) (w.g (n-w.c)) := by
  facts
  rw [w.early n hu, ite_eq_right (by omega)]
  conv => arg 1; unfold cycle
  repeat' first | (apply Or.inl; rfl) | (split <;> try omega)
  all_goals simp only [pattern, Nat.reduceEqDiff, false_or, true_and, false_and, or_false]
  all_goals simp only [w.early _ (show n-w.a < w.start+w.span by omega),
    w.early _ (show n-w.b < w.start+w.span by omega),
    w.early _ (show n-w.c < w.start+w.span by omega), head, cycle]
  all_goals grind (splits := 60)

private theorem fullPattern (n : Nat) (hn : w.start ≤ n) :
    pattern (w.g n) (w.g (n-w.a)) (w.g (n-w.b)) (w.g (n-w.c)) := by
  by_cases h : n < w.start+w.span
  · exact w.firstPattern n hn h
  obtain ⟨k,i,hi,rfl⟩ : ∃ k i, i < w.span ∧ n = w.start+(k+1)*w.span+i := by
    refine ⟨(n-(w.start+w.span))/w.span, (n-(w.start+w.span))%w.span,
      Nat.mod_lt _ w.span_pos, ?_⟩
    have hdiv := Nat.mod_add_div (n-(w.start+w.span)) w.span
    rw [Nat.succ_mul, Nat.mul_comm _ w.span]
    omega
  facts
  have ht := w.shifted k i 0 hi (by omega)
  rw [Nat.sub_zero, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at ht
  rw [ht]
  by_cases h0 : i < w.a-w.y
  · exact Or.inl (by rw [cycle, ite_eq_left h0])
  rw [w.shifted k i w.a hi (by omega), w.shifted k i w.b hi (by omega),
    w.shifted k i w.c hi (by omega)]
  exact w.tailPattern i hi

/-- At a 4 the move to a zero can come from the long move or from any
    representative in the prescribed window. -/
private theorem fourOption {S : Nat → Prop} (hs : w.core S)
    (n : Nat) (hn : w.start ≤ n) (hg : w.g n = 4) :
    ∃ d, S d ∧ d ≤ n ∧ w.g (n-d) = 0 := by
  facts
  by_cases h : n < w.start+w.span
  · rw [w.early n h, ite_eq_right (by omega)] at hg
    have hr : 2*w.a+w.b+w.x ≤ n ∧ n < 2*w.a+w.c := by
      unfold cycle at hg
      grind (splits := 20)
    rcases hs.2.2.2 with hl | hm
    · refine ⟨_,hl,by omega,?_⟩
      rw [g, ite_eq_left (by omega), head, ite_eq_left (by omega)]
    · obtain ⟨d,hd,lo,hi⟩ := hm (n-(2*w.a+w.b)) (by omega) (by omega)
      refine ⟨d,hd,by omega,?_⟩
      rw [g, ite_eq_left (by omega), head, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨k,i,hi,rfl⟩ : ∃ k i, i < w.span ∧ n = w.start+(k+1)*w.span+i := by
    refine ⟨(n-(w.start+w.span))/w.span, (n-(w.start+w.span))%w.span,
      Nat.mod_lt _ w.span_pos, ?_⟩
    have hdiv := Nat.mod_add_div (n-(w.start+w.span)) w.span
    rw [Nat.succ_mul, Nat.mul_comm _ w.span]
    omega
  have ht := w.shifted k i 0 hi (by omega)
  rw [Nat.sub_zero, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at ht
  rw [ht] at hg
  have hr : w.a-w.y+w.x+w.z ≤ i ∧ i < w.a ∧ w.span = w.b+w.c := by
    unfold cycle at hg
    grind (splits := 20)
  rcases hs.2.2.2 with hl | hm
  · refine ⟨_,hl,by omega,?_⟩
    rw [w.shifted k i _ hi (by omega), ite_eq_right (by omega), cycle,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · obtain ⟨d,hd,lo,hu⟩ := hm (i-(w.a-w.y)) (by omega) (by omega)
    refine ⟨d,hd,by omega,?_⟩
    rw [w.shifted k i _ hi (by omega), ite_eq_right (by omega), cycle,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]

theorem core_covers {S : Nat → Prop} (hs : w.core S) (n : Nat) : Covers S w.g n := by
  by_cases h : n < w.start
  · exact w.headCoverage hs n h
  have hp := w.fullPattern n (by omega)
  facts
  intro k hk
  by_cases h4 : w.g n = 4 ∧ k = 0
  · rw [h4.2]
    exact w.fourOption hs n (by omega) h4.1
  have : w.g (n-w.a) = k ∨ w.g (n-w.b) = k ∨ w.g (n-w.c) = k := by
    unfold pattern at hp
    omega
  rcases this with he|he|he
  · exact ⟨_,hs.1,by omega,he⟩
  · exact ⟨_,hs.2.1,by omega,he⟩
  · exact ⟨_,hs.2.2.1,by omega,he⟩

/-- Positive labels below the target need only the endpoints that have
    already become compulsory. Zero is handled separately. -/
theorem positive_options (n k : Nat) (hk : 0 < k) (hv : k < w.g n) :
    (w.a ≤ n ∧ w.g (n-w.a) = k) ∨
    (w.a+w.b ≤ n ∧ w.g (n-w.b) = k) ∨
    (w.start ≤ n ∧ w.g (n-w.c) = k) := by
  facts
  by_cases hn : n < w.start
  · rw [g, ite_eq_left hn] at hv
    rw [g, ite_eq_left (by omega), g, ite_eq_left (by omega)]
    unfold head at *
    grind (splits := 35)
  have hp := w.fullPattern n (by omega)
  unfold pattern at hp
  omega

end Params
end Band
