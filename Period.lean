import Basic

namespace Band

/-- A shift valid from time t can be iterated any number of times. -/
private theorem iterate_shift {α : Sort _} {f : Nat → α} {t d : Nat}
    (h : ∀ n, t ≤ n → f (n+d) = f n) (n : Nat) (hn : t ≤ n) (k : Nat) :
    f (n+d*k) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]

/-- An earlier eventual period would propagate the known shift back by one place. -/
private theorem first_possible_start {α : Sort _} {f : Nat → α} {t d s p : Nat}
    (h : ∀ n, t ≤ n → f (n+d) = f n)
    (bad : f (t-1+d) ≠ f (t-1)) (hp : 0 < p)
    (hs : ∀ n, s ≤ n → f (n+p) = f n) : t ≤ s := by
  apply Classical.byContradiction
  intro hst
  apply bad
  calc
    _ = f (t-1+d+p) := (hs _ (by omega)).symm
    _ = f (t-1+p+d) := by rw [Nat.add_right_comm]
    _ = f (t-1+p) := h _ (by omega)
    _ = _ := hs _ (by omega)

namespace Params

variable (w : Params)

/-- The primitive period, common to the nim-sequence and its zero indicator. -/
def period : Nat := if w.y = w.z then 2*w.a-w.y else w.span

def outcomeStart : Nat := w.b + min w.y w.z

def grundyStart : Nat :=
  if w.y ≤ w.x then w.outcomeStart + w.a
  else 2*w.a+w.c-(w.y-(w.x+w.z))

private theorem bounds :
    0 < w.x ∧ 0 < w.y ∧ 0 < w.z ∧ w.a = w.x+w.y+w.z ∧
    w.b = 2*w.a+w.x ∧ w.c = w.b+w.y ∧ w.start = w.a+w.c ∧
    ((w.y < w.z ∧ w.period = w.a+w.b) ∨
     (w.y = w.z ∧ w.period = 2*w.a-w.y) ∨
     (w.z < w.y ∧ w.period = w.b+w.c)) := by
  refine ⟨w.hx, w.hy, w.hz, w.ha, w.hb, w.hc, rfl, ?_⟩
  unfold period span
  split
  · omega
  · split <;> omega

theorem period_pos : 0 < w.period := by
  have := w.bounds
  omega

/-- At y = z the span consists of two identical copies. -/
private theorem fold_cycle (n : Nat) :
    w.cycle (n % w.span) = w.cycle (n % w.period) := by
  have hb := w.bounds
  by_cases h : w.y = w.z
  · have h2 : w.span = w.period + w.period := by
      unfold span
      rw [ite_eq_left (by omega)]
      omega
    have hd : w.period ∣ w.span := ⟨2, by omega⟩
    rw [← Nat.mod_mod_of_dvd n hd]
    have hu := Nat.mod_lt n w.span_pos
    by_cases hl : n % w.span < w.period
    · rw [Nat.mod_eq_of_lt hl]
    have he : (n % w.span) % w.period = n % w.span - w.period := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [he]
    unfold cycle
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hi : n % w.span < w.b
    · rw [ite_eq_left hi, ite_eq_left (by omega)]
    rw [ite_eq_right hi]
    by_cases hj : n % w.span < w.b+w.z
    · rw [ite_eq_left hj, ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega)]
    rw [ite_eq_right hj, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
  · simp [period, h]

private theorem g_tail (n : Nat) (hn : w.start ≤ n) :
    w.g n =
      if 2*w.a+w.b+w.x ≤ n ∧ n < 2*w.a+w.c then 4
      else w.cycle ((n-w.start) % w.period) := by
  unfold g
  rw [ite_eq_right (by omega), w.fold_cycle]

private theorem zero_tail (n : Nat) (hn : w.start ≤ n) :
    w.g n = 0 ↔ w.cycle ((n-w.start) % w.period) = 0 := by
  have hb := w.bounds
  rw [w.g_tail n hn]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    unfold cycle
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    split <;> omega
  · rfl

private theorem grundy_tail (n : Nat) (hn : w.start ≤ n) (ht : w.grundyStart ≤ n) :
    w.g n = w.cycle ((n-w.start) % w.period) := by
  have hb := w.bounds
  rw [w.g_tail n hn]
  split
  · unfold grundyStart at ht
    rw [ite_eq_right (by omega)] at ht
    rw [Nat.mod_eq_of_lt (by omega)]
    unfold cycle
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    split <;> omega
  · rfl

private theorem cycle_zero (i : Nat) :
    w.cycle i = 0 ↔ i < w.a-w.y ∨
      (2*w.a-w.y ≤ i ∧ i < w.b) ∨
      (w.a+w.b ≤ i ∧ i < w.a+w.b+(w.a-w.y)) := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  unfold cycle
  repeat' split
  all_goals omega

/-- The longest zero interval is unique in the primitive block. -/
private theorem marker :
    ∃ j L, j+L ≤ w.period ∧
      (∀ i, j ≤ i → i < j+L → w.cycle i = 0) ∧
      (∀ r, r < w.period →
        (∀ i, r ≤ i → i < r+L → i < w.period → w.cycle i = 0) → r = j) := by
  have hb := w.bounds
  by_cases hy : w.y ≤ w.z
  · refine ⟨0, w.a-w.y, by omega, ?_, ?_⟩
    · intro i _ hi
      exact (w.cycle_zero i).mpr (.inl (by omega))
    intro r hr hz
    simp only [w.cycle_zero] at hz
    have h0 := hz r (by omega) (by omega) hr
    have h1 := hz (w.a-w.y)
    have h2 := hz w.b
    omega
  · refine ⟨2*w.a-w.y, w.x+w.y, by omega, ?_, ?_⟩
    · intro i h1 h2
      rw [w.cycle_zero]
      omega
    intro r hr hz
    simp only [w.cycle_zero] at hz
    have h0 := hz r (by omega) (by omega) hr
    have h1 := hz (w.a-w.y)
    have h2 := hz w.b
    have h3 := hz (w.a+w.b+(w.a-w.y))
    omega

/-- Moving a late occurrence of the marker by any eventual outcome period
must return to exactly the same residue. -/
private theorem period_dvd (s p : Nat)
    (h : ∀ n, s ≤ n → (w.g (n+p) = 0 ↔ w.g n = 0)) : w.period ∣ p := by
  obtain ⟨j, L, hj, hz, huniq⟩ := w.marker
  have hle : s ≤ s*w.period := Nat.le_mul_of_pos_right s w.period_pos
  let r := (j+p) % w.period
  have hr : r < w.period := Nat.mod_lt _ w.period_pos
  have he : r = j := by
    apply huniq r hr
    intro i hri hil hpi
    let n := w.start + (j+(i-r)) + s*w.period
    have hn : w.start ≤ n := by unfold n; omega
    have hs : s ≤ n := by unfold n; omega
    have hm := h n hs
    rw [w.zero_tail _ (by omega), w.zero_tail n hn] at hm
    have e1 : (n-w.start) % w.period = j+(i-r) := by
      unfold n
      rw [show w.start + (j+(i-r)) + s*w.period - w.start = j+(i-r) + s*w.period by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (n+p-w.start) % w.period = i := by
      rw [show n+p-w.start = (j+p+(i-r)) + s*w.period by unfold n; omega,
          Nat.add_mul_mod_self_right, ← Nat.mod_add_mod]
      change (r+(i-r)) % w.period = i
      rw [show r+(i-r) = i by omega, Nat.mod_eq_of_lt hpi]
    rw [e1, e2] at hm
    exact hm.mpr (hz _ (by omega) (by omega))
  have hd := Nat.mod_add_div (j+p) w.period
  unfold r at he
  rw [he] at hd
  exact ⟨(j+p) / w.period, (Nat.add_left_cancel hd).symm⟩

private theorem outcome_shift (n : Nat) (hn : w.outcomeStart ≤ n) :
    w.g (n+w.period) = 0 ↔ w.g n = 0 := by
  have hb := w.bounds
  unfold outcomeStart at hn
  rw [w.zero_tail _ (by omega)]
  by_cases ht : w.start ≤ n
  · rw [w.zero_tail _ ht, show n+w.period-w.start = n-w.start+w.period by omega,
        Nat.add_mod_right]
  rw [Nat.mod_eq_of_lt (by omega), w.cycle_zero]
  unfold g
  rw [ite_eq_left (by omega)]
  unfold head
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  repeat' split
  all_goals omega

private theorem outcome_bad :
    ¬(w.g (w.outcomeStart-1+w.period) = 0 ↔ w.g (w.outcomeStart-1) = 0) := by
  have hb := w.bounds
  unfold outcomeStart
  rw [w.zero_tail _ (by omega), Nat.mod_eq_of_lt (by omega), w.cycle_zero]
  unfold g
  rw [ite_eq_left (by omega)]
  unfold head
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  omega

private theorem grundy_shift (n : Nat) (hn : w.grundyStart ≤ n) :
    w.g (n+w.period) = w.g n := by
  have hb := w.bounds
  by_cases ht : w.start ≤ n
  · rw [w.grundy_tail _ (by omega) (by omega), w.grundy_tail n ht hn,
        show n+w.period-w.start = n-w.start+w.period by omega, Nat.add_mod_right]
  have hs := hn
  unfold grundyStart outcomeStart at hs
  split at hs
  · rw [w.grundy_tail _ (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold g
    rw [ite_eq_left (by omega)]
    unfold head cycle
    repeat' first | rfl | (rw [ite_eq_right (by omega)]) | (rw [ite_eq_left (by omega)])
  · omega

private theorem grundy_bad :
    w.g (w.grundyStart-1+w.period) ≠ w.g (w.grundyStart-1) := by
  have hb := w.bounds
  by_cases h : w.y ≤ w.x
  · have ht : w.grundyStart = w.b + min w.y w.z + w.a := by
      rw [grundyStart, ite_eq_left h, outcomeStart]
    rw [w.grundy_tail _ (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold g
    rw [ite_eq_left (by omega)]
    have hhead : w.head (w.grundyStart-1) = 3 := by
      unfold head
      repeat' rw [ite_eq_right (by omega)]
    rw [hhead]
    unfold cycle
    repeat' split
    all_goals omega
  · have ht : w.grundyStart = 2*w.a+w.c-(w.y-(w.x+w.z)) := by
      rw [grundyStart, ite_eq_right h]
    rw [w.grundy_tail _ (by omega) (by omega), w.g_tail _ (by omega),
        ite_eq_left (by omega),
        show w.grundyStart-1+w.period-w.start = w.grundyStart-1-w.start+w.period by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    unfold cycle
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    decide

/-- All onset and positive period pairs for the zero positions. -/
theorem outcome_period_iff (s p : Nat) :
    (0 < p ∧ ∀ n, s ≤ n → (w.g (n+p) = 0 ↔ w.g n = 0)) ↔
    (0 < p ∧ w.outcomeStart ≤ s ∧ w.period ∣ p) := by
  have h : ∀ n, w.outcomeStart ≤ n →
      (w.g (n+w.period) = 0) = (w.g n = 0) :=
    fun n hn => propext (w.outcome_shift n hn)
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨hp, ?_, w.period_dvd s p hs⟩
    apply first_possible_start (f := fun n => w.g n = 0) h _ hp
      (fun n hn => propext (hs n hn))
    exact fun e => w.outcome_bad (Iff.of_eq e)
  · rintro ⟨hp, hs, ⟨k, rfl⟩⟩
    exact ⟨hp, fun n hn =>
      Iff.of_eq (iterate_shift (f := fun i => w.g i = 0) h n (by omega) k)⟩

/-- All onset and positive period pairs for the full nim-sequence. -/
theorem grundy_period_iff (s p : Nat) :
    (0 < p ∧ ∀ n, s ≤ n → w.g (n+p) = w.g n) ↔
    (0 < p ∧ w.grundyStart ≤ s ∧ w.period ∣ p) := by
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨hp, first_possible_start w.grundy_shift w.grundy_bad hp hs, ?_⟩
    exact w.period_dvd s p fun n hn => by rw [hs n hn]
  · rintro ⟨hp, hs, ⟨k, rfl⟩⟩
    exact ⟨hp, fun n hn => iterate_shift w.grundy_shift n (by omega) k⟩

end Params
end Band
