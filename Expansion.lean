import Basic

namespace Band.Params

variable (w : Params)

/-- The entire set of shifts with no equal Grundy values, including the original moves.
The span used here need not be primitive. -/
def allowed (d : Nat) : Prop :=
  (w.b ≤ d ∧ d ≤ w.c) ∨ ∃ k : Nat,
    d = w.a + k*w.span ∨
    (w.y ≤ w.z ∧ d = w.c + k*w.span) ∨
    (w.z < w.y ∧ (d = 2*w.a+w.b+k*w.span ∨
        (w.b+w.z+k*w.span ≤ d ∧ d ≤ w.c+k*w.span)))

private theorem spanCases :
    (w.y ≤ w.z ∧ w.span = w.a+w.b) ∨ (w.z < w.y ∧ w.span = w.b+w.c) := by
  unfold span
  split <;> omega

private theorem plus_span_allowed {d : Nat} (hd : 2*w.a+w.c ≤ d) :
    w.allowed (d+w.span) ↔ w.allowed d := by
  have := w.spanCases
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  unfold allowed
  constructor
  · rintro (h | ⟨k,h⟩)
    · omega
    · cases k with
      | zero => rw [Nat.zero_mul] at h; omega
      | succ k =>
        rw [Nat.succ_mul] at h
        exact Or.inr ⟨k, by omega⟩
  · rintro (h | ⟨k,h⟩)
    · omega
    · refine Or.inr ⟨k+1, ?_⟩
      rw [Nat.succ_mul]
      omega

private def window (d : Nat) : Prop :=
  d = w.a ∨ (w.b ≤ d ∧ d ≤ w.c) ∨ d = 2*w.a+w.b ∨
  d = w.a+w.span ∨ d = w.c+w.span ∨ d = 2*w.a+w.b+w.span ∨
  (w.z < w.y ∧ w.b+w.z+w.span ≤ d ∧ d ≤ w.c+w.span)

private theorem window_iff {d : Nat} (hd : d < 2*w.a+w.c+w.span) :
    w.allowed d ↔ w.window d := by
  have := w.spanCases
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  unfold allowed window
  constructor
  · rintro (h | ⟨k,h⟩)
    · omega
    · cases k with
      | zero => rw [Nat.zero_mul] at h; omega
      | succ k =>
        rw [Nat.succ_mul] at h
        cases k with
        | zero => rw [Nat.zero_mul] at h; omega
        | succ k =>
          rw [Nat.succ_mul] at h
          cases k with
          | zero => rw [Nat.zero_mul] at h; omega
          | succ k => rw [Nat.succ_mul] at h; omega
  · intro h
    by_cases h0 : w.b ≤ d ∧ d ≤ w.c
    · exact Or.inl h0
    right
    by_cases h1 : d = w.a ∨ (w.z < w.y ∧ d = 2*w.a+w.b)
    · refine ⟨0, ?_⟩
      rw [Nat.zero_mul]
      omega
    by_cases h2 : d = 2*w.a+w.b+w.span ∧ w.y ≤ w.z
    · refine ⟨2, ?_⟩
      omega
    refine ⟨1, ?_⟩
    rw [Nat.one_mul]
    omega

theorem allowed_small {d : Nat} (hd : d < 2*w.a+w.c) :
    w.allowed d ↔ d = w.a ∨ (w.b ≤ d ∧ d ≤ w.c) ∨ d = 2*w.a+w.b := by
  have := w.spanCases
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  rw [w.window_iff (by omega : d < 2*w.a+w.c+w.span)]
  unfold window
  omega

private theorem zero_head {n : Nat}
    (h : n < w.a ∨ (2*w.a ≤ n ∧ n < w.b)) : w.g n = 0 := by
  have := w.hx
  have := w.ha
  have := w.hb
  have := w.hc
  unfold g start head
  rw [ite_eq_left (by omega)]
  repeat' split
  all_goals omega

private theorem zero_band {i k : Nat}
    (hi : i < w.a-w.y ∨ (2*w.a-w.y ≤ i ∧ i < w.b) ∨
      (w.z < w.y ∧ w.a+w.b ≤ i ∧ i < w.a+w.b+(w.a-w.y))) :
    w.g (w.start+i+k*w.span) = 0 := by
  have := w.spanCases
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  have ht : w.start = w.a+w.c := rfl
  have hk : k*w.span = 0 ∨ w.span ≤ k*w.span := by
    cases k with
    | zero => exact Or.inl (Nat.zero_mul _)
    | succ k => rw [Nat.succ_mul]; omega
  unfold g
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show w.start+i+k*w.span-w.start = i+k*w.span by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < w.span)]
  unfold cycle
  repeat' split
  all_goals omega

/-- A run of zeroes away from the origin bars a whole open interval of shifts.
The witness to a collision always lies in the first run. -/
private theorem separates {d l r : Nat}
    (hd : ∀ n, n < w.a → w.g (n+d) ≠ 0) (hlr : l < r)
    (h : ∀ j, l ≤ j → j < r → w.g j = 0) : d + w.a ≤ l ∨ r ≤ d := by
  by_cases hbad : d + w.a ≤ l ∨ r ≤ d
  · exact hbad
  exfalso
  have := w.ha
  have := w.hx
  apply hd (l-d) (by omega)
  exact h _ (by omega) (by omega)

private theorem necessary {d : Nat} (hu : d < 2*w.a+w.c+w.span)
    (hd : ∀ n, n < w.a → w.g (n+d) ≠ 0) : w.window d := by
  have := w.spanCases
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  have ht : w.start = w.a+w.c := rfl
  have hA := w.separates hd (l := 0) (r := w.a) (by omega)
    (fun _ _ hj => w.zero_head (Or.inl hj))
  have hB := w.separates hd (l := 2*w.a) (r := w.b) (by omega)
    (fun _ hi hj => w.zero_head (Or.inr ⟨hi,hj⟩))
  have hC (k : Nat) := w.separates hd (l := w.start+k*w.span)
    (r := 2*w.a+w.b+k*w.span) (by omega) (by
      intro j h1 h2
      let i := j-(w.start+k*w.span)
      have he : j = w.start+i+k*w.span := by unfold i; omega
      rw [he]
      exact w.zero_band (Or.inl (by omega)))
  have hD (k : Nat) := w.separates hd (l := 3*w.a+w.b+k*w.span)
    (r := 4*w.a+w.b-w.z+k*w.span) (by omega) (by
      intro j h1 h2
      let i := j-(w.start+k*w.span)
      have he : j = w.start+i+k*w.span := by unfold i; omega
      rw [he]
      exact w.zero_band (Or.inr (Or.inl (by omega))))
  have hC0 := hC 0
  have hC1 := hC 1
  have hD0 := hD 0
  have hD1 := hD 1
  simp only [Nat.zero_mul, Nat.one_mul] at hC0 hC1 hD0 hD1
  unfold window
  by_cases hzy : w.z < w.y
  · have hE := w.separates hd (l := 5*w.a+w.b-w.z)
      (r := 3*w.a+2*w.b) (by omega) (by
        intro j h1 h2
        let i := j-w.start
        have he : j = w.start+i+0*w.span := by rw [Nat.zero_mul]; unfold i; omega
        rw [he]
        exact w.zero_band (Or.inr (Or.inr (by rw [Nat.zero_mul] at he; omega))))
    omega
  · omega

private def residue (t : Nat) : Prop :=
  t = w.a ∨ (w.b ≤ t ∧ t ≤ w.c) ∨ (w.z < w.y ∧ t = 2*w.a+w.b)

private def stable (t : Nat) : Prop :=
  t = w.a ∨ t = w.c ∨
    (w.z < w.y ∧ (t = 2*w.a+w.b ∨ (w.b+w.z ≤ t ∧ t ≤ w.c)))

private theorem reduce_allowed {d : Nat} (h : w.allowed d) :
    ∃ t k : Nat, d = t+k*w.span ∧ w.residue t ∧ (k = 0 ∨ w.stable t) := by
  have := w.hc
  unfold residue stable
  rcases h with h | ⟨k,h⟩
  · exact ⟨d, 0, by simp, Or.inr (Or.inl h), Or.inl rfl⟩
  · exact ⟨d-k*w.span, k, by omega⟩

/-- Pointwise, the prefix and the tail each give a short list of possible runs.
For value 2 in the first run of twos the exceptional patch of fours excludes
an additional interval. -/
private def prefixRun (n v : Nat) : Prop :=
  (v = 0 ∧ (n < w.a ∨ (2*w.a ≤ n ∧ n < w.b))) ∨
  (v = 1 ∧ ((w.a ≤ n ∧ n < 2*w.a) ∨ (3*w.a ≤ n ∧ n < w.a+w.b))) ∨
  (v = 2 ∧ w.b ≤ n ∧ n < 3*w.a) ∨
  (v = 3 ∧ w.a+w.b ≤ n ∧ n < w.a+w.c)

private def tailRun (n i v : Nat) : Prop :=
  (v = 0 ∧ (i+w.y < w.a ∨ (2*w.a ≤ i+w.y ∧ i < w.b) ∨
    (w.a+w.b ≤ i ∧ i+w.y < 2*w.a+w.b))) ∨
  (v = 1 ∧ ((w.a ≤ i ∧ i+w.y < 2*w.a) ∨
    (w.b+w.z ≤ i ∧ i < w.a+w.b) ∨
    (2*w.a+w.b ≤ i ∧ i+w.y < 3*w.a+w.b))) ∨
  (v = 2 ∧ ((w.a ≤ i+w.y ∧ i < w.a ∧ i+w.y < w.a+w.x+w.z ∧
      (n < 2*w.a+w.b+w.x ∨ 2*w.a+w.c ≤ n)) ∨
    (w.b ≤ i ∧ i < w.b+w.z) ∨
    (2*w.a+w.b ≤ i+w.y ∧ i < 2*w.a+w.b))) ∨
  (v = 3 ∧ 3*w.a+w.b ≤ i+w.y) ∨
  (v = 4 ∧ w.a ≤ i+w.y ∧ i < w.a)

private theorem prefixRun_of {n : Nat} (hn : n < w.start) :
    w.prefixRun n (w.g n) := by
  have ht : w.start = w.a+w.c := rfl
  unfold g head prefixRun
  rw [ite_eq_left hn]
  repeat' split
  all_goals omega

set_option maxHeartbeats 1200000 in
private theorem tailRun_of {n : Nat} (hn : w.start ≤ n) :
    w.tailRun n ((n-w.start)%w.span) (w.g n) := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  have ht : w.start = w.a+w.c := rfl
  unfold g tailRun
  rw [ite_eq_right (by omega)]
  split
  · have := w.spanCases
    rw [Nat.mod_eq_of_lt (by omega : n-w.start < w.span)]
    omega
  · unfold cycle
    repeat' split
    all_goals omega

private theorem separate_prefix {n t v : Nat} (ht : w.residue t)
    (h : w.prefixRun n v) (h' : w.prefixRun (n+t) v) : False := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  unfold prefixRun at h h'
  unfold residue at ht
  omega

set_option maxHeartbeats 1000000 in
private theorem separate_tail {m n i j t v : Nat} (ht : w.residue t)
    (hi : i < w.span) (hj : j < w.span) (he : j = i+t ∨ j+w.span = i+t)
    (h : w.tailRun n i v) (h' : w.tailRun m j v) : False := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  have := w.spanCases
  unfold tailRun at h h'
  unfold residue at ht
  omega

set_option maxHeartbeats 1000000 in
private theorem separate_mixed {m n j t v : Nat}
    (hn : n < w.start) (hm : w.start ≤ m) (hj : j < w.span) (ht : w.residue t)
    (he : j+w.start = n+t ∨ j+w.start = n+t+w.span)
    (hk : m = n+t ∨ w.stable t)
    (h : w.prefixRun n v) (h' : w.tailRun m j v) : False := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  have := w.spanCases
  have hs : w.start = w.a+w.c := rfl
  unfold prefixRun at h
  unfold tailRun at h'
  unfold residue at ht
  unfold stable at hk
  omega

private theorem small_mod {s p : Nat} (hs : s < 2*p) :
    s%p = s ∨ s%p+p = s := by
  by_cases hp : s < p
  · exact Or.inl (Nat.mod_eq_of_lt hp)
  right
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : s-p < p)]
  omega

private theorem sufficient {d : Nat} (h : w.allowed d) (n : Nat) :
    w.g (n+d) ≠ w.g n := by
  obtain ⟨t,k,he,ht,hk⟩ := w.reduce_allowed h
  have hb : w.a ≤ t ∧ t < w.span ∧ w.start ≤ t+w.span := by
    have := w.hx
    have := w.hy
    have := w.hz
    have := w.ha
    have := w.hb
    have := w.hc
    have := w.spanCases
    unfold start
    unfold residue at ht
    omega
  intro heq
  by_cases hm : n+d < w.start
  · have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => rw [Nat.succ_mul] at he; omega
    rw [hk0, Nat.zero_mul, Nat.add_zero] at he
    have h' := w.prefixRun_of hm
    rw [heq, he] at h'
    exact w.separate_prefix ht (w.prefixRun_of (by omega : n < w.start)) h'
  have hm' : w.start ≤ n+d := by omega
  have h' := w.tailRun_of hm'
  rw [heq] at h'
  have hj := Nat.mod_lt (n+d-w.start) w.span_pos
  by_cases hn : w.start ≤ n
  · have hi := Nat.mod_lt (n-w.start) w.span_pos
    refine w.separate_tail ht hi hj ?_ (w.tailRun_of hn) h'
    rw [show n+d-w.start = (n-w.start+t)+k*w.span by omega,
        Nat.add_mul_mod_self_right, ← Nat.mod_add_mod]
    exact small_mod (by omega)
  · have hk' : n+d = n+t ∨ w.stable t := by
      rcases hk with h0 | h0
      · rw [h0, Nat.zero_mul, Nat.add_zero] at he
        exact Or.inl (by omega)
      · exact Or.inr h0
    have hn' : n < w.start := by omega
    refine w.separate_mixed hn' hm' hj ht ?_ hk' (w.prefixRun_of hn') h'
    have hmod : (n+d-w.start)%w.span = (n+t+w.span-w.start)%w.span := by
      rw [← Nat.add_mod_right (n+d-w.start) w.span,
          show (n+d-w.start)+w.span = n+t+w.span-w.start+k*w.span by omega,
          Nat.add_mul_mod_self_right]
    rw [hmod]
    have := small_mod (by omega : n+t+w.span-w.start < 2*w.span)
    omega

/-- To decide a candidate shift it suffices to compare with the first zero run. -/
theorem allowed_iff_first (d : Nat) : w.allowed d ↔ ∀ n, n < w.a → w.g (n+d) ≠ 0 := by
  constructor
  · intro h n hn
    have hd := w.sufficient h n
    rw [w.zero_head (Or.inl hn)] at hd
    exact hd
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h
    by_cases hu : d < 2*w.a+w.c+w.span
    · exact (w.window_iff hu).mpr (w.necessary hu h)
    have hs := w.span_pos
    have hr : 2*w.a+w.c ≤ d-w.span := by omega
    have hd : d-w.span+w.span = d := by omega
    rw [← hd, w.plus_span_allowed hr]
    apply ih _ (by omega)
    intro n hn
    rw [← w.g_add_span (n+(d-w.span)) (by omega), Nat.add_assoc, hd]
    exact h n hn

/-- The expansion set exactly matches the shifts separating all Grundy values. -/
theorem allowed_iff (d : Nat) : w.allowed d ↔ ∀ n, w.g (n+d) ≠ w.g n := by
  refine ⟨fun h => w.sufficient h, ?_⟩
  intro h
  apply (w.allowed_iff_first d).mpr
  intro n hn
  rw [← w.zero_head (Or.inl hn)]
  exact h n

end Band.Params
