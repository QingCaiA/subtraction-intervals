import Game

namespace Band

/-- Exact finite-prefix criterion for the set of zero positions. -/
theorem zero_prefix_iff (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) (g : Nat → Nat)
    (N : Nat) :
    (∀ n, n < N → (sg S n = 0 ↔ g n = 0)) ↔
    (∀ d, S d → ∀ n, n+d < N → g n = 0 → g (n+d) ≠ 0) ∧
    (∀ n, n < N → g n ≠ 0 → ∃ d, S d ∧ d ≤ n ∧ g (n-d) = 0) := by
  obtain ⟨exc,cov⟩ := (sg_iff S pos (sg S)).mp rfl
  constructor
  · intro h
    constructor
    · intro d hd n hnd hn he
      exact exc d hd n (((h _ hnd).mpr he).trans ((h n (by omega)).mpr hn).symm)
    · intro n hn hne
      have hs : sg S n ≠ 0 := fun he => hne ((h n hn).mp he)
      obtain ⟨d,hd,hle,he⟩ := cov n 0 (by omega)
      exact ⟨d,hd,hle,(h _ (by omega)).mp he⟩
  · rintro ⟨exclude,cover⟩ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      constructor
      · intro hs
        apply Classical.byContradiction
        intro hne
        obtain ⟨d,hd,hle,he⟩ := cover n hn hne
        have hp := pos d hd
        apply exc d hd (n-d)
        rw [Nat.sub_add_cancel hle, hs, (ih _ (by omega) (by omega)).mpr he]
      · intro hg
        apply Classical.byContradiction
        intro hne
        obtain ⟨d,hd,hle,he⟩ := cov n 0 (by omega)
        have hp := pos d hd
        apply exclude d hd (n-d) (by omega) ((ih _ (by omega) (by omega)).mp he)
        rw [Nat.sub_add_cancel hle,hg]

/-- If all earlier zero positions agree, losing the final zero option forces a new zero. -/
private theorem missing_option {S : Nat → Prop} {g : Nat → Nat} {N : Nat}
    (pos : ∀ d, S d → 0 < d) (pre : ∀ n, n < N → (sg S n = 0 ↔ g n = 0))
    (bad : ∀ d, S d → d ≤ N → g (N-d) ≠ 0) : sg S N = 0 := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨d,hd,hle,he⟩ := ((sg_iff S pos (sg S)).mp rfl).2 N 0 (by omega)
  have hp := pos d hd
  exact bad d hd hle ((pre _ (by omega)).mp he)

namespace Params
variable (w : Params)

private theorem sharpData :
    0 < w.x ∧ 0 < w.y ∧ 0 < w.z ∧ w.a = w.x+w.y+w.z ∧
    w.b = 2*w.a+w.x ∧ w.c = w.b+w.y ∧ w.start = w.a+w.c ∧ w.a < w.span := by
  refine ⟨w.hx,w.hy,w.hz,w.ha,w.hb,w.hc,rfl,?_⟩
  have := w.hx
  have := w.hb
  have := w.hc
  unfold span
  split <;> omega

/-- The three zero intervals before the end of the first exceptional window. -/
theorem early_zero (n : Nat) (hn : n < 2*w.a+w.c) :
    w.g n = 0 ↔ n < w.a ∨ (2*w.a ≤ n ∧ n < w.b) ∨
      (w.start ≤ n ∧ n < 2*w.a+w.b) := by
  have := w.sharpData
  unfold g
  split
  · unfold head
    repeat' split
    all_goals omega
  rw [Nat.mod_eq_of_lt (by omega)]
  unfold cycle
  split
  · omega
  split
  · omega
  rw [ite_eq_left (by omega)]
  split <;> omega

/-- Delete the last length-x window immediately below c. -/
def dropWindow (d : Nat) : Prop :=
  d = w.a ∨ (w.b ≤ d ∧ d < w.c-w.x) ∨ d = w.c

/-- Delete just the upper endpoint from the full interval. -/
def dropLast (d : Nat) : Prop := d = w.a ∨ (w.b ≤ d ∧ d < w.c)

private theorem no_early_collision (d : Nat) (hd : d = w.a ∨ (w.b ≤ d ∧ d ≤ w.c))
    (n : Nat) (hu : n+d < 2*w.a+w.c) (hz : w.g n = 0) : w.g (n+d) ≠ 0 := by
  have := w.sharpData
  rw [w.early_zero _ (by omega)] at hz
  rw [Ne, w.early_zero _ hu]
  omega

/-- For y > x the zero positions first change at Q - 1. -/
theorem dropWindow_sharp (h : w.x < w.y) :
    (∀ n, n < 2*w.a+w.c-1 → (sg w.dropWindow n = 0 ↔ w.g n = 0)) ∧
    sg w.dropWindow (2*w.a+w.c-1) = 0 ∧ w.g (2*w.a+w.c-1) ≠ 0 := by
  have := w.sharpData
  have hp : ∀ d, w.dropWindow d → 0 < d := by unfold dropWindow; intros; omega
  have hpre : ∀ n, n < 2*w.a+w.c-1 → (sg w.dropWindow n = 0 ↔ w.g n = 0) := by
    apply (zero_prefix_iff _ hp _ _).mpr
    constructor
    · intro d hd n hn
      unfold dropWindow at hd
      exact w.no_early_collision d (by omega) n (by omega)
    intro n hn hg
    rw [Ne, w.early_zero _ (by omega)] at hg
    unfold dropWindow
    by_cases h1 : n < 2*w.a
    · refine ⟨w.a, Or.inl rfl, by omega, ?_⟩
      rw [w.early_zero _ (by omega)]
      omega
    by_cases h2 : n < w.c
    · refine ⟨w.b, by omega, by omega, ?_⟩
      rw [w.early_zero _ (by omega)]
      omega
    by_cases h3 : n < w.start
    · refine ⟨w.c, by omega, by omega, ?_⟩
      rw [w.early_zero _ (by omega)]
      omega
    refine ⟨max w.b (n+1-w.b), by omega, by omega, ?_⟩
    rw [w.early_zero _ (by omega)]
    omega
  refine ⟨hpre, missing_option hp hpre ?_, ?_⟩
  · intro d hd hle
    unfold dropWindow at hd
    rw [Ne, w.early_zero _ (by omega)]
    omega
  · rw [Ne, w.early_zero _ (by omega)]
    omega

/-- Deleting c gives a first discrepancy at T - 1, even without y ≤ x. -/
theorem dropLast_sharp :
    (∀ n, n < w.start-1 → (sg w.dropLast n = 0 ↔ w.g n = 0)) ∧
    sg w.dropLast (w.start-1) = 0 ∧ w.g (w.start-1) ≠ 0 := by
  have := w.sharpData
  have hp : ∀ d, w.dropLast d → 0 < d := by unfold dropLast; intros; omega
  have hpre : ∀ n, n < w.start-1 → (sg w.dropLast n = 0 ↔ w.g n = 0) := by
    apply (zero_prefix_iff _ hp _ _).mpr
    constructor
    · intro d hd n hn
      unfold dropLast at hd
      exact w.no_early_collision d (by omega) n (by omega)
    intro n hn hg
    rw [Ne, w.early_zero _ (by omega)] at hg
    unfold dropLast
    by_cases h1 : n < 2*w.a
    · refine ⟨w.a, Or.inl rfl, by omega, ?_⟩
      rw [w.early_zero _ (by omega)]
      omega
    refine ⟨min n (w.c-1), by omega, by omega, ?_⟩
    rw [w.early_zero _ (by omega)]
    omega
  refine ⟨hpre, missing_option hp hpre ?_, ?_⟩
  · intro d hd hle
    unfold dropLast at hd
    rw [Ne, w.early_zero _ (by omega)]
    omega
  · rw [Ne, w.early_zero _ (by omega)]
    omega

end Params
end Band
