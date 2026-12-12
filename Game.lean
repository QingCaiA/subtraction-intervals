import Coverage

namespace Band

def IsMex (P : Nat → Prop) (m : Nat) : Prop :=
  ¬P m ∧ ∀ k, k < m → P k

private theorem leastMissing (P : Nat → Prop) (n : Nat) (h : ¬P n) :
    ∃ m, IsMex P m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ht : ∀ k, k < n → P k
    · exact ⟨n,h,ht⟩
    apply Classical.byContradiction
    intro hnone
    apply ht
    intro k hk
    exact Classical.byContradiction fun hmiss => hnone (ih k hk hmiss)

open Classical in
noncomputable def mex (P : Nat → Prop) : Nat :=
  if h : ∃ m, IsMex P m then h.choose else 0

private theorem mex_ok (P : Nat → Prop) (n : Nat) (h : ¬P n) :
    IsMex P (mex P) := by
  have he := leastMissing P n h
  unfold mex
  rw [dite_eq_left he]
  exact he.choose_spec

/-- The normal-play, no-overshoot recursion. A move must remove at least one. -/
noncomputable def sg (S : Nat → Prop) (n : Nat) : Nat :=
  mex (fun k => ∃ d, S d ∧ ∃ _h : 0 < d ∧ d ≤ n, sg S (n-d) = k)
termination_by n
decreasing_by omega

private theorem sgAux (S : Nat → Prop) (n : Nat) :
    sg S n ≤ n ∧ IsMex (fun k => ∃ d, S d ∧ ∃ _h : 0 < d ∧ d ≤ n, sg S (n-d) = k) (sg S n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have miss : ¬∃ d, S d ∧ ∃ _h : 0 < d ∧ d ≤ n, sg S (n-d) = n := by
      rintro ⟨d,_,h,he⟩
      have := (ih (n-d) (by omega)).1
      omega
    have ok := mex_ok (fun k => ∃ d, S d ∧ ∃ _h : 0 < d ∧ d ≤ n, sg S (n-d) = k) n miss
    rw [← sg] at ok
    exact ⟨Nat.le_of_not_lt fun h => miss (ok.2 _ h),ok⟩

/-- The recursive sequence is specified by exclusion and coverage. -/
theorem sg_iff (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) (g : Nat → Nat) :
    sg S = g ↔
    (∀ d, S d → ∀ n, g (n+d) ≠ g n) ∧ (∀ n, Covers S g n) := by
  constructor
  · rintro rfl
    constructor
    · intro d hd n he
      apply (sgAux S (n+d)).2.1
      exact ⟨d,hd,⟨pos d hd,by omega⟩, by rw [Nat.add_sub_cancel,he]⟩
    · intro n k hk
      obtain ⟨d,hd,h,he⟩ := (sgAux S n).2.2 _ hk
      exact ⟨d,hd,h.2,he⟩
  · rintro ⟨exc,cov⟩
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have ok := (sgAux S n).2
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        intro h
        obtain ⟨d,hd,hp,he⟩ := ok.2 _ h
        apply exc d hd (n-d)
        rw [Nat.sub_add_cancel hp.2, ← he, ih _ (by omega)]
      · apply Nat.le_of_not_lt
        intro h
        obtain ⟨d,hd,hle,he⟩ := cov n _ h
        have hp := pos d hd
        exact ok.1 ⟨d,hd,⟨hp,hle⟩,(ih _ (by omega)).trans he⟩

end Band
