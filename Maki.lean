import Classification

/-!
For Maki, arXiv:2612.03786v1, §4. The conjecture already has a period-five
counterexample. Here a single three-move family gives arbitrarily long
intervals in the difference intersection. All differences use addition
witnesses in the board, avoiding truncated subtraction.
-/

namespace Band

namespace Maki

/-- Membership in the family of positive move sets with P-set W. -/
def realizes (W S : Nat → Prop) : Prop :=
  (∀ d, S d → 0 < d) ∧ (∀ n, sg S n = 0 ↔ W n)

/-- A least element under inclusion. -/
def least (W S : Nat → Prop) : Prop :=
  realizes W S ∧ ∀ T, realizes W T → ∀ d, S d → T d

/-- M is the complement in the board of W − W. -/
def M (W : Nat → Prop) (d : Nat) : Prop :=
  ¬ ∃ n, W n ∧ W (n+d)

/-- Membership in (S − M) ∩ W. -/
def obstruction (W S : Nat → Prop) (n : Nat) : Prop :=
  W n ∧ ∃ d, M W d ∧ S (n+d)

def positivePart (W : Nat → Prop) (n : Nat) : Prop := 0 < n ∧ W n

def dual (S : Nat → Prop) (n : Nat) : Prop := 0 < n ∧ sg S n = 0

def reflexive (S : Nat → Prop) : Prop := dual (dual S) = S

private theorem zero_rule (S : Nat → Prop) (hp : ∀ d, S d → 0 < d) (n : Nat) :
    sg S n = 0 ↔ ¬ ∃ d, S d ∧ d ≤ n ∧ sg S (n-d) = 0 := by
  have h := (sg_iff S hp (sg S)).mp rfl
  constructor
  · rintro hn ⟨d,hd,hle,he⟩
    apply h.1 d hd (n-d)
    rw [Nat.sub_add_cancel hle, hn, he]
  · intro hn
    by_cases he : sg S n = 0
    · exact he
    exact False.elim (hn (h.2 n 0 (by omega)))

end Maki

namespace Params

open Maki
variable (w : Params)

/-- The prescribed P-set on the one-dimensional board. -/
def makiW (n : Nat) : Prop := w.g n = 0

private theorem initial {n : Nat} (hn : n ≤ w.a+w.b) :
    w.makiW n ↔ n < w.a ∨ (2*w.a ≤ n ∧ n < w.b) := by
  have := w.hx
  have := w.hy
  have := w.ha
  have := w.hb
  have := w.hc
  unfold makiW g head start
  rw [ite_eq_left (by omega)]
  repeat' split
  all_goals omega

/-- The explicit expansion set coincides with the complement of P-differences. -/
theorem maki_max_iff (d : Nat) : M w.makiW d ↔ w.allowed d := by
  constructor
  · intro h
    apply (w.allowed_iff_first d).mpr
    intro n hn he
    exact h ⟨n, (w.initial (by omega : n ≤ w.a+w.b)).mpr (Or.inl hn), he⟩
  · rintro h ⟨n, hn, he⟩
    exact (w.allowed_iff d).mp h n (Eq.trans he (Eq.symm hn))

private theorem maki_short {d : Nat} (hd : d ≤ w.c) :
    M w.makiW d ↔ d = w.a ∨ (w.b ≤ d ∧ d ≤ w.c) := by
  have := w.hx
  have := w.ha
  have := w.hc
  rw [w.maki_max_iff, w.allowed_small (by omega : d < 2*w.a+w.c)]
  omega

/-- Exact intersection in Maki's Conjecture 4.2 for the triple. -/
theorem maki_interval (n : Nat) :
    obstruction w.makiW w.triple n ↔ n ≤ w.y := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  constructor
  · rintro ⟨hw, d, hM, hs⟩
    unfold triple at hs
    have hd := (w.maki_short (by omega : d ≤ w.c)).mp hM
    have h0 := (w.initial (by omega : n ≤ w.a+w.b)).mp hw
    omega
  · intro hn
    refine ⟨(w.initial (by omega : n ≤ w.a+w.b)).mpr (Or.inl (by omega)),
      w.c-n, (w.maki_short (by omega : w.c-n ≤ w.c)).mpr (by omega), ?_⟩
    exact Or.inr (Or.inr (by omega))

private theorem forced_triple {S : Nat → Prop} (h : Maki.realizes w.makiW S)
    (d : Nat) (hd : w.triple d) : S d := by
  obtain ⟨ha,hb,hc,_⟩ := ((w.outcome_iff S h.1).mp h.2).2
  rcases hd with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- In the triple region the least realizing set exists, including when
competitors are infinite. -/
theorem triple_least (hy : w.y ≤ w.x) : least w.makiW w.triple := by
  refine ⟨⟨w.triple_pos, ?_⟩, fun _ h => w.forced_triple h⟩
  intro n
  rw [w.triple_sg hy]
  exact Iff.rfl

private theorem maki_dual_fails : ¬ Maki.realizes w.makiW (dual (positivePart w.makiW)) := by
  intro h
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  have hb := w.forced_triple h w.b (Or.inr (Or.inl rfl))
  have hc := w.forced_triple h w.c (Or.inr (Or.inr rfl))
  have hp : ∀ d, positivePart w.makiW d → 0 < d := fun _ hd => hd.1
  have hy : positivePart w.makiW w.y :=
    ⟨w.hy, w.initial_zero (by omega)⟩
  apply (sg_iff _ hp (sg (positivePart w.makiW))).mp rfl |>.1 w.y hy w.b
  rw [← w.hc, hc.2, hb.2]

/-- Failure of the unconditional conclusion discussed in Maki's Theorem 4.3. -/
theorem maki_not_reflexive : ¬ reflexive (positivePart w.makiW) := by
  intro h
  apply w.maki_dual_fails
  have hp : ∀ d, dual (positivePart w.makiW) d → 0 < d := fun _ hd => hd.1
  refine ⟨hp, ?_⟩
  intro n
  by_cases hn : 0 < n
  · have he := congrFun h n
    change (0 < n ∧ sg (dual (positivePart w.makiW)) n = 0) = (0 < n ∧ w.makiW n) at he
    simpa only [hn, true_and] using Iff.of_eq he
  · have := w.hx
    have := w.ha
    have hw := (w.initial (by omega : n ≤ w.a+w.b)).mpr (Or.inl (by omega))
    refine ⟨fun _ => hw, fun _ => (Maki.zero_rule _ hp n).mpr ?_⟩
    rintro ⟨d,hd,hle,_⟩
    have := hp d hd
    omega

/-- For each positive y we can take x=y and z=1. The least move set
violates the proposed necessity by the whole interval [0,y]. -/
theorem maki_examples (y : Nat) (hy : 0 < y) :
    ∃ p : Params, p.x = y ∧ p.y = y ∧ p.z = 1 ∧
      p.a = 2*y+1 ∧ p.b = 5*y+2 ∧ p.c = 6*y+2 ∧
      least p.makiW p.triple ∧
      (∀ n, obstruction p.makiW p.triple n ↔ n ≤ y) ∧
      ¬ reflexive (positivePart p.makiW) := by
  let p : Params :=
    ⟨2*y+1, 5*y+2, 6*y+2, y, y, 1, hy, hy, by omega, by omega, by omega, by omega⟩
  exact ⟨p,rfl,rfl,rfl,rfl,rfl,rfl,p.triple_least (Nat.le_refl _),p.maki_interval,
    p.maki_not_reflexive⟩

end Params
end Band
