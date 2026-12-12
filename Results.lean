import Prefixes
import Ward

namespace Band.Params
variable (w : Params)

/-- Every integer triple in the stated band has the given parametrization. -/
def ofABC (a b c : Nat) (hab : 2*a < b) (hbc : b < c) (hca : c < 3*a) : Params :=
  ⟨a,b,c,b-2*a,c-b,3*a-c,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Adding any given strictly interior move preserves outcomes
    exactly in the three-move region. -/
theorem interior_dichotomy (d : Nat) (hl : w.b < d) (hu : d < w.c) :
    (∀ n, sg (fun e => w.triple e ∨ e = d) n = 0 ↔ sg w.triple n = 0) ↔ w.y ≤ w.x := by
  have := w.hx
  have := w.ha
  have := w.hb
  have := w.hc
  let S := fun e => w.triple e ∨ e = d
  have pos : ∀ e, S e → 0 < e := by unfold S triple; intros; omega
  constructor
  · intro he
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨n,h1,h2⟩ := w.no_interior h d hl hu
    exact ((sg_iff _ pos _).mp rfl).1 d (Or.inr rfl) n
      (((he _).mpr h2).trans ((he _).mpr h1).symm)
  · intro hy
    have hs : sg S = w.g := by
      apply w.realizes _ pos
      · intro e h
        unfold S triple at h
        rw [w.allowed_small (by omega)]
        omega
      · unfold core mesh S triple
        exact ⟨by omega,by omega,by omega,Or.inr (by intro j hj hu; omega)⟩
    intro n
    change sg S n = 0 ↔ _
    rw [hs,w.triple_sg hy]

/-- Complete onset/shift classification, for every realization of the band. -/
theorem all_periods (S : Nat → Prop) (pos : ∀ d, S d → 0 < d)
    (h : (∀ d, S d → w.allowed d) ∧ w.core S) (s p : Nat) :
    ((0 < p ∧ ∀ n, s ≤ n → sg S (n+p) = sg S n) ↔
      0 < p ∧ w.grundyStart ≤ s ∧ w.period ∣ p) ∧
    ((0 < p ∧ ∀ n, s ≤ n → (sg S (n+p) = 0 ↔ sg S n = 0)) ↔
      0 < p ∧ w.outcomeStart ≤ s ∧ w.period ∣ p) := by
  rw [(w.sg_classification S pos).mpr h]
  exact ⟨w.grundy_period_iff s p,w.outcome_period_iff s p⟩

/-- Named three-move specialization with the selected-sums gcd and transient bound. -/
theorem ward_region (hy : w.y ≤ w.x) :
    sg w.triple = w.g ∧ 0 < w.period ∧ w.c ≠ w.a+w.b ∧
    w.grundyStart = w.outcomeStart + w.a ∧ 0 < w.outcomeStart ∧
    w.outcomeStart < w.b*w.c ∧
    (∀ s p, (0 < p ∧ ∀ n, s ≤ n → sg w.triple (n+p) = sg w.triple n) ↔
       0 < p ∧ w.grundyStart ≤ s ∧ w.period ∣ p) ∧
    (∀ s p, (0 < p ∧ ∀ n, s ≤ n → (sg w.triple (n+p) = 0 ↔ sg w.triple n = 0)) ↔
       0 < p ∧ w.outcomeStart ≤ s ∧ w.period ∣ p) ∧
    (w.period ∣ w.a+w.b ∨ w.period ∣ w.a+w.c ∨ w.period ∣ w.b+w.c) ∧
    w.period = Nat.gcd (if w.period ∣ w.a+w.b then w.a+w.b else 0)
      (Nat.gcd (if w.period ∣ w.a+w.c then w.a+w.c else 0)
        (if w.period ∣ w.b+w.c then w.b+w.c else 0)) := by
  rw [w.triple_sg hy]
  exact ⟨rfl,w.period_pos,w.ward_case_II.1,ite_eq_left hy,w.preperiod_bounds.1,
    w.flammenkamp_six.2.1,w.grundy_period_iff,w.outcome_period_iff,w.ward_case_II.2⟩

end Band.Params
