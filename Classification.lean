import Game
import Expansion
import Sharp

namespace Band.Params
variable (w : Params)

def triple (d : Nat) := d = w.a ∨ d = w.b ∨ d = w.c
def band (d : Nat) := d = w.a ∨ (w.b ≤ d ∧ d ≤ w.c)
def four (d : Nat) := w.triple d ∨ d = 2*w.a+w.b
def cutoff := if w.y ≤ w.x then w.a+w.c else 2*w.a+w.c

local macro "facts" : tactic => `(tactic| (
  have := Params.hx ‹Params›
  have := Params.hy ‹Params›
  have := Params.hz ‹Params›
  have := Params.ha ‹Params›
  have := Params.hb ‹Params›
  have := Params.hc ‹Params›
  have : (‹Params›).start = (‹Params›).a + (‹Params›).c := rfl))

theorem triple_pos (d : Nat) (hd : w.triple d) : 0 < d := by
  facts
  unfold triple at hd
  omega

theorem band_pos (d : Nat) (hd : w.band d) : 0 < d := by
  facts
  unfold band at hd
  omega

theorem four_pos (d : Nat) (hd : w.four d) : 0 < d := by
  facts
  unfold four triple at hd
  omega

theorem initial_zero {n : Nat} (hn : n < w.a) : w.g n = 0 := by
  rw [g, start, ite_eq_left (by omega), head, ite_eq_left hn]

/-- The first part of the losing set completely forces the required generators. -/
theorem force_core {S : Nat → Prop} (ha : ∀ d, S d → w.allowed d)
    (cover : ∀ n, n < w.cutoff → w.g n ≠ 0 → ∃ d, S d ∧ d ≤ n ∧ w.g (n-d) = 0) :
    w.core S := by
  facts
  have low : w.a+w.c ≤ w.cutoff := by unfold cutoff; split <;> omega
  have sz {d : Nat} (hd : S d) (h : d < 2*w.a+w.c) := (w.allowed_small h).mp (ha d hd)
  have early (n : Nat) (h : n < w.start) :
      w.g n = 0 ↔ n < w.a ∨ (2*w.a ≤ n ∧ n < w.b) := by
    rw [w.early_zero _ (by omega)]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨d,hd,hle,_⟩ := cover w.a (by omega) (by unfold Ne; rw [early _ (by omega)]; omega)
    have := sz hd (by omega)
    exact (show d = w.a by omega) ▸ hd
  · obtain ⟨d,hd,hle,he⟩ := cover w.b (by omega) (by unfold Ne; rw [early _ (by omega)]; omega)
    have := sz hd (by omega)
    rw [early _ (by omega)] at he
    exact (show d = w.b by omega) ▸ hd
  · obtain ⟨d,hd,hle,he⟩ := cover (w.start-1) (by omega) (by unfold Ne; rw [early _ (by omega)]; omega)
    have := sz hd (by omega)
    rw [early _ (by omega)] at he
    exact (show d = w.c by omega) ▸ hd
  · by_cases hl : S (2*w.a+w.b)
    · exact Or.inl hl
    right
    intro j hj hy
    have hcut : w.cutoff = 2*w.a+w.c := ite_eq_right (by omega)
    obtain ⟨d,hd,hle,he⟩ := cover (2*w.a+w.b+j) (by omega)
      (by unfold Ne; rw [w.early_zero _ (by omega)]; omega)
    have := sz hd (by omega)
    have : d ≠ 2*w.a+w.b := fun e => hl (e ▸ hd)
    rw [early _ (by omega)] at he
    exact ⟨d,hd,by omega,by omega⟩

theorem realizes (S : Nat → Prop) (pos : ∀ d, S d → 0 < d)
    (ha : ∀ d, S d → w.allowed d) (hc : w.core S) : sg S = w.g :=
  (sg_iff S pos w.g).mpr ⟨fun d hd => (w.allowed_iff d).mp (ha d hd), w.core_covers hc⟩

theorem outcome_iff (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) :
    (∀ n, sg S n = 0 ↔ w.g n = 0) ↔ ((∀ d, S d → w.allowed d) ∧ w.core S) := by
  constructor
  · intro hz
    obtain ⟨exc,cov⟩ := (sg_iff S pos (sg S)).mp rfl
    have ha : ∀ d, S d → w.allowed d := by
      intro d hd
      apply (w.allowed_iff_first d).mpr
      intro n hn he
      exact exc d hd n (((hz _).mpr he).trans ((hz _).mpr (w.initial_zero hn)).symm)
    refine ⟨ha, w.force_core ha ?_⟩
    intro n _ h
    have hn : sg S n ≠ 0 := fun he => h ((hz n).mp he)
    obtain ⟨d,hd,hp,he⟩ := cov n 0 (by omega)
    exact ⟨d,hd,hp,(hz _).mp he⟩
  · rintro ⟨ha,hc⟩ n
    rw [w.realizes S pos ha hc]

theorem sg_classification (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) :
    sg S = w.g ↔ ((∀ d, S d → w.allowed d) ∧ w.core S) := by
  exact ⟨fun h => (w.outcome_iff S pos).mp (by rw [h]; simp), fun ⟨ha,hc⟩ => w.realizes S pos ha hc⟩

theorem band_sg : sg w.band = w.g := by
  facts
  apply w.realizes _ w.band_pos
  · intro d hd
    unfold band at hd
    rw [w.allowed_small (by omega)]
    omega
  · unfold core mesh band
    refine ⟨by omega, by omega, by omega, Or.inr ?_⟩
    intro j hj hy
    exact ⟨w.b+j, by omega, by omega, by omega⟩

theorem rigidity (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) :
    (∀ n, sg S n = 0 ↔ sg w.band n = 0) ↔ sg S = sg w.band := by
  rw [w.band_sg, w.outcome_iff S pos, w.sg_classification S pos]

theorem four_sg : sg w.four = w.g := by
  facts
  apply w.realizes _ w.four_pos
  · intro d hd
    unfold four triple at hd
    rw [w.allowed_small (by omega)]
    omega
  · unfold core four triple
    exact ⟨by omega,by omega,by omega,Or.inl (by omega)⟩

theorem triple_sg (hy : w.y ≤ w.x) : sg w.triple = w.g := by
  facts
  apply w.realizes _ w.triple_pos
  · intro d hd
    unfold triple at hd
    rw [w.allowed_small (by omega)]
    omega
  · unfold core mesh triple
    exact ⟨by omega,by omega,by omega,Or.inr (by intro j hj hu; omega)⟩

theorem triple_iff : sg w.triple = sg w.band ↔ w.y ≤ w.x := by
  rw [w.band_sg]
  refine ⟨?_,w.triple_sg⟩
  intro he
  facts
  obtain ⟨_,_,_,_,h⟩ := (w.sg_classification w.triple w.triple_pos).mp he
  rcases h with h|h
  · unfold triple at h
    omega
  apply Nat.le_of_not_lt
  intro hxy
  obtain ⟨d,hd,hl,hu⟩ := h w.x (by omega) hxy
  unfold triple at hd
  omega

end Band.Params
