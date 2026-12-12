import Period

namespace Band.Params

variable (w : Params)

theorem nonadditive :
    0 < w.a ∧ w.a < w.b ∧ w.b < w.c ∧ w.c ≠ w.a+w.b := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  omega

/-- Both sequences have a transient. Their least starting times straddle c. -/
theorem preperiod_bounds :
    0 < w.outcomeStart ∧ w.outcomeStart ≤ w.c ∧
    w.c < w.grundyStart ∧ w.grundyStart < 2*w.c ∧ 2*w.c < w.b*w.c := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  have := Nat.mul_le_mul_right w.c (by omega : 3 ≤ w.b)
  unfold grundyStart outcomeStart
  split <;> omega

/-- At the transition the two relevant sums have co-prime multipliers. -/
theorem transition (h : w.y = w.z) :
    w.a+w.b = w.period*2 ∧ w.b+w.c = w.period*3 ∧
    w.period = Nat.gcd (w.a+w.b) (w.b+w.c) := by
  have := w.hx
  have := w.ha
  have := w.hb
  have := w.hc
  have hp : w.period = 2*w.a-w.y := ite_eq_left h
  have h₂ : w.a+w.b = w.period*2 := by omega
  have h₃ : w.b+w.c = w.period*3 := by omega
  refine ⟨h₂, h₃, ?_⟩
  rw [h₂, h₃, Nat.gcd_mul_left, show Nat.gcd 2 3 = 1 by decide, Nat.mul_one]

private theorem gap {p r u : Nat} (hr : p ∣ r) (hl : r < u) (hu : u < r+p) :
    ¬ p ∣ u := by
  intro hd
  have := Nat.le_of_dvd (by omega : 0 < u-r) (Nat.dvd_sub hd hr)
  omega

/-- Exactly which pair sums are divisible by the primitive period. -/
theorem selected_sums :
    (w.period ∣ w.a+w.b ↔ w.y ≤ w.z) ∧
    ¬ w.period ∣ w.a+w.c ∧
    (w.period ∣ w.b+w.c ↔ w.z ≤ w.y) := by
  have := w.hx
  have := w.hy
  have := w.hz
  have := w.ha
  have := w.hb
  have := w.hc
  by_cases h : w.y = w.z
  · obtain ⟨h₂,h₃,_⟩ := w.transition h
    have hd : w.period ∣ w.a+w.b := ⟨2,h₂⟩
    exact ⟨⟨fun _ => by omega, fun _ => hd⟩, gap hd (by omega) (by omega),
      ⟨fun _ => by omega, fun _ => ⟨3,h₃⟩⟩⟩
  by_cases hy : w.y ≤ w.z
  · have hx : w.period = w.a+w.b := by simp [period, span, h, hy]
    have hd : w.period ∣ w.a+w.b := hx ▸ Nat.dvd_refl _
    have hbc : ¬ w.period ∣ w.b+w.c := gap hd (by omega) (by omega)
    exact ⟨⟨fun _ => hy, fun _ => hd⟩, gap hd (by omega) (by omega),
      ⟨fun hab => (hbc hab).elim, fun _ => by omega⟩⟩
  · have hx : w.period = w.b+w.c := by simp [period, span, h, hy]
    have hsmall {u : Nat} (hpos : 0 < u) (hlt : u < w.period) : ¬ w.period ∣ u :=
      fun hd => (Nat.not_le.mpr hlt) (Nat.le_of_dvd hpos hd)
    exact ⟨⟨fun hd => (hsmall (by omega) (by omega) hd).elim, fun _ => by omega⟩,
      hsmall (by omega) (by omega), ⟨fun _ => by omega, fun _ => hx ▸ Nat.dvd_refl _⟩⟩

/-- Ward, Conjecture 1, Case II. A nonselected sum contributes zero to the gcd.
For the three-move application one needs the separate reduction to the endpoints. -/
theorem ward_case_II :
    w.c ≠ w.a+w.b ∧
    (w.period ∣ w.a+w.b ∨ w.period ∣ w.a+w.c ∨ w.period ∣ w.b+w.c) ∧
    w.period = Nat.gcd (if w.period ∣ w.a+w.b then w.a+w.b else 0)
      (Nat.gcd (if w.period ∣ w.a+w.c then w.a+w.c else 0)
        (if w.period ∣ w.b+w.c then w.b+w.c else 0)) := by
  obtain ⟨hab,hac,hbc⟩ := w.selected_sums
  refine ⟨w.nonadditive.2.2.2, ?_, ?_⟩
  · rw [hab,hbc]
    omega
  rw [ite_eq_right hac, Nat.gcd_zero_left]
  by_cases h : w.y = w.z
  · rw [ite_eq_left (hab.mpr (by omega)), ite_eq_left (hbc.mpr (by omega))]
    exact (w.transition h).2.2
  by_cases hy : w.y ≤ w.z
  · rw [ite_eq_left (hab.mpr hy), ite_eq_right (fun hd => by have := hbc.mp hd; omega),
        Nat.gcd_zero_right]
    simp [period, span, h, hy]
  · rw [ite_eq_right (fun hd => hy (hab.mp hd)), ite_eq_left (hbc.mpr (by omega)),
        Nat.gcd_zero_left]
    simp [period, span, h, hy]

/-- The outcome conditions of Flammenkamp, Vermutung 6, p. 6, in this region.
The exceptional period can divide exactly the first and last pair sums. -/
theorem flammenkamp_six :
    w.c ≠ w.a+w.b ∧ w.outcomeStart < w.b*w.c ∧
    (w.period ∣ w.a+w.b ∨ w.period ∣ w.a+w.c ∨ w.period ∣ w.b+w.c) ∧
    (w.period ≠ w.a+w.b → w.period ≠ w.a+w.c → w.period ≠ w.b+w.c →
      w.period ∣ w.a+w.b ∧ ¬ w.period ∣ w.a+w.c ∧ w.period ∣ w.b+w.c ∧
      w.period = Nat.gcd (w.a+w.b) (w.b+w.c)) := by
  have hb := w.preperiod_bounds
  refine ⟨w.ward_case_II.1, by omega, w.ward_case_II.2.1, ?_⟩
  intro ha _ hc
  have he : w.y = w.z := by
    by_cases he : w.y = w.z
    · exact he
    unfold period span at ha hc
    rw [ite_eq_right he] at ha hc
    split at ha <;> split at hc <;> omega
  obtain ⟨hab,hac,hbc⟩ := w.selected_sums
  exact ⟨hab.mpr (by omega), hac, hbc.mpr (by omega), (w.transition he).2.2⟩

end Band.Params
