import Recognition
import Maki

namespace Band.Params
variable (w : Params)

private theorem info :
    0 < w.x ∧ 0 < w.y ∧ 0 < w.z ∧ w.a = w.x+w.y+w.z ∧
    w.b = 2*w.a+w.x ∧ w.c = w.b+w.y ∧ w.start = w.a+w.c :=
  ⟨w.hx,w.hy,w.hz,w.ha,w.hb,w.hc,rfl⟩

/-- Agreement of outcomes through any heap forces all labels through that heap.
    No bound on the competing ruleset is required. -/
theorem prefix_rigidity (S : Nat → Prop) (pos : ∀ d, S d → 0 < d) (N : Nat) :
    (∀ n, n < N → (sg S n = 0 ↔ w.g n = 0)) ↔ ∀ n, n < N → sg S n = w.g n := by
  refine ⟨?_, fun h n hn => by rw [h n hn]⟩
  intro h
  have := w.info
  obtain ⟨exc,cov⟩ := (zero_prefix_iff S pos w.g N).mp h
  have ok (d : Nat) (hd : S d) (hD : d+w.a ≤ N) : w.allowed d :=
    (w.allowed_iff_first d).mpr fun i hi => exc d hd i (by omega) (w.initial_zero hi)
  have ha (hN : w.a < N) : S w.a := by
    obtain ⟨d,hd,hl,_⟩ := cov w.a hN (by rw [Ne,w.early_zero _ (by omega)]; omega)
    have he : d = w.a := by
      apply Nat.le_antisymm hl
      apply Nat.le_of_not_lt
      intro hlt
      exact exc d hd 0 (by omega) (w.initial_zero (by omega)) (w.initial_zero (by omega))
    exact he ▸ hd
  have hb (hN : w.a+w.b ≤ N) : S w.b := by
    obtain ⟨d,hd,hl,he⟩ := cov w.b (by omega) (by rw [Ne,w.early_zero _ (by omega)]; omega)
    have := (w.allowed_small (by omega : d < 2*w.a+w.c)).mp (ok d hd (by omega))
    rw [w.early_zero _ (by omega)] at he
    exact (show d = w.b by omega) ▸ hd
  have hc (hN : w.start < N) : S w.c := by
    obtain ⟨d,hd,hl,he⟩ := cov (w.start-1) (by omega)
      (by rw [Ne,w.early_zero _ (by omega)]; omega)
    have : d ≤ w.c := by
      apply Nat.le_of_not_lt
      intro hlt
      exact exc d hd (w.start-d) (by omega) (w.initial_zero (by omega)) (by
          rw [w.early_zero _ (by omega)]; omega)
    have := (w.allowed_small (by omega : d < 2*w.a+w.c)).mp (ok d hd (by omega))
    rw [w.early_zero _ (by omega)] at he
    exact (show d = w.c by omega) ▸ hd
  obtain ⟨sep,reach⟩ := (sg_iff S pos (sg S)).mp rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨d,hd,hl,he⟩ := reach n _ hlt
      have hp := pos d hd
      rw [ih _ (by omega) (by omega)] at he
      by_cases hv : n-d < w.a
      · have hz := w.initial_zero hv
        exact exc d hd (n-d) (by omega) hz (by rw [Nat.sub_add_cancel hl, ← he, hz])
      · apply (w.allowed_iff d).mp (ok d hd (by omega)) (n-d)
        rw [Nat.sub_add_cancel hl, he]
    · apply Nat.le_of_not_lt
      intro hlt
      have hk : 0 < sg S n := by
        have hnz : sg S n ≠ 0 := fun e => (by have := (h n hn).mp e; omega)
        omega
      have larger : w.a < n := by
        by_cases hle : n ≤ w.a
        · rw [g, ite_eq_left (by omega), head] at hlt
          split at hlt <;> try omega
          rw [ite_eq_left (by omega)] at hlt
          omega
        omega
      have opt : ∃ d, S d ∧ d ≤ n ∧ w.g (n-d) = sg S n := by
        rcases w.positive_options n _ hk hlt with he|he|he
        · exact ⟨_,ha (by omega),by omega,he.2⟩
        · exact ⟨_,hb (by omega),by omega,he.2⟩
        · exact ⟨_,hc (by omega),by omega,he.2⟩
      obtain ⟨d,hd,hl,he⟩ := opt
      have hp := pos d hd
      apply sep d hd (n-d)
      rw [Nat.sub_add_cancel hl, ih (n-d) (by omega) (by omega), he]

/-- At x < y the four-move and interval realizations have no common
    sub-realization. -/
theorem least_iff : (∃ S, Maki.least w.makiW S) ↔ w.y ≤ w.x := by
  refine ⟨?_,fun h => ⟨_,w.triple_least h⟩⟩
  rintro ⟨S,hs⟩
  have hband : Maki.realizes w.makiW w.band :=
    ⟨w.band_pos, by intro n; rw [w.band_sg]; exact Iff.rfl⟩
  have hfour : Maki.realizes w.makiW w.four :=
    ⟨w.four_pos, by intro n; rw [w.four_sg]; exact Iff.rfl⟩
  have eq : S = w.triple := by
    have := w.info
    funext d
    apply propext
    constructor
    · intro hd
      have h1 := hs.2 _ hband d hd
      have h2 := hs.2 _ hfour d hd
      unfold band at h1
      unfold four triple at h2
      unfold triple
      omega
    · obtain ⟨ha,hb,hc,_⟩ := ((w.outcome_iff S hs.1.1).mp hs.1.2).2
      rintro (rfl|rfl|rfl) <;> assumption
  apply w.triple_iff.mp
  rw [← eq, w.band_sg]
  exact (w.sg_classification _ hs.1.1).mpr ((w.outcome_iff _ hs.1.1).mp hs.1.2)

/-- Before the first missing window, the triple matches even when x < y. -/
theorem triple_break (hxy : w.x < w.y) :
    let n₀ := 2*w.a+w.b+w.x
    (∀ n, n < n₀ → sg w.triple n = w.g n) ∧ sg w.triple n₀ = 0 ∧ w.g n₀ = 4 := by
  dsimp
  have := w.info
  have pre : ∀ n, n < 2*w.a+w.b+w.x → (sg w.triple n = 0 ↔ w.g n = 0) := by
    apply (zero_prefix_iff _ w.triple_pos _ _).mpr
    constructor
    · intro d hd n _ hn he
      unfold triple at hd
      have ha := (w.allowed_small (by omega : d < 2*w.a+w.c)).mpr (by omega)
      exact (w.allowed_iff _).mp ha n (he.trans hn.symm)
    intro n hn hg
    rw [Ne,w.early_zero _ (by omega)] at hg
    by_cases h : n < 2*w.a
    · exact ⟨w.a, Or.inl rfl, by omega, w.initial_zero (by omega)⟩
    by_cases h2 : n < w.c ∨ 2*w.a+w.b ≤ n
    · refine ⟨w.b,Or.inr (Or.inl rfl),by omega,?_⟩
      rw [w.early_zero _ (by omega)]
      omega
    exact ⟨w.c, Or.inr (Or.inr rfl), by omega, w.initial_zero (by omega)⟩
  refine ⟨(w.prefix_rigidity _ w.triple_pos _).mp pre, ?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    obtain ⟨d,hd,hl,he⟩ := ((sg_iff _ w.triple_pos _).mp rfl).2 (2*w.a+w.b+w.x) 0 (by omega)
    have := w.triple_pos d hd
    have hz := (pre _ (by omega)).mp he
    unfold triple at hd
    rw [w.early_zero _ (by omega)] at hz
    omega
  · rw [g, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- Beyond the boundary every single strictly interior move changes even
    the outcome sequence of the bare triple. -/
theorem no_interior (hxy : w.x < w.y) (d : Nat) (hl : w.b < d) (hu : d < w.c) :
    ∃ n, sg w.triple n = 0 ∧ sg w.triple (n+d) = 0 := by
  have := w.info
  let j := max w.x (d-w.b)
  have hj : w.x ≤ j ∧ j < w.y ∧ d ≤ w.b+j ∧ w.b+j < d+w.x := by unfold j; omega
  let n := 2*w.a+w.b+j-d
  have hn : 2*w.a ≤ n ∧ n < w.b ∧ n+d = 2*w.a+w.b+j := by unfold n; omega
  have pre := (w.triple_break hxy).1
  refine ⟨n,?_,?_⟩
  · rw [pre n (by omega), w.early_zero _ (by omega)]
    omega
  · apply Classical.byContradiction
    intro h
    obtain ⟨e,he,hle,ht⟩ := ((sg_iff _ w.triple_pos _).mp rfl).2 (n+d) 0 (by omega)
    unfold triple at he
    rw [pre _ (by omega), w.early_zero _ (by omega)] at ht
    omega

end Band.Params
