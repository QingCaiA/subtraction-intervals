import Classification

namespace Band.Params

variable (w : Params)

/-- N observed outcomes, for heaps 0 through N-1, identify all nim-values
    among all positive rulesets whose moves are at most D. -/
def identifies (D N : Nat) : Prop :=
  ∀ S : Nat → Prop, (∀ d, S d → 0 < d ∧ d ≤ D) →
    (∀ n, n < N → (sg S n = 0 ↔ sg w.band n = 0)) → sg S = sg w.band

private theorem data :
    0 < w.x ∧ 0 < w.y ∧ 0 < w.z ∧ w.a = w.x+w.y+w.z ∧
    w.b = 2*w.a+w.x ∧ w.c = w.b+w.y ∧ w.start = w.a+w.c ∧ w.b < w.span := by
  refine ⟨w.hx,w.hy,w.hz,w.ha,w.hb,w.hc,rfl,?_⟩
  have := w.hx
  have := w.hy
  have := w.ha
  have := w.hc
  unfold span
  split <;> omega

private theorem needs_cut {D N : Nat} (hD : w.c ≤ D) (hr : w.identifies D N) :
    w.cutoff ≤ N := by
  have := w.data
  unfold identifies at hr
  rw [w.band_sg] at hr
  apply Nat.le_of_not_lt
  intro ht
  unfold cutoff at ht
  split at ht
  · obtain ⟨pre,he,hne⟩ := w.dropLast_sharp
    rw [hr w.dropLast (by unfold dropLast; intros; omega)
      (fun n hn => pre n (by omega))] at he
    exact hne he
  · obtain ⟨pre,he,hne⟩ := w.dropWindow_sharp (by omega)
    rw [hr w.dropWindow (by unfold dropWindow; intros; omega)
      (fun n hn => pre n (by omega))] at he
    exact hne he

/-- An unobserved forbidden shift can be adjoined to the band. -/
private theorem needs_shift {D N : Nat} (hD : w.c ≤ D) (hr : w.identifies D N)
    (d : Nat) (hp : 0 < d) (hd : d ≤ D)
    (ht : ∀ n, n < w.a → n+d < N → w.g (n+d) ≠ 0) : w.allowed d := by
  have := w.data
  by_cases h : d+w.a ≤ N
  · exact (w.allowed_iff_first d).mpr fun n hn => ht n hn (by omega)
  let S := fun e => w.band e ∨ e = d
  have bd : ∀ e, S e → 0 < e ∧ e ≤ D := by unfold S band; intros; omega
  have pos := fun e he => (bd e he).1
  unfold identifies at hr
  rw [w.band_sg] at hr
  obtain ⟨exc,cov⟩ := (zero_prefix_iff _ w.band_pos w.g N).mp (by rw [w.band_sg]; simp)
  have eq : sg S = w.g := by
    apply hr S bd
    apply (zero_prefix_iff _ pos _ _).mpr
    constructor
    · rintro e (he|rfl) n hn hg
      · exact exc e he n hn hg
      · exact ht _ (by omega) hn
    · intro n hn hg
      obtain ⟨e,he,hle,hg'⟩ := cov n hn hg
      exact ⟨e,Or.inl he,hle,hg'⟩
  exact ((w.sg_classification _ pos).mp eq).1 d (Or.inr rfl)

/-- A finite necessary and sufficient test for *each* move bound and sample length. -/
theorem identifies_iff (D N : Nat) (hD : w.c ≤ D) :
    w.identifies D N ↔ w.cutoff ≤ N ∧
      ∀ d, 0 < d → d ≤ D → (∀ n, n < w.a → n+d < N → w.g (n+d) ≠ 0) → w.allowed d := by
  refine ⟨fun hr => ⟨w.needs_cut hD hr,w.needs_shift hD hr⟩, ?_⟩
  rintro ⟨hc,ht⟩ S hb he
  rw [w.band_sg] at he ⊢
  have pos := fun d hd => (hb d hd).1
  obtain ⟨exc,cov⟩ := (zero_prefix_iff _ pos w.g N).mp he
  have ha : ∀ d, S d → w.allowed d :=
    fun d hd => ht d (pos d hd) (hb d hd).2 fun n hn h => exc _ hd _ h (w.initial_zero hn)
  exact w.realizes _ pos ha (w.force_core ha fun n hn => cov n (by omega))

theorem sufficient_length (D : Nat) (hD : w.c ≤ D) :
    w.identifies D (max w.cutoff (D+w.a)) := by
  rw [w.identifies_iff D _ hD]
  refine ⟨by omega, fun d _ hd ht => (w.allowed_iff_first d).mpr ?_⟩
  exact fun n hn => ht n hn (by omega)

theorem exact_at_c (N : Nat) : w.identifies w.c N ↔ w.cutoff ≤ N := by
  rw [w.identifies_iff _ _ (Nat.le_refl _)]
  refine ⟨And.left, fun h => ⟨h, fun d _ hd ht => (w.allowed_iff_first d).mpr ?_⟩⟩
  unfold cutoff at h
  intro n hn
  exact ht n hn (by split at h <;> omega)

/-- Move bounds attaining the a-symbol overhead. -/
def testBound (k : Nat) := 2*w.a+w.b+1+k*w.span

private theorem last_probe (k i : Nat) (hi : i < w.a) :
    w.g (i+w.testBound k) = 0 ↔ i+1 = w.a := by
  have := w.data
  unfold testBound g
  rw [ite_eq_right (by omega)]
  split
  · omega
  rw [show i+(2*w.a+w.b+1+k*w.span)-w.start = (w.a-w.y+1+i)+k*w.span by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  unfold cycle
  rw [ite_eq_right (by omega)]
  split
  · split <;> omega
  split
  · omega
  rw [ite_eq_left (by omega)]
  omega

theorem exact_at_testBound (k N : Nat) :
    w.identifies (w.testBound k) N ↔ w.testBound k+w.a ≤ N := by
  have := w.data
  have hb : w.testBound k = 2*w.a+w.b+1+k*w.span := rfl
  rw [w.identifies_iff _ _ (by omega)]
  constructor
  · rintro ⟨_,ht⟩
    apply Nat.le_of_not_lt
    intro h
    have ha := ht (w.testBound k) (by omega) (Nat.le_refl _) fun i hi hn => by
      rw [Ne,w.last_probe k i hi]
      omega
    exact (w.allowed_iff_first _).mp ha (w.a-1) (by omega)
      ((w.last_probe k _ (by omega)).mpr (by omega))
  · intro h
    refine ⟨by unfold cutoff; split <;> omega, fun d _ hd ht => (w.allowed_iff_first d).mpr ?_⟩
    exact fun n hn => ht n hn (by omega)

theorem unbounded_testBounds (B : Nat) : ∃ k, B < w.testBound k := by
  have := Nat.mul_le_mul_left B w.span_pos
  refine ⟨B, ?_⟩
  unfold testBound
  omega

end Band.Params
