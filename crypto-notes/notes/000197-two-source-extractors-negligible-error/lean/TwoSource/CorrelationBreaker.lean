import TwoSource.CorrelationBreaker.LookAhead

/-!
# The correlation breaker (Theorem 9.3 and Appendix A)

Several evaluations run side by side, on sources `X j` and seeds `Y j`. We follow one of them, `i`, whose source has
high min-entropy and whose seed is uniform. Once it has taken the late string in a round where another evaluation takes
the early one, its state stays apart from the other's. For different advice there is always such a round.
-/

noncomputable section

namespace TwoSource

/-- **Definition 9.2.** A strong `(u, k, ε)`-correlation breaker with advice. Take `u + 1` evaluations whose sources are
independent of their seeds. If one of them has a source of min-entropy `k` and a uniform seed, then its output is
`ε`-close to uniform given all the seeds and all the outputs with other advice. -/
def IsCorrelationBreaker {α Seed Advice β : Type} [Finite Seed] [Nonempty Seed] [Finite β] [Nonempty β]
    (CB : α → Seed → Advice → β) (u k : ℕ) (ε : ℝ) : Prop :=
  ∀ (Ω : Type) (μ : Law Ω) (X : Ω → Fin (u + 1) → α) (Y : Ω → Fin (u + 1) → Seed) (advice : Fin (u + 1) → Advice)
    (J : Finset (Fin (u + 1))), μ.Indep X Y → μ.IsSource (X · 0) k → μ.map (Y · 0) = unif Seed →
    (∀ j ∈ J, advice j ≠ advice 0) → Apart μ (fun ω j => CB (X ω j) (Y ω j) (advice j)) 0 J Y ε

namespace FlipFlop

variable {Ω ι : Type} {n D w d r N e k k' : ℕ} {B : FlipFlop n D w d r} {μ : Law Ω} {X : Ω → ι → BitString n}
  {Y : Ω → ι → BitString D} {Q : Ω → ι → BitString w} {i : ι} {J J' : Finset ι} {δ : ℝ}

/-- The invariant of Appendix A.4. After some conversation, the right party knows all the states `Q`, the state of `i`
is apart from those in `J`, and its source and seed have `k` and `k'` bits of entropy left. -/
def Invariant (μ : Law Ω) (X : Ω → ι → BitString n) (Y : Ω → ι → BitString D) (i : ι) (e : ℕ)
    (Q : Ω → ι → BitString w) (J : Finset ι) (k k' : ℕ) (δ : ℝ) : Prop :=
  ∃ (τ : Type) (T : Ω → τ), Transcript μ X Y T ∧ Knows Y T Q ∧ Apart μ Q i J T δ ∧
    Unguessable μ (X · i) T k (2⁻¹ ^ e) ∧ Unguessable μ (Y · i) T k' (2⁻¹ ^ e)

/-- At the start nothing has been said, and the state is a prefix of a uniform seed. -/
theorem invariant_start (indep : μ.Indep X Y) (source : μ.IsSource (X · i) (k + e))
    (seed : μ.map (Y · i) = unif (BitString D)) (hk' : k' + e ≤ D) (hw : w ≤ D) :
    Invariant μ X Y i e (fun ω j => prefixOf w (Y ω j)) ∅ k k' 0 := by
  have uniform : μ.UniformGiven (Y · i) (fun _ => ()) 0 := Law.uniformGiven_iff.2 fun test => by
    rw [Law.ex_testFunction, Law.ex_const, ← seed, Law.pr_map, sub_self]
  refine ⟨Unit, fun _ => (), .empty indep, .compute fun _ (y : ι → _) j => prefixOf w (y j), ?_,
    .of_source source, ?_⟩
  · exact (uniform.map (fun _ => prefixOf w) fun _ => law_prefixOf hw).of_determined fun _ _ _ _ _ =>
      Prod.ext rfl (funext fun j => absurd j.2 (Finset.notMem_empty _))
  · simpa only [zero_add] using Unguessable.of_uniformGiven uniform hk'

/-- One round. The right party announces the states, and the left party the strings that the advice selects. -/
theorem Invariant.round [Fintype ι] (inv : Invariant μ X Y i e Q J (k + N * d) (k' + N * w) δ) (valid : B.Valid N e)
    (hN : Fintype.card ι ≤ N) (hk : w ≤ k) (hk' : 2 * w + 1 + N * w ≤ k') (b : ι → Bool)
    (hJ : ∀ j ∈ J', j ∈ J ∨ b i = true ∧ b j = false) :
    Invariant μ X Y i e (fun ω j => B.extY (Y ω j) (B.lookAhead (X ω j) (Q ω j) (b j))) J' k k'
      (3 * δ + 9 * 2⁻¹ ^ e + 3 * 2⁻¹ ^ e) := by
  obtain ⟨τ, T, h, knowsQ, apartQ, source, seed⟩ := inv
  let R (ω : Ω) (j : ι) := B.lookAhead (X ω j) (Q ω j) (b j)
  have apartR := (valid.lookAhead_apart hN h (source.mono (by have := valid.state_long; omega)) knowsQ apartQ b
    hJ).of_knows knowsQ
  have h₁ := h.sendRight knowsQ
  have knowsR : Knows X (fun ω => (T ω, Q ω)) R :=
    .compute fun (t : τ × (ι → _)) (x : ι → _) j => B.lookAhead (x j) (t.2 j) (b j)
  have seed₁ := seed.reveal Q hN
  have apartNext := h₁.symm.extract_apart valid.extY (by positivity) (J'.card_le_univ.trans hN) (seed₁.mono hk')
    knowsR apartR
  refine ⟨_, fun ω => ((T ω, Q ω), R ω), h₁.sendLeft knowsR, ?_, apartNext.of_knows knowsR, ?_, ?_⟩
  · exact .compute fun (t : _ × (ι → _)) (y : ι → _) j => B.extY (y j) (t.2 j)
  · exact (((h.component i).right knowsQ).unguessable source).reveal R hN
  · exact ((h₁.symm.component i).right knowsR).unguessable seed₁

/-- After `l` rounds, the state of `i` is apart from that of every evaluation that has taken the early string while `i`
took the late one. -/
theorem Valid.invariant [Fintype ι] (valid : B.Valid N e) (hN : Fintype.card ι ≤ N) (indep : μ.Indep X Y)
    (seed : μ.map (Y · i) = unif (BitString D)) (b : ι → ℕ → Bool) (l : ℕ)
    (source : μ.IsSource (X · i) (k + l * (N * d) + e)) (hD : k' + l * (N * w) + e ≤ D)
    (hk : w ≤ k) (hk' : 2 * w + 1 + N * w ≤ k') (hJ : ∀ j ∈ J, ∃ l' < l, b i l' = true ∧ b j l' = false) :
    Invariant μ X Y i e (fun ω j => B.state (X ω j) (Y ω j) (b j) l) J k k' (6 * (3 ^ l - 1) * 2⁻¹ ^ e) := by
  classical
  induction l generalizing k k' J with
  | zero =>
    obtain rfl : J = ∅ := Finset.eq_empty_of_forall_notMem (by simpa using hJ)
    rw [pow_zero, sub_self, mul_zero, zero_mul]
    exact invariant_start indep (source.mono (by omega)) seed (by omega) (by omega)
  | succ l ih =>
    rw [Nat.succ_mul] at source hD
    have before := ih (k := k + N * d) (k' := k' + N * w)
      (J := Finset.univ.filter fun j => ∃ l' < l, b i l' = true ∧ b j l' = false)
      (source.mono (by omega)) (by omega) (by omega) (by omega) fun j hj => (Finset.mem_filter.1 hj).2
    rw [show (6 * (3 ^ (l + 1) - 1) * 2⁻¹ ^ e : ℝ) = 3 * (6 * (3 ^ l - 1) * 2⁻¹ ^ e) + 9 * 2⁻¹ ^ e + 3 * 2⁻¹ ^ e by
      ring]
    refine before.round valid hN hk hk' (b · l) fun j hj => ?_
    obtain ⟨l', lt, late⟩ := hJ j hj
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
    exacts [.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, l', lt, late⟩), .inr late]

/-- Appendix A.5. States that are apart give outputs that are apart. -/
theorem Invariant.output {u : ℕ} (inv : Invariant μ X Y i e Q J k k' δ) (valid : B.Valid N e) (hu : J.card ≤ u)
    (hk : 2 * r + d + 1 + u * r ≤ k) :
    Apart μ (fun ω j => B.extOut (X ω j) (prefixOf d (Q ω j))) i J Y (δ + 3 * 2⁻¹ ^ e) := by
  obtain ⟨τ, T, h, known, apart, source, -⟩ := inv
  have prefixes : Apart μ (fun ω j => prefixOf d (Q ω j)) i J T δ := by
    have first := Law.UniformGiven.map apart (fun _ => prefixOf d) fun _ => law_prefixOf valid.seed_le_state
    exact first.comp fun z => (z.1, fun j : J => prefixOf d (z.2 j))
  exact Law.UniformGiven.comp (h.extract_apart valid.extOut (by positivity) hu (source.mono hk)
    (known.comp fun q j => prefixOf d (q j)) prefixes) fun ((_, y), outputs) => (y, outputs)

/-- **Theorem 9.3.** Each of the `2 a` rounds costs the source `(u + 1) d` bits and the seed `(u + 1) w` bits. -/
theorem Valid.isCorrelationBreaker {u a : ℕ} (valid : B.Valid (u + 1) e)
    (hD : 2 * w + 1 + (u + 1) * w + 2 * a * ((u + 1) * w) + e ≤ D) :
    IsCorrelationBreaker (B.output (a := a)) u (D + (u + 2) * r) (6 * 9 ^ a * 2⁻¹ ^ e) := by
  intro Ω μ X Y advice J indep source seed different
  have hd := valid.seed_le_state
  have cheaper : 2 * a * ((u + 1) * d) ≤ 2 * a * ((u + 1) * w) := by gcongr
  have others : J.card ≤ u := by
    simpa using Finset.card_le_card (show J ⊆ Finset.univ.erase 0 from fun j hj =>
      Finset.mem_erase.2 ⟨fun eq => different j hj (eq ▸ rfl), Finset.mem_univ _⟩)
  have final := valid.invariant (k := w + (u + 2) * r) (Fintype.card_fin _).le indep seed
    (fun j => withComplement (advice j)) (2 * a) (source.mono (by omega)) hD (by omega) le_rfl
    fun j hj => exists_late_round (different j hj)
  refine Law.UniformGiven.mono (final.output valid others (by have := valid.state_long; rw [add_mul u]; omega)) ?_
  have pos : (0 : ℝ) < 2⁻¹ ^ e := by positivity
  rw [pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
  linarith

end FlipFlop

end TwoSource
