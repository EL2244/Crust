import RigidMatrices.Checking.Expressions

/-!
# Putting verifiers together

Adding two expressions gives "and"; for "or", a guessed bit chooses which verifier is run. All quantifiers come from one construction,
`Checks.many_runs`: guess a table, and split the index into the number of a run and an index within that run.
-/

noncomputable section

namespace RigidMatrices

open Pairing Data

variable {Γ Δ : Type} [Context Γ] [Context Δ] {m : Slack} {T T' : Γ → ℕ} {P Q : Γ → Prop}

theorem Data.Below.mono {α : Type} [Data α] {x : α} {B B' : ℕ} (h : Below B x) (le : B ≤ B') : Below B' x :=
  fun k => (h k).trans le

theorem Data.Below.prod {α β : Type} [Data α] [Data β] {x : α} {y : β} {B B' : ℕ} (hx : Below B x) (hy : Below B' y) :
    Below (pairBound B B') (x, y) := fun k => pair_le_pairBound (hx k) (hy k)

namespace Checks

theorem congr (h : Checks m T P) (same : ∀ γ, Q γ ↔ P γ) : Checks m T Q :=
  (funext fun γ => propext (same γ) : Q = P) ▸ h

theorem mono (h : Checks m T' P) (le : AtMost m T T') : Checks m T P := by
  obtain ⟨F, b, c, hF, hb, complete, sound⟩ := h
  obtain ⟨d, le⟩ := le.absorb c
  exact ⟨F, b, d, hF, hb, complete, fun γ guess zero => sound γ guess fun x hx => zero x (hx.trans_le (le γ))⟩

theorem of_le (h : Checks m T' P) (le : ∀ γ, T' γ ≤ T γ) : Checks m T P :=
  h.mono ⟨0, fun γ => by have := le γ; simp; omega⟩

theorem of_polylog (h : Checks .polylog T P) : Checks m T P := by
  obtain ⟨F, b, c, hF, hb, complete, sound⟩ := h
  exact ⟨F, b, c, hF, hb, complete, fun γ guess zero => sound γ guess fun x hx =>
    zero x (hx.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (m.le_base _) c)))⟩

theorem of_expression {F : Environment → ℕ} (hF : Expression F)
    (same : ∀ γ guess x, F ⟨logOrder γ, Data.read γ, guess, x⟩ = 0 ↔ P γ) : Checks m T P :=
  ⟨F, _, 0, hF, .const 0, fun γ _ _ h => ⟨fun _ => 0, fun _ => le_rfl, fun x _ => (same γ _ x).2 h⟩,
    fun γ guess zero => (same γ guess 0).1 (zero 0 (by simp))⟩

/-- The second verifier may rely on what the first has checked. -/
theorem andThen {Q : ∀ γ, P γ → Prop} (hP : Checks m T P)
    (hQ : Checks m (fun x : Subtype P => T x.1) fun x => Q x.1 x.2) : Checks m T fun γ => ∃ h : P γ, Q γ h := by
  obtain ⟨F, b, c, hF, hb, complete, sound⟩ := hP
  obtain ⟨F', b', c', hF', hb', complete', sound'⟩ := hQ
  have first := hF.subst (input := fun s => s.input) (guess := fun s k => left (s.guess k))
    (fun _ h => h.input) (fun _ h => h.guess.left) .index
  have second := hF'.subst (input := fun s => s.input) (guess := fun s k => right (s.guess k))
    (fun _ h => h.input) (fun _ h => h.guess.right) .index
  refine ⟨_, _, c + c', first.add second, hb.pairBound hb', ?_, fun γ guess zero => ?_⟩
  · rintro γ B fits ⟨p, q⟩
    obtain ⟨g, le, zero⟩ := complete γ B fits p
    obtain ⟨g', le', zero'⟩ := complete' ⟨γ, p⟩ B fits q
    refine ⟨fun k => pair (g k) (g' k), fun k => pair_le_pairBound (le k) (le' k), fun x hx => ?_⟩
    simp only [left_pair, right_pair]
    exact Nat.add_eq_zero_iff.2 ⟨zero x hx, zero' x hx⟩
  · have p : P γ := sound γ (fun k => left (guess k)) fun x hx =>
      (Nat.add_eq_zero_iff.1 (zero x (hx.trans_le (m.mul_pow_le _ _ (by omega))))).1
    exact ⟨p, sound' ⟨γ, p⟩ (fun k => right (guess k)) fun x hx =>
      (Nat.add_eq_zero_iff.1 (zero x (hx.trans_le (m.mul_pow_le _ _ (by omega))))).2⟩

protected theorem or (hP : Checks m T P) (hQ : Checks m T Q) : Checks m T fun γ => P γ ∨ Q γ := by
  obtain ⟨F, b, c, hF, hb, complete, sound⟩ := hP
  obtain ⟨F', b', c', hF', hb', complete', sound'⟩ := hQ
  -- The left half of the first guessed word says which verifier is run.
  have choice := (Expression.const 0).guess.left
  have run {F : Environment → ℕ} (hF : Expression F) := hF.subst (input := fun s => s.input)
    (guess := fun s k => right (s.guess k)) (fun _ h => h.input) (fun _ h => h.guess.right) .index
  refine ⟨_, _, c + c', choice.ite_lt (.const 1) (run hF) (run hF'), (Tame.const 1).pairBound (hb.add hb'), ?_,
    fun γ guess zero => ?_⟩
  · rintro γ B fits (p | q)
    · obtain ⟨g, le, zero⟩ := complete γ B fits p
      exact ⟨fun k => pair 0 (g k), fun k => pair_le_pairBound (by omega) ((le k).trans (Nat.le_add_right _ _)),
        fun x hx => by simpa using zero x hx⟩
    · obtain ⟨g, le, zero⟩ := complete' γ B fits q
      exact ⟨fun k => pair 1 (g k), fun k => pair_le_pairBound le_rfl ((le k).trans (Nat.le_add_left _ _)),
        fun x hx => by simpa using zero x hx⟩
  · by_cases first : left (guess 0) < 1
    · exact .inl (sound γ (fun k => right (guess k)) fun x hx =>
        (ite_eq_left first).symm.trans (zero x (hx.trans_le (m.mul_pow_le _ _ (by omega)))))
    · exact .inr (sound' γ (fun k => right (guess k)) fun x hx =>
        (ite_eq_right first).symm.trans (zero x (hx.trans_le (m.mul_pow_le _ _ (by omega)))))

/-- A way to split an index into the number of a run and an index within the run. It may look at the input. -/
structure Schedule where
  (run step : ℕ → (ℕ → ℕ) → ℕ → ℕ)
  run_expression : Expression fun s => run s.logOrder s.input s.index
  step_expression : Expression fun s => step s.logOrder s.input s.index
  le : ∀ ν input x, run ν input x ≤ x ∧ step ν input x ≤ x

/-- Within the first `total` indices, the run `a` gets its first `steps` indices. -/
def Schedule.Covers (S : Schedule) (γ : Γ) (total a steps : ℕ) : Prop :=
  ∀ y < steps, ∃ x < total, S.run (logOrder γ) (Data.read γ) x = a ∧ S.step (logOrder γ) (Data.read γ) x = y

/-- The verifier guesses a table `t`, and runs the verifier of `R` on the inputs `δ γ t a` for many numbers `a`. -/
theorem many_runs {T' : Δ → ℕ} {R : Δ → Prop} (hR : Checks m T' R) (δ : Γ → (ℕ → ℕ) → ℕ → Δ)
    (word : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (hword : ∀ (t : Environment → ℕ → ℕ) A K, (∀ K, Expression K → Expression fun s => t s (K s)) → Expression A →
      Expression K → Expression fun s => word s.input (t s) (A s) (K s))
    (reads : ∀ γ t a, logOrder (δ γ t a) = logOrder γ ∧ Data.read (δ γ t a) = word (Data.read γ) t a)
    {b b' : ℕ → ℕ → ℕ} (hb : Tame b) (hb' : Tame b')
    (complete : ∀ γ B, Below B γ → P γ → ∃ t : ℕ → ℕ, (∀ k, t k ≤ b (logOrder γ) B) ∧
      ∀ a ≤ B, Below (b' (logOrder γ) B) (δ γ t a) ∧ R (δ γ t a))
    (sound : ∀ c', ∃ (S : Schedule) (c : ℕ), ∀ γ t, (∀ a, S.Covers γ ((T γ + 1) * m.base (logOrder γ) ^ c) a
      ((T' (δ γ t a) + 1) * m.base (logOrder γ) ^ c') → R (δ γ t a)) → P γ) : Checks m T P := by
  obtain ⟨F, bR, c', hF, hbR, completeR, soundR⟩ := hR
  obtain ⟨S, c, sound⟩ := sound c'
  -- The left halves of the guessed words are `t`, and the right halves are the guesses of all the runs.
  have all := hF.subst
    (input := fun s => word s.input (fun k => left (s.guess k)) (S.run s.logOrder s.input s.index))
    (guess := fun s k => right (s.guess (pair (S.run s.logOrder s.input s.index) k)))
    (fun _ h => hword _ _ _ (fun _ h => h.guess.left) S.run_expression h)
    (fun _ h => (S.run_expression.pair h).guess.right) S.step_expression
  refine ⟨_, _, c, all, hb.pairBound (hbR.comp (hb'.add .input)), fun γ B fits p => ?_, fun γ guess zero => ?_⟩
  · obtain ⟨t, le, runs⟩ := complete γ B fits p
    have guesses (a : ℕ) := completeR (δ γ t (min a B)) (b' (logOrder γ) B + B)
      ((runs _ (min_le_right a B)).1.mono (Nat.le_add_right _ _)) (runs _ (min_le_right a B)).2
    simp only [reads] at guesses
    choose g le' zero using guesses
    refine ⟨fun k => pair (t k) (g (left k) (right k)), fun k => pair_le_pairBound (le k) (le' _ _), fun x hx => ?_⟩
    have small := S.le (logOrder γ) (Data.read γ) x
    have := zero (S.run (logOrder γ) (Data.read γ) x) (S.step (logOrder γ) (Data.read γ) x) (by omega)
    simpa only [left_pair, right_pair, min_eq_left (small.1.trans hx)] using this
  · refine sound γ (fun k => left (guess k)) fun a covers => soundR _ (fun k => right (guess (pair a k))) ?_
    simp only [reads]
    intro y hy
    obtain ⟨x, hx, rfl, rfl⟩ := covers y hy
    exact zero x hx

/-- The case of a single run. -/
theorem one_run {T' : Δ → ℕ} {R : Δ → Prop} (hR : Checks m T' R) (δ : Γ → (ℕ → ℕ) → Δ)
    (word : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ)
    (hword : ∀ (t : Environment → ℕ → ℕ) K, (∀ K, Expression K → Expression fun s => t s (K s)) → Expression K →
      Expression fun s => word s.input (t s) (K s))
    (reads : ∀ γ t, logOrder (δ γ t) = logOrder γ ∧ Data.read (δ γ t) = word (Data.read γ) t)
    (cost : ∀ γ t, T' (δ γ t) = T γ) {b b' : ℕ → ℕ → ℕ} (hb : Tame b) (hb' : Tame b')
    (complete : ∀ γ B, Below B γ → P γ → ∃ t : ℕ → ℕ, (∀ k, t k ≤ b (logOrder γ) B) ∧
      Below (b' (logOrder γ) B) (δ γ t) ∧ R (δ γ t))
    (sound : ∀ γ t, R (δ γ t) → P γ) : Checks m T P :=
  hR.many_runs (fun γ t _ => δ γ t) (fun r t _ => word r t) (fun t _ K ht _ => hword t K ht)
    (fun γ t _ => reads γ t) hb hb'
    (fun γ B fits p => (complete γ B fits p).imp fun _ h => ⟨h.1, fun _ _ => h.2⟩)
    fun c => ⟨⟨fun _ _ _ => 0, fun _ _ x => x, .const 0, .index, by simp⟩, c,
      fun γ t run => sound γ t (run 0 fun y hy => ⟨y, cost γ t ▸ hy, rfl, rfl⟩)⟩

end Checks

end RigidMatrices
