import OTCombiners.Conversation.Product
/-!
# If no item is heavy, the views are almost independent (Lemma 6.6)

Two independent views are almost always compatible, because one of them contains any given item only rarely. This stays
true if the other view is extended by a whole move, so one inequality gives both parts of the paper's lemma.
-/
noncomputable section
namespace OTCombiners
open Cryptography

variable {Item Val Msg Ann A B X Y : Type} {P : Memory Item Val} {θ : ℝ}

theorem Compatible.symm {a b : Memory Item Val} (h : Compatible P a b) : Compatible P b a := fun x hb ha => h x ha hb

/-- The union bound over the items of a fixed memory. -/
theorem pr_not_compatible_le (μ : Law X) (l : Memory Item Val) {G : X → Prop} {Q : X → Memory Item Val} (nonneg : 0 ≤ θ)
    (light : ∀ x ∉ items P, (μ.pr fun w => G w ∧ x ∈ items (Q w)) ≤ θ) :
    (μ.pr fun w => G w ∧ ¬ Compatible P l (Q w)) ≤ l.length * θ := by
  induction l with
  | nil => simp [Compatible]
  | cons e l ih =>
    obtain ⟨x, v⟩ := e
    have first : (μ.pr fun w => x ∉ items P ∧ G w ∧ x ∈ items (Q w)) ≤ θ := by
      by_cases h : x ∈ items P
      · simpa [h] using nonneg
      · simpa [h] using light x h
    refine (μ.pr_le_add fun w => ?_).trans ((add_le_add ih first).trans_eq (by simp [add_mul]))
    simp only [Compatible, items_cons, Set.mem_insert_iff]
    grind

/-- If no item is heavy among the compatible pairs of views, then none is much heavier in `α` itself. -/
theorem light_marginal {α : Law X} {β : Law Y} {QA : X → Memory Item Val} {QB : Y → Memory Item Val} {ζ : ℝ}
    (nonneg : 0 ≤ θ) (short : ∀ a ∈ α.support, (QA a).length * θ ≤ 1 / 2)
    (hζ : ζ = (α.prod β).pr fun v => Compatible P (QA v.1) (QB v.2)) (pos : 0 < ζ)
    (light : ∀ x ∉ items P,
      ((α.prod β).pr fun v => Compatible P (QA v.1) (QB v.2) ∧ (x ∈ items (QA v.1) ∨ x ∈ items (QB v.2))) ≤ θ * ζ)
    {x : Item} (hidden : x ∉ items P) : (α.pr fun a => x ∈ items (QA a)) ≤ 2 * θ := by
  classical
  -- Every view of the first party has many compatible partners.
  have partners (a) (ha : a ∈ α.support) : ζ / 2 ≤ β.pr fun b => Compatible P (QA a) (QB b) := by
    have clash := pr_not_compatible_le (α.prod β) (QA a) (G := fun v => Compatible P (QA v.1) (QB v.2))
      (Q := fun v => QB v.2) (mul_nonneg nonneg pos.le)
      fun x hx => (Law.pr_mono _ fun _ h => ⟨h.1, .inr h.2⟩).trans (light x hx)
    have split := (α.prod β).pr_le_add (E := fun v => Compatible P (QA v.1) (QB v.2))
      (F := fun v => Compatible P (QA v.1) (QB v.2) ∧ ¬ Compatible P (QA a) (QB v.2))
      (G := fun v => Compatible P (QA a) (QB v.2)) fun _ => by tauto
    have second : ((α.prod β).pr fun v => Compatible P (QA a) (QB v.2)) = β.pr fun b => Compatible P (QA a) (QB b) :=
      (Law.pr_prod _ _ _).trans (α.ex_const (β.pr fun b => Compatible P (QA a) (QB b)))
    linarith [mul_le_mul_of_nonneg_right (short a ha) pos.le]
  refine le_of_mul_le_mul_right (a := ζ / 2) (le_trans ?_ ((light x hidden).trans_eq (by ring))) (by positivity)
  rw [Law.pr_prod, Law.pr_eq, ← Law.ex_mul_const]
  refine α.ex_mono_support fun a ha => ?_
  split_ifs with h
  · simpa [h] using partners a ha
  · simpa using β.pr_nonneg _

namespace Conversation
variable {C : Conversation Item Val Msg Ann A B} {i : ℕ} {σ : History Item Val Msg Ann}

theorem Admissible.length_le_of_occurs (hC : C.Admissible) {p : Party} {a : PrivateView Item Val A B}
    (h : C.Occurs i σ p a) : (a.memory.length : ℝ) ≤ (C.t : ℝ) ^ 2 := by
  obtain ⟨w, -, rfl⟩ := h
  rw [pow_two]
  exact_mod_cast hC.length_memory_le i w p

/-- **Lemma 6.6.** Suppose that no item is heavy at `σ`. Given a good state with that history, the state is still good
after the next move, and the mover's secret and result are independent of the other secret, up to `4 / t²` in all. -/
theorem Admissible.regular (hC : C.Admissible) (large : 2 ≤ C.t)
    (occurs : 0 < C.runs.pr fun w => GoodAt σ (C.state i w)) (light : ∀ x, ¬ C.Heavy (C.state i) σ x) :
    ∃ (α : Law (A ⊕ B)) (β : Law ((A ⊕ B) × Msg)), ∀ F,
      ((α.prod β).pr F - 4 / (C.t : ℝ) ^ 2) * C.runs.pr (fun w => GoodAt σ (C.state i w)) ≤
        C.runs.pr fun w => GoodAt σ (C.state i w) ∧ Good σ.published (C.afterMove (C.state i w) w) ∧
          F (secretOf (C.mover σ).other w.1, secretOf (C.mover σ) w.1, (C.nextMove (C.state i w) w.1).run w.2) := by
  have two : (2 : ℝ) ≤ C.t := by exact_mod_cast large
  have pos : (0 : ℝ) < C.t := by linarith
  obtain ⟨α, β, c, nonneg, occursA, occursB, product⟩ := hC.product (C.mover σ) occurs
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (α.prod β).pr fun v => Compatible σ.published v.1.memory v.2.1.memory := ⟨_, rfl⟩
  have total : C.runs.pr (fun w => GoodAt σ (C.state i w)) = c * ζ := by
    simpa only [and_true, hζ] using product (fun _ _ _ => True) fun _ _ _ _ _ => rfl
  have cpos : 0 < c := nonneg.lt_of_ne' fun zero => by simp [total, zero] at occurs
  -- No item is likely under `α`.
  have rare {x} (hidden : x ∉ items σ.published) : (α.pr fun a => x ∈ items a.memory) ≤ 2 * (1 / (C.t : ℝ) ^ 4) := by
    refine light_marginal (α := α) (β := β) (QA := (·.memory)) (QB := (·.1.memory)) (by positivity) (fun a ha => ?_) hζ
      (pos_of_mul_pos_right (total ▸ occurs) nonneg) (fun x hidden => ?_) hidden
    · rw [mul_one_div, div_le_iff₀ (by positivity)]
      have square : (2 : ℝ) ≤ (C.t : ℝ) ^ 2 := by nlinarith only [two]
      nlinarith only [square, hC.length_le_of_occurs (occursA a ha)]
    · refine le_of_mul_le_mul_left ?_ cpos
      rw [← product (fun a b _ => x ∈ items a.memory ∨ x ∈ items b.memory) fun _ _ _ _ _ => rfl, mul_left_comm,
        ← total]
      exact (Law.pr_mono _ fun w h => ⟨h.1, h.2.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩).trans
        (not_lt.1 fun h => light x ⟨hidden, h⟩)
  -- So the mover's memory, even after the next move, is almost always compatible with it.
  let program (b : PrivateView Item Val A B) := b.secret.elim C.moveA C.moveB σ b.memory
  have clash : ((α.prod β).pr fun v =>
      ¬ Compatible σ.published v.1.memory (v.2.1.memory ++ (program v.2.1).trace v.2.2)) ≤ 4 / (C.t : ℝ) ^ 2 := by
    rw [Law.pr_prod']
    refine β.ex_le_const_support fun b hb => ?_
    have short : (((program b.1).trace b.2).length : ℝ) ≤ C.t := by
      obtain ⟨w, -, e⟩ := occursB b hb
      have few := hC.touches w.1 (C.mover σ) σ b.1.memory
      rw [move_eq, show secretOf (C.mover σ) w.1 = b.1.secret from congrArg (·.secret) e] at few
      exact_mod_cast few.length_trace_le b.2
    calc _ ≤ _ := α.pr_mono fun a h => ⟨trivial, fun h' => h h'.symm⟩
      _ ≤ _ := pr_not_compatible_le α (b.1.memory ++ (program b.1).trace b.2) (P := σ.published) (G := fun _ => True)
        (Q := (·.memory)) (θ := 2 * (1 / (C.t : ℝ) ^ 4)) (by positivity) fun x hx => by simpa using rare hx
      _ ≤ 2 * (C.t : ℝ) ^ 2 * (2 * (1 / (C.t : ℝ) ^ 4)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [List.length_append, Nat.cast_add]
        nlinarith only [short, two, hC.length_le_of_occurs (occursB b hb)]
      _ = _ := by field_simp; ring
  refine ⟨α.map (·.secret), β.map fun b => (b.1.secret, (program b.1).run b.2), fun F => ?_⟩
  -- A move that stays compatible does not look up the other party's private items.
  have transfer := product (fun a b ω => Compatible σ.published a.memory (b.memory ++ (program b).trace ω) ∧
      F (a.secret, b.secret, (program b).run ω)) fun a b => dependsOn_of_imp fun ω ω' same h => by
    have trace : (program b).trace ω' = (program b).trace ω := QueryAlg.trace_congr fun x asked =>
      same x fun ⟨mine, hidden⟩ => hidden (h.1 x mine (by simp [mem_items_trace, asked]))
    simpa only [trace, QueryAlg.run_eq_of_trace_eq trace] using h
  have split := (α.prod β).pr_le_add (E := fun v => F (v.1.secret, v.2.1.secret, (program v.2.1).run v.2.2))
    (F := fun v => Compatible σ.published v.1.memory v.2.1.memory ∧
      Compatible σ.published v.1.memory (v.2.1.memory ++ (program v.2.1).trace v.2.2) ∧
      F (v.1.secret, v.2.1.secret, (program v.2.1).run v.2.2))
    (G := fun v => ¬ Compatible σ.published v.1.memory (v.2.1.memory ++ (program v.2.1).trace v.2.2))
    fun _ h => (em _).imp_left fun after => ⟨fun x ha hb => after x ha (by simp [hb]), after, h⟩
  refine le_trans (le_trans ?_ transfer.ge) (Law.pr_mono _ ?_)
  · rw [Law.map_prod_map, Law.pr_map, total, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right (by linarith) (hζ ▸ Law.pr_nonneg _ _))
      (mul_le_of_le_one_right (Law.pr_nonneg _ _) (hζ ▸ Law.pr_le_one _ _))) nonneg
  · rintro w ⟨⟨rfl, good⟩, h⟩
    refine ⟨⟨rfl, good⟩, ?_⟩
    rw [good_iff_compatible (C.mover (C.state i w).history)]
    simpa [afterMove, nextMove, move_eq, program, privateView] using h

end Conversation
end OTCombiners
