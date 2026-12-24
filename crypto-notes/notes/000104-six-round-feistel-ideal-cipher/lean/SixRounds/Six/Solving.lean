import SixRounds.Six.Ideal
import Shared.Cryptography.Ideal.Basic

/-!
# Solving the equations gives a uniformly random solution

If every set of the equations has one that can wait, then the simulator orders them all. Solving them in reverse, it maps exactly
`N²` assignments to each one that satisfies one more equation.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] {M : ℕ}

/-- An equation with words substituted for its variables. -/
def Equation.eval (ω : Fin M → W) (e : Equation K (Formal W M)) : Equation K W :=
  (e.1.map (Formal.eval ω), e.2.map (Formal.eval ω))

/-- Each equation joins opposite sides, and its far side is independent of the equations after it. -/
def Triangular : List (Waiting K W M) → Prop
  | [] => True
  | w :: ws => Triangular ws ∧ (w.1.2.forward = !w.1.1.forward ∧ w.1.2.key = w.1.1.key) ∧
      Solves w.2.1 (movingOnly w.1 (ws.map (·.1)) 1 0) ∧ Solves w.2.2 (movingOnly w.1 (ws.map (·.1)) 0 1)

/-- Add the two words `a` to the far side of a waiting equation. -/
def nudge (w : Waiting K W M) (a : W × W) (ω : Fin M → W) : Fin M → W := ω + fun v => w.2.1 v • a.1 + w.2.2 v • a.2

variable {w : Waiting K W M} {ws : List (Waiting K W M)}

theorem eval_nudge (a : W × W) (ω : Fin M → W) (f : Formal W M) :
    f.eval (nudge w a ω) = f.eval ω + ((f.2 ⬝ᵥ w.2.1) • a.1 + (f.2 ⬝ᵥ w.2.2) • a.2) := by
  simp only [Formal.eval, nudge, dotProduct, Pi.add_apply, smul_add, Finset.sum_add_distrib, Finset.sum_smul, mul_smul, add_assoc]

theorem correct_eq (ω : Fin M → W) (s : Side K W) :
    correct w ω s = nudge w (w.1.2.outer.eval ω + s.outer, w.1.2.inner.eval ω + s.inner) ω :=
  funext fun _ => add_assoc ..

omit [AddCommGroup W] [Module F2 W] in
theorem solves_movingOnly {ℓ} {e : Equation K (Formal W M)} {rest a b} : Solves ℓ (movingOnly e rest a b) ↔
    e.2.outer.2 ⬝ᵥ ℓ = a ∧ e.2.inner.2 ⬝ᵥ ℓ = b ∧
      ∀ s, (s = e.1 ∨ ∃ e' ∈ rest, s = e'.1 ∨ s = e'.2) → s.outer.2 ⬝ᵥ ℓ = 0 ∧ s.inner.2 ⬝ᵥ ℓ = 0 := by
  rw [Solves, movingOnly, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_flatMap]
  simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
  exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s _ => by simp only [forall_eq_or_imp, forall_eq]

/-- A nudge moves the far side of its equation and no other side. -/
theorem Triangular.nudge (h : Triangular (w :: ws)) (a : W × W) (ω : Fin M → W) :
    w.1.eval (nudge w a ω) = (w.1.1.map (Formal.eval ω),
      ⟨!w.1.1.forward, w.1.1.key, w.1.2.outer.eval ω + a.1, w.1.2.inner.eval ω + a.2⟩) ∧
      ∀ w' ∈ ws, w'.1.eval (nudge w a ω) = w'.1.eval ω := by
  obtain ⟨-, opposed, h₁, h₂⟩ := h
  rw [solves_movingOnly] at h₁ h₂
  have fixed (s) (hs : s = w.1.1 ∨ ∃ e ∈ ws.map (·.1), s = e.1 ∨ s = e.2) :
      Side.map (Formal.eval (Six.nudge w a ω)) s = Side.map (Formal.eval ω) s := by
    simp [Side.map, eval_nudge, h₁.2.2 s hs, h₂.2.2 s hs]
  refine ⟨Prod.ext (fixed _ (.inl rfl)) (by simp [Equation.eval, Side.map, eval_nudge, opposed, h₁.1, h₁.2.1, h₂.1, h₂.2.1]),
    fun w' m => ?_⟩
  exact Prod.ext (fixed _ (.inr ⟨_, List.mem_map_of_mem m, .inl rfl⟩)) (fixed _ (.inr ⟨_, List.mem_map_of_mem m, .inr rfl⟩))

/-- The solver's queries are at the near sides of its solution. -/
theorem Triangular.asked (h : Triangular ws) (O) (ω₀ : Fin M → W) :
    (solve ω₀ ws).asked O = (ws.map fun w => (w.1.eval ((solve ω₀ ws).run O)).1.query).reverse := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [solve, QueryAlg.asked_bind, QueryAlg.run_bind, QueryAlg.asked, QueryAlg.run, correct_eq, List.map_cons,
      List.reverse_cons, (h.nudge _ _).1, ih h.1]
    congr 2
    exact List.map_congr_left fun w' m => by rw [(h.nudge _ _).2 w' m]

open Classical in
/-- **The solver outputs a uniformly random solution,** and one assignment in `N²ˡ` solves `l` equations. Compare Lemma
16.4(a). -/
theorem Triangular.solve_uniform [Finite W] (h : Triangular ws) (E : Cipher K W) (φ : (Fin M → W) → ℝ) :
    ((unif (Fin M → W)).ex fun ω₀ => φ ((solve ω₀ ws).run (oracleOf E))) =
      ((Nat.card W : ℝ) ^ 2) ^ ws.length * (unif (Fin M → W)).ex fun ω => if Agrees (ws.map (·.1.eval ω)) E then φ ω else 0 := by
  letI := Fintype.ofFinite W
  induction ws generalizing φ with
  | nil => simp [solve, Agrees]
  | cons w ws ih =>
    set g := fun ω => if Agrees ((w :: ws).map (·.1.eval ω)) E then φ ω else 0
    set fix := fun ω => correct w ω (across E (w.1.1.map (Formal.eval ω)))
    -- Of the `N²` nudges of an assignment, exactly one satisfies the new equation.
    have one (ω) : (if Agrees (ws.map (·.1.eval ω)) E then φ (fix ω) else 0) = ∑ a, g (Six.nudge w a ω) := by
      set s := across E (w.1.1.map (Formal.eval ω))
      have shape : s.forward = !w.1.1.forward ∧ s.key = w.1.1.key := by
        cases d : w.1.1.forward <;> simp [s, across, Side.opposite, Side.ofQuery, Side.map, d]
      have fits (a : W × W) : Agrees ((w :: ws).map (·.1.eval (Six.nudge w a ω))) E ↔
          a = (w.1.2.outer.eval ω + s.outer, w.1.2.inner.eval ω + s.inner) ∧ Agrees (ws.map (·.1.eval ω)) E := by
        rw [List.map_cons, List.map_congr_left (h.nudge a ω).2, (h.nudge a ω).1, Agrees, List.forall_mem_cons]
        refine and_congr_left fun _ => ⟨fun (e : s = _) => by simp [e, add_add_cancel_left], fun e => ?_⟩
        refine Side.ext shape.1 shape.2 ?_ ?_ <;> rw [e] <;> exact (add_add_cancel_left _ _).symm
      rw [Finset.sum_eq_single _ (fun a _ ne => ite_eq_right fun m => ne ((fits a).1 m).1) (by simp)]
      exact if_congr ((fits _).trans (and_iff_right rfl)).symm (congrArg φ (correct_eq ω s)) rfl
    have shift (a) : ((unif (Fin M → W)).ex fun ω => g (Six.nudge w a ω)) = (unif (Fin M → W)).ex g :=
      ex_unif_comp (law_add_right _) g
    simp only [solve, QueryAlg.run_bind, QueryAlg.run]
    refine (ih h.1 fun ω => φ (fix ω)).trans ?_
    rw [Law.ex_congr _ one, Law.ex_sum]
    simp only [shift, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.card_eq_fintype_card,
      List.length_cons, Nat.cast_mul]
    ring

/-! ## Ordering the equations -/

variable [DecidableEq K] [DecidableEq W]

/-- Every nonempty part of the system that names each of its chains from both sides has an equation that can wait. -/
def CanWait (es : List (Equation K (Formal W M))) : Prop :=
  ∀ part ⊆ es, (∀ e ∈ part, e.swap ∈ part) → part ≠ [] →
    ∃ e ∈ part, (∃ ℓ, Solves ℓ (movingOnly e (others e part) 1 0)) ∧ ∃ ℓ, Solves ℓ (movingOnly e (others e part) 0 1)

omit [AddCommGroup W] [Module F2 W]

theorem mem_others {e e' : Equation K (Formal W M)} {es} : e' ∈ others e es ↔ e' ∈ es ∧ e' ≠ e ∧ e' ≠ e.swap := by
  simp only [others, List.mem_filter, decide_eq_true_eq]

/-- If some equation can always wait, then the simulator sets aside every chain, in a triangular order. -/
theorem CanWait.schedule {gauss} (solver : IsSolver (M := M) gauss) {es : List (Equation K (Formal W M))} (h : CanWait es)
    (symm : ∀ e ∈ es, e.swap ∈ es) (opposed : ∀ e ∈ es, e.2.forward = !e.1.forward ∧ e.2.key = e.1.key) {m} (hm : es.length ≤ m) :
    Triangular (schedule gauss m es) ∧ ∀ e, e ∈ es ↔ ∃ w ∈ schedule gauss m es, e = w.1 ∨ e = w.1.swap := by
  induction m generalizing es with
  | zero => obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hm); simp [Six.schedule, Triangular]
  | succ m ih =>
    rw [Six.schedule]
    split
    next none =>
      obtain rfl : es = [] := by_contra fun ne => by
        obtain ⟨e, he, ⟨_, h₁⟩, _, h₂⟩ := h es (fun _ => id) symm ne
        exact List.find?_eq_none.1 none e he (decide_eq_true ⟨solver _ _ h₁, solver _ _ h₂⟩)
      simp [Triangular]
    next e found =>
      have he := List.mem_of_find?_eq_some found
      have solves := of_decide_eq_true (List.find?_some found :)
      have sub : others e es ⊆ es := fun _ m => (mem_others.1 m).1
      have shorter : (others e es).length < es.length := List.length_filter_lt_length_iff_exists.2 ⟨e, he, by simp⟩
      obtain ⟨triangular, covers⟩ := ih (es := others e es) (fun part s => h part (List.Subset.trans s sub))
        (fun e' m => by
          rw [mem_others] at m ⊢
          exact ⟨symm _ m.1, fun h => m.2.2 (congrArg Prod.swap h), fun h => m.2.1 (congrArg Prod.swap h)⟩)
        (fun _ m => opposed _ (sub m)) (by omega)
      have fewer {ℓ a b} (s : Solves ℓ (movingOnly e (others e es) a b)) :
          Solves ℓ (movingOnly e ((Six.schedule gauss m (others e es)).map (·.1)) a b) := by
        rw [solves_movingOnly] at s ⊢
        refine ⟨s.1, s.2.1, fun side m => s.2.2 side (m.imp_right fun ⟨e', m, eq⟩ => ⟨e', ?_, eq⟩)⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 m
        exact (covers _).2 ⟨w, hw, .inl rfl⟩
      refine ⟨⟨triangular, opposed e he, fewer solves.1, fewer solves.2⟩, fun e' => ?_⟩
      simp only [List.mem_cons, exists_eq_or_imp, ← covers, mem_others]
      have := symm e he
      clear * - this he
      grind

end SixRounds.Six
