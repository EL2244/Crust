import Shared.Cryptography.Ideal.Indifferentiability

/-!
# Indifferentiability is transitive

The first simulator runs on top of the second. Its bound on queries is known only for a true oracle, so it is given a counter
that stops it when the bound is reached.
-/

noncomputable section
namespace Cryptography
open QueryAlg

variable {Q R X Y U W α β : Type} {q n : ℕ}

/-- Run with a budget of `n` queries and also return what is left of it. If it runs out, return `d`. -/
def QueryAlg.clock (d : α) : QueryAlg X Y α → ℕ → QueryAlg X Y (α × ℕ)
  | ret a, n => ret (a, n)
  | ask _ _, 0 => ret (d, 0)
  | ask x k, n + 1 => ask x fun y => (k y).clock d n

theorem QueryAlg.atMost_clock_bind (d : α) (A : QueryAlg X Y α) (n : ℕ) {k : α × ℕ → QueryAlg (U ⊕ X) (W ⊕ Y) β} [Nonempty Y]
    (h : ∀ p, (k p).AtMost (q + p.2)) : ((A.clock d n).onRight.bind k).AtMost (q + n) := by
  induction A generalizing n with
  | ret a => exact h (a, n)
  | ask x k ih =>
    obtain _ | n := n
    exacts [h (d, 0), atMost_ask_succ.2 fun _ => ih _ n]

theorem QueryAlg.run_clock (d : α) {A : QueryAlg X Y α} {f : X → Y} (h : (A.asked f).length ≤ n) :
    (A.clock d n).run f = (A.run f, n - (A.asked f).length) := by
  induction A generalizing n with
  | ret a => rfl
  | ask x k ih =>
    obtain _ | n := n
    · simp at h
    simpa [clock] using ih (f x) (n := n) (by simpa using h)

theorem QueryAlg.onRight_map_bind {γ : Type} [Nonempty Y] (A : QueryAlg X Y α) (g : α → γ)
    (k : γ → QueryAlg (U ⊕ X) (W ⊕ Y) β) : (A.map g).onRight.bind k = A.onRight.bind fun a => k (g a) := by
  induction A with
  | ret a => rfl
  | ask x k ih => exact congrArg (ask _) (funext fun _ => ih _)

namespace Simulator
variable (S : Simulator Q R X Y)

/-- The simulator with a counter that starts at `n`. -/
abbrev clocked [Nonempty R] (n : ℕ) : Simulator Q R X Y where
  State := S.State × ℕ
  init := S.init.map (·, n)
  step s q := ((S.step s.1 q).clock (Classical.arbitrary R, s.1) s.2).map fun p => (p.1.1, p.1.2, p.2)

/-- The simulator `S`, with its oracle played by the simulator `T`. -/
abbrev comp (T : Simulator X Y U W) : Simulator Q R U W where
  State := S.State × T.State
  init := S.init.prod T.init
  step s q := (T.wrap (S.step s.1 q) s.2).map fun p => (p.1.1, p.1.2, p.2)

variable [Nonempty Y] [Nonempty W]

/-- The distinguisher that runs the simulator itself. -/
def inline : QueryAlg (U ⊕ Q) (W ⊕ R) α → S.State → QueryAlg (U ⊕ X) (W ⊕ Y) α
  | .ret a, _ => .ret a
  | .ask (.inl u) k, s => (query u).onLeft.bind fun w => inline (k (.inl w)) s
  | .ask (.inr q) k, s => (S.step s q).onRight.bind fun p => inline (k (.inr p.1)) p.2

theorem run_comp (T : Simulator X Y U W) (g : U → W) (D : QueryAlg (U ⊕ Q) (W ⊕ R) α) (s : S.State × T.State) :
    (S.comp T).run g D s = T.run g (S.inline D s.1) s.2 ∧ (S.comp T).queries g D s = T.queries g (S.inline D s.1) s.2 := by
  induction D generalizing s with
  | ret a => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    cases q <;> simp [inline, run, queries, run_onLeft_bind, run_onRight_bind, queries_onLeft_bind, queries_onRight_bind, ih]

variable [Nonempty R]

theorem atMost_inline_clocked {D : QueryAlg (U ⊕ Q) (W ⊕ R) α} (hD : D.AtMost q) (s : S.State × ℕ) :
    ((S.clocked n).inline D s).AtMost (q + s.2) := by
  induction D generalizing q s with
  | ret a => exact atMost_ret a
  | ask x k ih =>
    obtain _ | q := q
    · simp at hD
    have ih a := ih a (atMost_ask_succ.1 hD a)
    obtain u | x := x
    · exact ((atMost_query (n := 0) u).onLeft.bind fun w => ih (.inl w) s).mono (by omega)
    · rw [inline, onRight_map_bind]
      refine AtMost.mono (m := q + s.2) (atMost_clock_bind _ _ _ fun p => ?_) (by omega)
      exact ih (.inr p.1.1) (p.1.2, p.2)

/-- The distinguisher that computes the construction `B` itself. -/
def _root_.Cryptography.QueryAlg.construct (B : U → QueryAlg X Y W) : QueryAlg (U ⊕ Q) (W ⊕ R) α → QueryAlg (X ⊕ Q) (Y ⊕ R) α :=
  subst (Sum.elim (fun u => (B u).onLeft.map .inl) fun q => (query q).onRight.map .inr)

/-- Against a true oracle, the counter changes nothing, and the two ways of looking at the middle world agree. -/
theorem run_inline_clocked (B : U → QueryAlg X Y W) (f : X → Y) (D : QueryAlg (U ⊕ Q) (W ⊕ R) α) (s : S.State) (m : ℕ)
    (few : S.queries f (D.construct B) s ≤ m) :
    ((S.clocked n).inline D (s, m)).run (Sum.map (fun u => (B u).run f) f) = S.run f (D.construct B) s := by
  induction D generalizing s m with
  | ret a => rfl
  | ask x k ih =>
    obtain u | x := x
    · have e : (ask (.inl u) k).construct B = (B u).onLeft.bind fun w => (k (.inl w)).construct B := QueryAlg.bind_assoc ..
      rw [e, queries_onLeft_bind] at few
      rw [e, run_onLeft_bind]
      exact ih _ s m few
    · replace few : ((S.step s x).asked f).length +
        S.queries f ((k (.inr ((S.step s x).run f).1)).construct B) ((S.step s x).run f).2 ≤ m := few
      rw [inline, run_bind, run_onRight, run_map, run_clock _ (le_of_add_le_left few)]
      exact ih _ _ _ (Nat.le_sub_of_add_le' few)

end Simulator

/-- If `C₁` builds the middle primitive and `C₂` builds the ideal function from that, with `c` queries for each call, then the two
together build the ideal function. -/
theorem Indifferentiable.trans [Nonempty R] [Nonempty Y] [Nonempty W] {C₁ : (Q → R) → X → Y} {C₂ : (X → Y) → U → W}
    {primitive : Law (Q → R)} {middle : Law (X → Y)} {ideal : Law (U → W)} {c q₁ q₂ : ℕ} {ε₁ ε₂ : ℝ}
    (h₁ : Indifferentiable C₁ primitive middle (q * c) q₁ ε₁) (h₂ : Indifferentiable C₂ middle ideal (q + q₁) q₂ ε₂)
    (calls : ∀ u, HasQueries (C₂ · u) c) (pos : 0 < c) : Indifferentiable (C₂ ∘ C₁) primitive ideal q q₂ (ε₁ + ε₂) := by
  obtain ⟨S, hS⟩ := h₁
  obtain ⟨T, hT⟩ := h₂
  choose B hB computes using calls
  obtain rfl : (fun f u => (B u).run f) = C₂ := funext fun f => funext fun u => computes u f
  refine ⟨(S.clocked q₁).comp T, fun D hD => ?_⟩
  obtain ⟨few, first⟩ := hS (D.construct B) (hD.subst <| by
    rintro (u | x)
    exacts [(hB u).onLeft.map _, ((atMost_query (n := 0) x).onRight.map _).mono pos])
  have second s := hT _ (S.atMost_inline_clocked (n := q₁) hD (s, q₁))
  constructor
  · rintro g hg ⟨s, t⟩ hst
    obtain ⟨hs, ht⟩ := Law.mem_support_prod.1 hst
    obtain ⟨s, -, rfl⟩ := Law.mem_support_map.1 hs
    exact ((S.clocked q₁).run_comp T g D _).2.trans_le ((second s).1 g hg t ht)
  have real p : (D.construct B).run (Sum.map (C₁ p) p) = D.run (Sum.map (fun u => (B u).run (C₁ p)) p) := by
    rw [construct, run_subst]
    exact congrArg D.run (funext fun x => by cases x <;> simp)
  have between : (middle.ex fun f => S.init.pr fun s => S.run f (D.construct B) s = true) = S.init.ex fun s =>
      middle.pr fun f => ((S.clocked q₁).inline D (s, q₁)).run (Sum.map (fun u => (B u).run f) f) = true :=
    (Law.ex_comm _ _ _).trans (Law.ex_congr_support _ fun s hs => middle.pr_congr_support fun f hf => by
      rw [S.run_inline_clocked B f D s q₁ (few f hf s hs)])
  have last : (ideal.ex fun g => ((S.clocked q₁).comp T).init.pr fun s => ((S.clocked q₁).comp T).run g D s = true) =
      S.init.ex fun s => ideal.ex fun g => T.init.pr fun t => T.run g ((S.clocked q₁).inline D (s, q₁)) t = true := by
    simp only [((S.clocked q₁).run_comp T _ D _).1]
    exact Law.ex_comm ideal S.init _
  simp only [Simulator.advantage, real, between] at first
  rw [Simulator.advantage, last]
  exact (abs_sub_le _ _ _).trans (add_le_add first (S.init.abs_ex_sub_le_const fun s => (second s).2))

end Cryptography
