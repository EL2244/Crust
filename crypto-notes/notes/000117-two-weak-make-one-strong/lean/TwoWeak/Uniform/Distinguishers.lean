import TwoWeak.Programs.Efficient
import TwoWeak.Uniform.Coins
import TwoWeak.Uniform.Gap

/-!
# Uniform distinguishers as algorithms

A reduction is given a uniform distinguisher and has to return one. The given distinguisher may be run on any element whose
oracles the reduction can simulate (`IsEfficientTest.accepts`). An algorithm that sees only the security parameter, and has
oracles for a hidden element, is a uniform distinguisher (`Accepts.exists_test`).
-/

noncomputable section
namespace TwoWeak.Uniform
open Complexity Cryptography Function Matrix Programs Shared Shared.Quantum
variable {α Name : Type} [Coded Name] {X : α → Type} [∀ a, Coded (X a)] {G : ℕ → Type} {A : ∀ κ, Access Name (G κ)}

/-- A quantum polynomial-time algorithm accepts with probability `p a`. -/
def Accepts (e : α → Tree) (E : α → Env Name) (p : α → ℝ) : Prop :=
  ∃ verdict : α → Law Bool, QSample e E verdict ∧ ∀ a, chance (verdict a) = p a

variable {e : α → Tree} {E : α → Env Name}

protected theorem Accepts.ex [Finite Name] {μ : ∀ a, Law (X a)} {p : (Σ a, X a) → ℝ} (drawn : PSample e μ)
    (h : Accepts (ext e X) (fun x => E x.1) p) : Accepts e E fun a => (μ a).ex fun x => p ⟨a, x⟩ :=
  let ⟨verdict, runs, eq⟩ := h
  ⟨_, runs.bind (Y := fun _ => Bool) drawn, fun a => (μ a).ex_congr fun x => eq ⟨a, x⟩⟩

/-- **Lemma 8.4, uniformly.** A distinguisher can be run on an element whose oracles are simulated. -/
theorem _root_.TwoWeak.IsEfficientTest.accepts [Finite Name] {p : ∀ κ, G κ → ℝ} {κ : α → ℕ} {g : ∀ a, G (κ a)}
    (test : IsEfficientTest A .uniform p) (hκ : PTime e κ) (simulated : Simulates e E (fun a => A (κ a)) g) :
    Accepts e E fun a => p (κ a) (g a) := by
  obtain ⟨⟨qubits, code, output⟩, ⟨hq : PolyTime qubits, hc : PolyTime code,
    ho : PolyTime fun x : ℕ × List Bool => output x.1 x.2⟩, accepts⟩ := test
  have runs := Runs.substitute (O := fun a m => ⟨(A (κ a)).arity m, (A (κ a)).oracle (g a) m⟩)
    (C := fun a => below (qubits (κ a)) (code (κ a))) simulated (by polytime) (by polytime)
  refine ⟨_, .of_runs runs (fun a z => output (κ a) (List.ofFn z)) (by polytime) (.const 0) fun a => .of_eq rfl (by simp),
    fun a => ?_⟩
  rw [chance, Law.pr_map, pr_outcome (runs.unitary a), run_below]
  exact (accepts _ _).symm

/-! ## The game -/

/-- What a distinguisher sees of the security parameter `κ` and the element `g`: only `κ`. -/
abbrev view (G : ℕ → Type) (game : Σ κ, G κ) : Tree := enc game.1

/-- The distinguisher has the oracles for `g`, and its circuits may have the error `δ κ`. -/
abbrev oracles (hA : IsUniformAccess A) (δ : ℕ → ℝ) (game : Σ κ, G κ) : Env Name :=
  env (A game.1) (hA.unitary _) game.2 (δ game.1)

theorem ptime_view : PTime (view G) fun game => game.1 := PTree.self

theorem simulates_oracles (hA : IsUniformAccess A) (δ : ℕ → ℝ) :
    Simulates (view G) (oracles hA δ) (fun game => A game.1) fun game => game.2 :=
  .oracle _ _ _ fun m => (hA.arity m).ptime.pull Sigma.fst PTree.self

variable [∀ κ, Nonempty (G κ)] {hA : IsUniformAccess A} {δ : ℕ → ℝ} {f : (Σ κ, G κ) → ℝ}

/-- An algorithm that plays the game is a uniform distinguisher, up to a polynomial multiple of the error. -/
theorem Accepts.exists_test (h : Accepts (view G) (oracles hA δ) f) :
    ∃ p s, IsEfficientTest A .uniform p ∧ PolyBounded s ∧ ∀ κ g, |p κ g - f ⟨κ, g⟩| ≤ s κ * |δ κ| := by
  obtain ⟨verdict, ⟨n, hn, C, output, written, computed, close⟩, eq⟩ := h
  let P : QProgram Name (Σ κ, G κ) fun _ => Bool :=
    ⟨n, fun game => relabel Fin.val (C game), fun game l => output game fun i => l.getD i false⟩
  have hc : PTime (view G) P.code := by dsimp only [P]; polytime
  have ho : PTime (ext (view G) fun _ => List Bool) fun x => P.output x.1 x.2 := by dsimp only [P]; ptime
  -- The machines do not see the element, so they may be run as if it were a fixed one.
  let blind κ : Σ κ, G κ := ⟨κ, Classical.arbitrary _⟩
  refine ⟨_, _, ⟨⟨fun κ => n (blind κ), fun κ => P.code (blind κ), fun κ => P.output (blind κ)⟩,
    ⟨(hn.pull blind PTree.self).polyTime, (hc.pull blind PTree.self).polyTime,
      (ho.pull (fun x : ℕ × List Bool => ⟨blind x.1, x.2⟩) PTree.self).polyTime⟩, fun _ _ => rfl⟩,
    polyBounded_of_pbound (hn.pull blind PTree.self).pbound, fun κ g => ?_⟩
  have qubits : n (blind κ) = n ⟨κ, g⟩ := enc_injective (enc_eq_of_ptime hn rfl)
  have code : P.code (blind κ) = P.code ⟨κ, g⟩ := enc_injective (enc_eq_of_ptime hc rfl)
  have result l : P.output (blind κ) l = P.output ⟨κ, g⟩ l :=
    enc_injective (enc_eq_of_ptime ho (a := ⟨blind κ, l⟩) (a' := ⟨⟨κ, g⟩, l⟩) rfl)
  have near := close ⟨κ, g⟩ (· = true)
  rw [Law.pr_map, pr_outcome (isUnitary_run (Env.unitary _) _), ← codeOp_relabel_val] at near
  change |outcomeProb (codeOp _ (n (blind κ)) (P.code (blind κ)) *ᵥ zeros) (P.output (blind κ) <| .ofFn ·) - _| ≤ _
  rw [qubits, code, ← eq]
  simp only [result]
  simpa [P, env, chance] using near

theorem Accepts.isEfficientTest (h : Accepts (view G) (oracles hA 0) f) : IsEfficientTest A .uniform fun κ g => f ⟨κ, g⟩ := by
  obtain ⟨p, s, test, -, near⟩ := h.exists_test
  have same : p = fun κ g => f ⟨κ, g⟩ := funext₂ fun κ g => by simpa [sub_eq_zero] using near κ g
  exact same ▸ test

end TwoWeak.Uniform
