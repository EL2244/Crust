import RangeAvoidance.Oracles.Finds

/-!
# Two kinds of questions

Questions to an oracle, and Merlin–Arthur questions in which Arthur may himself ask questions of a given kind. The
algorithm is analysed once, for an arbitrary way of evaluating `G`. For a circuit Arthur's oracle is empty, for an oracle
circuit it answers the oracle gates, and for a black box it gives the bits of `G`.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α α' Ω : Type} {e : α → Tree} {e' : α' → Tree}

open Classical in
/-- Questions to the oracle `O ω`. -/
def Questions.oracle {X : Type} [Coded X] [Nonempty X] (O : Ω → X → Bool) : Questions Ω where
  Askable {α} e ok := ∃ x : α → X, PTime e x ∧ ∀ a ω, ok a ω (O ω (x a))
  idle := ⟨fun _ => Classical.ofNonempty, .const _, fun _ _ => trivial⟩
  pull := fun ⟨x, hx, h⟩ φ hφ imp => ⟨fun a => x (φ a), hx.pull φ hφ, fun _ _ => imp _ _ _ (h _ _)⟩
  branch {_ _ c _} hc := fun ⟨x, hx, h⟩ ⟨x', hx', h'⟩ =>
    ⟨fun a => if k : c a then x ⟨a, k⟩ else x' ⟨a, k⟩, .dite hc hx hx', fun a ω => by
      by_cases k : c a
      · simpa only [dite_eq_left k] using h ⟨a, k⟩ ω
      · simpa only [dite_eq_right k] using h' ⟨a, k⟩ ω⟩

/-- A consistent oracle may give the answer `b` about the verifier `V`, with witnesses of `n` bits and `m` coins: it says yes
only if the question is not a no-instance, and no only if it is not a yes-instance. -/
def MayAnswer (n m : ℕ) (V : List F2 → List F2 → Bool) (b : Bool) : Prop :=
  let accept (τ : Str n) := (unif (Str m)).pr fun r => V (List.ofFn τ) (List.ofFn r) = true
  if b then ∃ τ, 1 / 3 < accept τ else ∀ τ, accept τ < 2 / 3

open Classical in
/-- Merlin–Arthur questions, in which Arthur takes polynomial time and asks questions of the kind `K`. -/
def Questions.merlin (K : Questions Ω) : Questions Ω where
  Askable {α} e ok := ∃ (n m : α → ℕ) (V : α → Ω → List F2 → List F2 → Bool), PTime e n ∧ PTime e m ∧
    Computes (ext e fun _ => List F2 × List F2) K (fun p ω => V p.1 ω p.2.1 p.2.2) ∧
    ∀ a ω b, MayAnswer (n a) (m a) (V a ω) b → ok a ω b
  idle := ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ => true, .const _, .const _, .of_ptime (.const _), fun _ _ _ _ => trivial⟩
  pull := fun ⟨n, m, V, hn, hm, hV, h⟩ φ hφ imp =>
    ⟨fun a => n (φ a), fun a => m (φ a), fun a => V (φ a), hn.pull φ hφ, hm.pull φ hφ,
      (hV.pull _ (hφ.ext_map fun _ => List F2 × List F2) :), fun _ _ _ may => imp _ _ _ (h _ _ _ may)⟩
  branch {_ _ c _} hc := fun ⟨n, m, V, hn, hm, hV, h⟩ ⟨n', m', V', hn', hm', hV', h'⟩ =>
    ⟨fun a => if k : c a then n ⟨a, k⟩ else n' ⟨a, k⟩, fun a => if k : c a then m ⟨a, k⟩ else m' ⟨a, k⟩,
      fun a => if k : c a then V ⟨a, k⟩ else V' ⟨a, k⟩, .dite hc hn hn', .dite hc hm hm',
      .branch hc.weaken
        ((hV.pull _ (ptree_sub_ext (β := fun _ => List F2 × List F2))).mono fun p _ _ eq => by simpa [p.2] using eq)
        ((hV'.pull _ (ptree_sub_ext (β := fun _ => List F2 × List F2) (c := fun a => ¬c a))).mono
          fun p _ _ eq => by simpa [p.2] using eq),
      fun a ω b => by
        by_cases k : c a
        · simpa only [dite_eq_left k] using h ⟨a, k⟩ ω b
        · simpa only [dite_eq_right k] using h' ⟨a, k⟩ ω b⟩

/-- The function `G a ω` can be evaluated in polynomial time with questions of the kind `K`. -/
structure Evaluates {α : Type} (e : α → Tree) {Ω : Type} {N B : α → ℕ} (G : ∀ a, Ω → Str (N a) → Str (B a))
    (K : Questions Ω) : Prop where
  inputs : PTime e N
  outputs : PTime e B
  value : Computes (ext e fun a => Str (N a)) K fun p ω => G p.1 ω p.2

variable {K : Questions Ω} {N B : α → ℕ} {G : ∀ a, Ω → Str (N a) → Str (B a)}

theorem Evaluates.pull (h : Evaluates e G K) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Evaluates e' (fun a => G (φ a)) K :=
  ⟨h.inputs.pull φ hφ, h.outputs.pull φ hφ, (h.value.pull _ (hφ.ext_map fun a => Str (N a)) :)⟩

theorem Evaluates.weaken {ι : α → Type} [∀ a, Coded (ι a)] (h : Evaluates e G K) :
    Evaluates (ext e ι) (fun p => G p.1) K := h.pull _ ptree_ext

theorem Evaluates.on {x : ∀ a, Str (N a)} (h : Evaluates e G K) (hx : PTime e x) : Computes e K fun a ω => G a ω (x a) :=
  h.value.pull (fun a => ⟨a, x a⟩) hx.ptree_ext

theorem Evaluates.after {x : ∀ a, Ω → Str (N a)} (h : Evaluates e G K) (hx : Computes e K x) :
    Computes e K fun a ω => G a ω (x a ω) := hx.comp G h.value

end RangeAvoidance
