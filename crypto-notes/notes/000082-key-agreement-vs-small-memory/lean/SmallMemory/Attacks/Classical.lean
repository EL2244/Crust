import SmallMemory.Attacks.Fits
import Shared.Quantum.Mixed.Channels

/-!
# Building classical eavesdroppers

A few rules for putting classical attacks together while counting their queries and memory, and the proof that a classical
eavesdropper is a special case of a quantum one.
-/

noncomputable section
namespace SmallMemory.Attacks
open Finset
variable {W X Y α β ι : Type} {H : W → X → Y} {m m' q q' a : ℕ}

/-- The oracle is `H w`, for an unknown `w`. With at most `q` queries, and keeping `m` bits across each, Eve learns `f w`. -/
inductive Learns (H : W → X → Y) (m : ℕ) : ℕ → {α : Type} → (W → α) → Prop
  | const {q : ℕ} {α : Type} (a : α) : Learns H m q fun _ => a
  | query {q : ℕ} {σ α : Type} {state : W → σ} : Learns H m q state → Fits σ m → (ask : σ → X) → (update : σ → Y → α) →
      Learns H m (q + 1) fun w => update (state w) (H w (ask (state w)))

namespace Learns
variable {f : W → α} {g : W → β}

/-- Computation between queries is free. -/
theorem map (h : Learns H m q f) (φ : α → β) (eq : ∀ w, g w = φ (f w)) : Learns H m q g := by
  rw [funext eq]
  cases h with
  | const a => exact const _
  | query h fits ask update => exact h.query fits ask fun s y => φ (update s y)

theorem mono (h : Learns H m q f) (hm : m ≤ m') (hq : q ≤ q') : Learns H m' q' f := by
  induction h generalizing q' with
  | const a => exact const a
  | query _ fits ask update ih =>
    obtain ⟨q', rfl⟩ : ∃ k, q' = k + 1 := ⟨q' - 1, by omega⟩
    exact (ih (by omega)).query (fits.mono hm) ask update

/-- She learns one thing, and keeps it while she learns another. -/
theorem pair (hf : Learns H (a + m) q f) (keep : Fits α a) (hg : Learns H m q' g) :
    Learns H (a + m) (q + q') fun w => (f w, g w) := by
  induction hg with
  | const b => exact (hf.map (·, b) fun _ => rfl).mono le_rfl (Nat.le_add_right _ _)
  | query _ fits ask update ih => exact ih.query (keep.prod fits) (ask ·.2) fun s y => (s.1, update s.2 y)

/-- She learns `k` things, one after the other. -/
theorem tuple {k : ℕ} {f : Fin k → W → α} (keep : Fits α a) (h : ∀ i, Learns H m q (f i)) :
    Learns H (k * a + m) (k * q) fun w i => f i w := by
  induction k with
  | zero => exact (const ()).map (fun _ => Fin.elim0) fun _ => funext (·.elim0)
  | succ k ih =>
    refine (((ih fun i => h i.succ).pair (keep.tuple k) (h 0)).map (fun p => Fin.cons p.2 p.1) fun w => ?_).mono
      (by gcongr; omega) (Nat.succ_mul k q).ge
    exact funext (Fin.cases rfl fun _ => rfl)

/-- She makes several queries that depend on what she has learned. -/
theorem queries [Fintype ι] [Nonempty Y] (hf : Learns H m q f) (keep : Fits (α × (ι → Y)) m) (ask : α → ι → X) :
    Learns H m (q + Fintype.card ι) fun w => (f w, fun i => H w (ask (f w) i)) := by
  classical
  obtain ⟨blank⟩ := ‹Nonempty Y›
  have (done : Finset ι) : Learns H m (q + #done) fun w => (f w, fun i => if i ∈ done then H w (ask (f w) i) else blank) := by
    induction done using Finset.induction_on with
    | empty => exact hf.map (·, fun _ => blank) fun _ => by simp
    | insert i done hi ih =>
      rw [card_insert_of_notMem hi]
      refine (ih.query keep (ask ·.1 i) fun s y => (s.1, Function.update s.2 i y)).map id fun w => ?_
      exact Prod.ext rfl (funext fun j => by by_cases hj : j = i <;> simp [hj])
  simpa using this univ

end Learns

/-! ## From the rules to an eavesdropper -/

/-- The state of a machine after `q` queries. A step gives the next query, and the next state as a function of the answer. -/
def stateAfter {σ : Type} (O : X → Y) (start : σ) (step : ℕ → σ → X × (Y → σ)) : ℕ → σ
  | 0 => start
  | q + 1 => let s := step q (stateAfter O start step q); s.2 (O s.1)

theorem stateAfter_congr {σ : Type} (O : X → Y) (start : σ) {step step' : ℕ → σ → X × (Y → σ)} (h : ∀ i < q, step i = step' i) :
    stateAfter O start step q = stateAfter O start step' q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [stateAfter, ih fun i hi => h i (by omega), h q q.lt_succ_self]

/-- All the states of an attack can be written in the same `m` bits. -/
theorem Learns.exists_machine [Inhabited X] {f : W → α} (h : Learns H m q f) (write : α → Fin (2 ^ m)) :
    ∃ start step, ∀ w, stateAfter (H w) start step q = write (f w) := by
  induction h with
  | @const q _ a => exact ⟨write a, fun _ _ => (default, fun _ => write a), fun _ => by cases q <;> rfl⟩
  | @query q _ _ _ _ fits ask update ih =>
    obtain ⟨code⟩ := fits.nonempty_embedding
    obtain ⟨start, step, before⟩ := ih code
    let last := Function.extend code (fun s => (ask s, fun y => write (update s y))) fun s => (default, fun _ => s)
    refine ⟨start, fun i => if i < q then step i else last, fun w => ?_⟩
    rw [stateAfter, stateAfter_congr (H w) start (step' := step) fun i hi => ite_eq_left hi]
    simp only [before, lt_irrefl, ite_false, last, code.injective.extend_apply]

/-- An attack for each view makes an eavesdropper. -/
theorem exists_classicalEavesdropper [Inhabited X] {View Out : Type} [Nonempty Out] {W : View → Type} {H : ∀ v, W v → X → Y}
    {f : ∀ v, W v → Out} (h : ∀ v, Learns (H v) m (q + 1) (f v)) (fits : Fits Out m) :
    ∃ E : ClassicalEavesdropper X Y View Out, E.queries = q + 1 ∧ Fits E.State m ∧ ∀ v w, E.run (H v w) v = f v w := by
  obtain ⟨write⟩ := fits.nonempty_embedding
  choose start step correct using fun v => (h v).exists_machine write
  let next (v i s) := step v i (if i = 0 then start v else s)
  let E : ClassicalEavesdropper X Y View Out :=
    { State := Fin (2 ^ m), queries := q + 1, start := ⟨0, m.two_pow_pos⟩, output := Function.invFun write
      ask := fun v i s => (next v i s).1, update := fun v i s => (next v i s).2 }
  have state (O v i) : E.state O v (i + 1) = stateAfter O (start v) (step v) (i + 1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [ClassicalEavesdropper.state, ih]; rfl
  refine ⟨E, rfl, .fin, fun v w => ?_⟩
  exact (congrArg E.output ((state _ v q).trans (correct v w))).trans (Function.leftInverse_invFun write.injective _)

/-! ## A classical eavesdropper is a quantum one -/

open Matrix Shared.Quantum
open scoped Kronecker

/-- Measuring a register and applying a function to the result is a channel. -/
theorem exists_channel_ket {R : Type} [Fintype R] [DecidableEq R] (g : R → R) :
    ∃ Φ : Op R → Op R, IsChannel Φ ∧ ∀ r, Φ (ketbra (ket r) (ket r)) = ketbra (ket (g r)) (ket (g r)) := by
  refine ⟨_, isChannel_kraus (K := fun e : R => ketbra (ket (g e)) (ket e)) ?_, fun r => ?_⟩
  · ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, ketbra_apply, ket_apply, Matrix.one_apply, eq_comm]
  · rw [sum_eq_single r (fun e _ he => ?_) (by simp)] <;> simp only [mul_ketbra, ketbra_mul, conjTranspose_conjTranspose]
    · simp only [ketbra_mulVec, braket_ket_left, ket_self, one_smul]
    · ext i j
      simp [ketbra_apply, ket_of_ne he.symm]

/-- The quantum eavesdropper keeps the state of the classical one in her workspace, and clears the answer before each query. -/
theorem exists_quantum [Fintype X] [DecidableEq X] [Inhabited X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {View Out : Type} (C : ClassicalEavesdropper X Y View Out) :
    ∃ E : Eavesdropper X Y View Out, E.queries = C.queries ∧ E.memory = C.memory ∧
      ∀ H view out, E.prob H view out = (Law.pure (C.run H view)).mass out := by
  classical
  let ready (view q) (s : C.State) : (X × Y) × C.State := ((C.ask view q s, 0), s)
  let act (view) : ℕ → (X × Y) × C.State → (X × Y) × C.State
    | 0, _ => ready view 0 C.start
    | q + 1, r => ready view (q + 1) (C.update view q r.2 r.1.2)
  choose Φ channel acts using fun view q => exists_channel_ket (act view q)
  let E : Eavesdropper X Y View Out :=
    { Work := C.State, Coins := Unit, coins := .pure (), queries := C.queries, start := ((default, 0), C.start)
      channel := fun view _ => Φ view, isChannel := fun view _ => channel view, output := fun r => C.output r.2 }
  refine ⟨E, rfl, rfl, fun H view out => ?_⟩
  have state (q) :
      E.state H view () q = ketbra (ket (ready view q (C.state H view q))) (ket (ready view q (C.state H view q))) := by
    induction q with
    | zero => exact acts view 0 _
    | succ q ih =>
      have answered (x : X) (s : C.State) :
          standardOracle H ⊗ₖ (1 : Op C.State) * ketbra (ket ((x, 0), s)) (ket ((x, (0 : Y)), s)) *
            (standardOracle H ⊗ₖ (1 : Op C.State))ᴴ = ketbra (ket ((x, H x), s)) (ket ((x, H x), s)) := by
        rw [conj_ketbra, ← tensor_ket, kronecker_mulVec_tensor, one_mulVec, standardOracle, basisMap_mulVec_ket, tensor_ket,
          zero_add]
      rw [Eavesdropper.state, ih]
      exact (congrArg (Φ view (q + 1)) (answered _ _)).trans (acts view (q + 1) _)
  have measured (r : (X × Y) × C.State) :
      expectation (proj fun r => C.output r.2 = out) (ketbra (ket r) (ket r)) = (Law.pure (C.output r.2)).mass out := by
    rw [expectation_proj_ketbra, outcomeProb_ket, Law.mass_pure]
  exact (congrArg _ (state C.queries)).trans (measured _)

end Attacks

theorem classicalIsQuantum : ClassicalIsQuantum := fun _ _ _ C =>
  (Attacks.exists_quantum C).imp fun _ ⟨queries, memory, prob⟩ =>
    ⟨queries, memory, fun _ _ => by classical rw [prob, Law.mass_pure, ite_eq_left rfl]⟩

end SmallMemory
