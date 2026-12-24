import ConstantNoise.RunCost.Circuits

/-! # Writing routines as programs

The simulation is a long sequence of calls of other routines. It is written in this notation:

    program% (M, S, ℓ, m) =>
      let product ← computes_parities at (M, S)
      let Z ← computes_addCodeword at (product, ℓ, m)
      return Z

Each line names a theorem that gives the cost of a routine, and calls this routine. Its argument, like the result, is
wired together from the input and the earlier results. The notation stands for the proof, by the rules of composition,
that the whole is a routine and costs the sum. The rule `of_program` then compares it with a specification. -/

namespace ConstantNoise

/-- Name a wiring, and leave it to `fun_prop` to check that it is one. -/
theorem _root_.Complexity.IsProj.of {α β : Type} [Complexity.Bits α] [Complexity.Bits β] (g : α → β)
    (h : Complexity.IsProj g := by fun_prop) : Complexity.IsProj g := h

syntax programLine := "let " term:max " ← " term " at " term

open Lean in
macro "program% " input:term:max " => " lines:programLine* "return " result:term : term =>
  let rec expand (known : Term) : List (TSyntax ``programLine) → MacroM Term
    | [] => `(.result (.of fun $known:term => $result))
    | line :: rest => do
      let `(programLine| let $name ← $routine at $argument) := line | Macro.throwUnsupported
      `(.bind (.comp_proj $routine (.of fun $known:term => $argument)) $(← expand (← `(($known, $name))) rest))
  expand input lines.toList

noncomputable section
open Complexity
variable {σ α β γ ι : Type} [Store σ] [Bits α] [Bits β] [Bits γ] {c d : Cost} {t u v : ℕ}

/-! ## The last line of a program -/

section
variable {g : α → β} (h : IsProj g)
include h

theorem Routine.result : Routine (fun (s : σ) a => .pure (s, g a)) ⟨0, 0, 0, 0⟩ := .wiring h

theorem Procedure.result : Procedure (fun a => .pure (g a)) ⟨0, 0, 0, 0⟩ := Routine.wiring h

theorem Performs.result : Performs (fun (s : σ) a => .pure (s, g a)) 0 := h.computes.updates

theorem Updates.result : Updates (fun (s : σ) a => (s, g a)) 0 := h.computes.updates

theorem Samples.result : Samples (fun a => .pure (g a)) 0 := h.computes

theorem Computes.result : Computes g 0 := h.computes

end

theorem Computes.bind {f : α → β} {g : α × β → γ} (hf : Computes f t) (hg : Computes g u) :
    Computes (fun a => g (a, f a)) (t + u) := hf.share hg

/-! ## A program meets a specification -/

theorem Routine.of_program {f spec : σ → α → Law (σ × β)} (program : Routine f c) (cost : c ≤ d)
    (same : ∀ s a, spec s a = f s a := by intros; rfl) : Routine spec d := (program.mono cost).congr same

theorem Procedure.of_program {f spec : α → Law β} (program : Procedure f c) (cost : c ≤ d)
    (same : ∀ a, spec a = f a := by intros; rfl) : Procedure spec d := (program.mono cost).congr same

theorem Performs.of_program {f spec : σ → α → Law (σ × β)} (program : Performs f t) (cost : t ≤ u)
    (same : ∀ s a, spec s a = f s a := by intros; rfl) : Performs spec u := (program.mono cost).congr same

theorem Updates.of_program {f spec : σ → α → σ × β} (program : Updates f t) (cost : t ≤ u)
    (same : ∀ s a, spec s a = f s a := by intros; rfl) : Updates spec u := (program.mono cost).congr same

theorem Samples.of_program {f spec : α → Law β} (program : Samples f t) (cost : t ≤ u)
    (same : ∀ a, spec a = f a := by intros; rfl) : Samples spec u := (program.mono cost).congr same

theorem Computes.of_program {f spec : α → β} (program : Computes f t) (cost : t ≤ u)
    (same : ∀ a, spec a = f a := by intros; rfl) : Computes spec u := (program.mono cost).congr same

/-! ## Small steps -/

theorem computes_plus [AddCommGroup β] [LinearBits β] : Computes (fun p : β × β => p.1 + p.2) (len β) :=
  computes_add IsProj.id.fst IsProj.id.snd

theorem computes_total [Fintype ι] [AddCommGroup β] [LinearBits β] :
    Computes (fun x : ι → β => ∑ i, x i) (Fintype.card ι * len β) :=
  (HasCirc.sum Finset.univ fun i _ => (IsProj.id.at i).hasCirc (s := 0)).computes.mono (by simp)

/-- Go on only if there is a value. -/
theorem Updates.ifSome [ZeroBits β] {f : σ → α × β → Option γ} (h : Updates (fun s p => (s, f s p)) t) :
    Updates (fun s (p : α × Option β) => (s, p.2.bind fun b => f s (p.1, b))) (t + len γ + 3) := by
  refine .of_program (Updates.ite (h.comp_proj (IsProj.id.fst.prodMk (isProj_getD IsProj.id.snd))) (.result (.const none))
    (IsProj.id.snd.bit (Sum.inl ())) fun p => isSome_iff_bit p.2) (by rw [Cryptography.len_option]; omega) ?_
  rintro s ⟨a, _ | b⟩ <;> rfl

/-- Start on blank tables, and release them in the end. They hold no more bits than there was time to write. -/
theorem Routine.onBlankTables {τ : Type} [Store τ] [Blank τ] {f : τ → α → Law (τ × β)} (h : Routine f c) :
    Procedure (fun a => (f blank a).map Prod.snd)
      ⟨c.time + Blank.count τ, c.length + Blank.count τ, c.wires, c.time + Blank.count τ⟩ :=
  (h.zoom (IsPart.fst (τ := Unit))).startsBlank.scope (.inr le_rfl)

/-! ## Tests -/

open Classical in
/-- A routine finds out in this time whether `P` holds, and leaves the state alone. -/
def Tests (P : σ → α → Prop) (time : ℕ) : Prop := Updates (fun s a => (s, if P s a then (1 : F2) else 0)) time

namespace Tests
variable {P Q : σ → α → Prop}

theorem of_program {f : σ → α → σ × F2} (program : Updates f t) (cost : t ≤ u) (iff : ∀ s a, P s a ↔ (f s a).2 = 1)
    (same : ∀ s a, s = (f s a).1 := by intros; rfl) : Tests P u := by
  refine Updates.of_program program cost fun s a => Prod.ext (same s a) ?_
  rcases F2.eq_zero_or_one (f s a).2 with e | e <;> simp [iff, e]

open Classical in
theorem updates (h : Tests P t) : Updates (fun s a => (s, if P s a then (1 : F2) else 0)) t := h

theorem mono (h : Tests P t) (le : t ≤ u) : Tests P u := Updates.mono h le

theorem comp {g : γ → α} (h : Tests P t) (hg : Computes g u) : Tests (fun s a => P s (g a)) (u + t) := Updates.comp h hg

theorem comp_proj {g : γ → α} (h : Tests P t) (hg : IsProj g) : Tests (fun s a => P s (g a)) t := Updates.comp_proj h hg

theorem eq [Faithful β] {f g : α → β} (hf : IsProj f) (hg : IsProj g) : Tests (fun (_ : σ) a => f a = g a) (2 * len β) := by
  classical
  exact .of_program ((hf.hasCirc (s := 0)).eqTest (hg.hasCirc (s := 0))).computes.updates (by omega) (by simp)

/-- Any property of at most 64 bits. -/
theorem small [Faithful α] [Nonempty α] (P : α → Prop) (short : len α ≤ 64) : Tests (fun _ : σ => P) (len α + 4) := by
  classical
  exact .of_program (Computes.small (fun a => if P a then (1 : F2) else 0) short).updates (by rw [len_F2]) (by simp)

theorem and (hP : Tests P t) (hQ : Tests Q u) : Tests (fun s a => P s a ∧ Q s a) (t + u + 1) :=
  .of_program (program% a =>
    let p ← hP.updates at a
    let q ← hQ.updates at a
    let both ← (IsProj.op (· * ·) IsProj.id.fst IsProj.id.snd).computes.updates at (p, q)
    return both) (by omega) fun s a => by by_cases h : P s a <;> simp [h]

theorem not (hP : Tests P t) : Tests (fun s a => ¬ P s a) (t + 1) :=
  .of_program (hP.updates.bind (IsProj.op (· + ·) IsProj.id.snd (.const 1)).computes.updates) le_rfl (by simp)

theorem all [Fintype ι] {P : σ → α → ι → Prop} (h : ∀ i, Tests (fun s a => P s a i) t) :
    Tests (fun s a => ∀ i, P s a i) (Fintype.card ι * (t + 1)) := by
  classical
  exact .of_program (program% a =>
    let outcomes ← Updates.reads fun i => (h i).updates at a
    let all ← (hasCirc_eq_const (1 : ι → F2)).computes.updates at outcomes
    return all) (by count_bits; rfl) (by simp [funext_iff])

theorem any [Fintype ι] {P : σ → α → ι → Prop} (h : ∀ i, Tests (fun s a => P s a i) t) :
    Tests (fun s a => ∃ i, P s a i) (Fintype.card ι * (t + 2) + 1) := by
  simpa only [not_forall, not_not] using (all fun i => (h i).not).not

theorem branch [∀ s a, Decidable (P s a)] {f g : σ → α → σ × β} (h : Tests P t) (hf : Updates f u) (hg : Updates g v) :
    Updates (fun s a => if P s a then f s a else g s a) (t + (u + v + len β + 2)) :=
  (h.updates.bind (Updates.ite (p := fun q : α × F2 => q.2 = 1) (hf.comp_proj IsProj.id.fst) (hg.comp_proj IsProj.id.fst)
    IsProj.id.snd fun _ => Iff.rfl)).congr fun s a => if_congr (by simp) rfl rfl

/-- The outcome of a test as a truth value. -/
theorem toBool [∀ s a, Decidable (P s a)] (h : Tests P t) : Updates (fun s a => (s, decide (P s a))) t :=
  Routine.reinterpret (g := fun s a => (s, decide (P s a))) h id fun s a _ => by simp [bit_bool, bit_F2]

end Tests
end
end ConstantNoise
