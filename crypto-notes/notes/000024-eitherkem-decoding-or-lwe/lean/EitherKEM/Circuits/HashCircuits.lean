import EitherKEM.Definitions.Game
import Shared.Complexity.Circuit.Bool
/-!
# Circuits that call the hash function

Gates are counted by the shared library's `HasCirc`, and `IsProj` says that a map only rearranges wires. Hash queries
are counted separately, since their price differs from one reduction to the next.
-/
noncomputable section
namespace EitherKEM
open ShannonKEM.KEM
open ShannonKEM (Bit Bits bitAt)
open Complexity (HasCirc IsProj)

/-- The shared library's class of types whose elements are written as bits. -/
abbrev Wired (α : Type) := Complexity.Bits α

variable {A B X Y Z : Type} [Wired A] [Wired B] [Wired X] [Wired Y] [Wired Z] {s t m n : ℕ}

/-! ## Wires and gates -/

section
variable {ι κ : Type} {k : ℕ}

theorem isProj_at [Finite ι] {v : X → ι → Y} (h : IsProj v) (i : ι) : IsProj fun x => v x i :=
  (IsProj.apply (δ := fun _ => Y) i).comp h

theorem isProj_comp [Finite ι] [Finite κ] {v : X → ι → Y} (h : IsProj v) (σ : κ → ι) : IsProj fun x => v x ∘ σ :=
  IsProj.pi (f := fun x => v x ∘ σ) fun k => isProj_at h (σ k)

@[fun_prop] theorem isProj_bitAt {v : X → Bits (Fin k)} (h : IsProj v) (p : ℕ) : IsProj fun x => bitAt (v x) p := by
  by_cases inside : p < k
  · simpa only [bitAt, dite_eq_left inside] using isProj_at h ⟨p, inside⟩
  · simpa only [bitAt, dite_eq_right inside] using IsProj.const (0 : Bit)

@[fun_prop] theorem isProj_slice {S : X → ℕ → Bit} (h : ∀ p, IsProj fun x => S x p) (start : ℕ) :
    IsProj fun x => (slice (S x) start : Bits (Fin k)) :=
  IsProj.pi (f := fun x => (slice (S x) start : Bits (Fin k))) fun i => h (start + i)

/-- A circuit of ShannonKEM's model is a circuit of the shared library. -/
theorem hasCirc_eval [Finite κ] (C : Circuit ι κ) {v : X → Bits ι} (h : ∀ i, IsProj fun x => v x i) :
    HasCirc (fun x => C.eval (v x)) C.cost := by
  have steps (l : List (Step noQueries (ι ⊕ C.Wire))) (gates : ∀ s ∈ l, ∃ op a b c, s = .gate op a b c) :
      ∀ (X : Type) [Wired X] (s : X → State (ι ⊕ C.Wire)), (∀ w, IsProj fun x => (s x).wires w) →
        HasCirc (fun x => (l.foldl (Step.run fun _ => id) (s x)).wires ∘ C.output) (l.map Step.cost).sum := by
    induction l with
    | nil => exact fun X _ s h => (IsProj.pi (f := fun x => (s x).wires ∘ C.output) fun _ => h _).hasCirc
    | cons step l ih =>
      obtain ⟨op, a, b, c, rfl⟩ := gates step List.mem_cons_self
      intro X _ s h
      have rest := ih (fun s later => gates s (List.mem_cons_of_mem _ later)) (X × Bit)
        (fun p => (s p.1).write (fun _ : Unit => c) fun _ => p.2) fun w => by
          classical
          simp only [State.write, Function.extend_def]
          split_ifs
          exacts [IsProj.id.snd, (h w).comp IsProj.id.fst]
      exact ((IsProj.op op (h a) (h b)).share rest).congr fun _ => rfl
  refine steps C.steps C.gates_only X (fun x => .start (v x)) ?_
  rintro (i | _)
  exacts [h i, IsProj.const (0 : Bit)]

end

/-! ## Calls -/

/-- One circuit, with so many gates and so many calls, computes `f H` for every function `H`. -/
inductive HashCircuit : ∀ {X Y : Type} [Wired X] [Wired Y], ((A → B) → X → Y) → (gates calls : ℕ) → Prop
  | circuit {X Y : Type} [Wired X] [Wired Y] {f : X → Y} {s : ℕ} : HasCirc f s → HashCircuit (fun _ => f) s 0
  | call {X : Type} [Wired X] {q : X → A} : IsProj q → HashCircuit (fun H x => H (q x)) 0 1
  /-- Compute `f` once, and go on with the input and the result. -/
  | share {X Y Z : Type} [Wired X] [Wired Y] [Wired Z] {f : (A → B) → X → Y} {g : (A → B) → X × Y → Z}
    {s t m n : ℕ} : HashCircuit f s m → HashCircuit g t n → HashCircuit (fun H x => g H (x, f H x)) (s + t) (m + n)
  | mono {X Y : Type} [Wired X] [Wired Y] {f : (A → B) → X → Y} {s t m n : ℕ} :
    HashCircuit f s m → s ≤ t → m ≤ n → HashCircuit f t n

namespace HashCircuit
variable {ι : Type} {f f' : (A → B) → X → Y}

theorem congr (h : HashCircuit f s m) (same : ∀ H x, f' H x = f H x) : HashCircuit f' s m := by
  rwa [funext fun H => funext (same H)]

/-- Wiring is free. -/
theorem wires {f : X → Y} (h : IsProj f) : HashCircuit (fun _ : A → B => f) 0 0 := circuit h.hasCirc

theorem comp_proj {g : (A → B) → Y → Z} (hg : HashCircuit g t n) {w : X → Y} (hw : IsProj w) :
    HashCircuit (fun H x => g H (w x)) t n := by
  induction hg generalizing X with
  | circuit h => exact circuit (h.comp_proj hw)
  | call h => exact call (h.comp hw)
  | share _ _ first second => exact share (first hw) (second ((hw.comp IsProj.id.fst).prodMk IsProj.id.snd))
  | mono _ gates calls h => exact (h hw).mono gates calls

theorem comp {g : (A → B) → Y → Z} (hg : HashCircuit g t n) (hf : HashCircuit f s m) :
    HashCircuit (fun H x => g H (f H x)) (s + t) (m + n) := share hf (hg.comp_proj IsProj.id.snd)

theorem prodMk {g : (A → B) → X → Z} (hf : HashCircuit f s m) (hg : HashCircuit g t n) :
    HashCircuit (fun H x => (f H x, g H x)) (s + t) (m + n) :=
  share hf (share (hg.comp_proj IsProj.id.fst) (wires (IsProj.id.fst.snd.prodMk IsProj.id.snd)))

/-- Go on with gates that read the input and the result. -/
theorem andThen (hf : HashCircuit f s m) {g : X × Y → Z} (hg : HasCirc g t) :
    HashCircuit (fun H x => g (x, f H x)) (s + t) m := share hf (circuit hg)

/-- Go on with gates that read only the result. -/
theorem map (hf : HashCircuit f s m) {g : Y → Z} (hg : HasCirc g t) :
    HashCircuit (fun H x => g (f H x)) (s + t) m := hf.andThen (hg.comp_proj IsProj.id.snd)

theorem select (hf : HashCircuit f s m) {g : Y → Z} (hg : IsProj g) : HashCircuit (fun H x => g (f H x)) s m :=
  hf.map (hg.hasCirc (s := 0))

theorem append {κ : Type} [Finite ι] [Finite κ] {f : (A → B) → X → ι → Y} {g : (A → B) → X → κ → Y}
    (hf : HashCircuit f s m) (hg : HashCircuit g t n) : HashCircuit (fun H x => f H x ⧺ g H x) (s + t) (m + n) :=
  (hf.prodMk hg).select (IsProj.id.fst.sumElim IsProj.id.snd)

theorem pi [Fintype ι] {f : ι → (A → B) → X → Y} (h : ∀ i, HashCircuit (f i) s m) :
    HashCircuit (fun H x i => f i H x) (Fintype.card ι * s) (Fintype.card ι * m) := by
  have listed (k : ℕ) : ∀ e : Fin k → ι, HashCircuit (fun H x i => f (e i) H x) (k * s) (k * m) := by
    induction k with
    | zero =>
      exact fun _ => ((wires (IsProj.const (Fin.elim0 : Fin 0 → Y))).mono (Nat.zero_le _) (Nat.zero_le _)).congr
        fun _ _ => funext fun i => i.elim0
    | succ k ih =>
      intro e
      rw [Nat.succ_mul, Nat.succ_mul]
      exact (((ih fun i => e i.succ).prodMk (h (e 0))).select (IsProj.id.snd.cons IsProj.id.fst)).congr
        fun H x => (Fin.cons_self_tail fun i => f (e i) H x).symm
  exact ((listed _ (Fintype.equivFin ι).symm).select (isProj_comp IsProj.id (Fintype.equivFin ι))).congr
    fun _ _ => funext fun i => by simp

/-- A loop whose first state is a constant. -/
theorem iterate {state : ℕ → (A → B) → X → Y} {step : ℕ → (A → B) → X × Y → Y}
    (h : ∀ j, HashCircuit (step j) s m) (start : Y) (first : ∀ H x, state 0 H x = start)
    (next : ∀ j H x, state (j + 1) H x = step j H (x, state j H x)) (k : ℕ) :
    HashCircuit (state k) (k * s) (k * m) := by
  induction k with
  | zero => exact ((wires (IsProj.const start)).mono (Nat.zero_le _) (Nat.zero_le _)).congr first
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (ih.share (h k)).congr (next k)

/-- Some bits of the stream whose block `b` is the answer to the query `q b`. Each block takes one call. -/
theorem blocks [Finite ι] {q : ℕ → X → A} (h : ∀ b, HasCirc (q b) s) (position : ι → ℕ) (first count : ℕ)
    (inside : ∀ i, first ≤ position i / 1088 ∧ position i / 1088 < first + count) :
    HashCircuit (fun (H : A → Bits (Fin 1088)) x i => bitAt (H (q (position i / 1088) x)) (position i % 1088))
      (count * s) count := by
  choose block found using fun i => show ∃ b : Fin count, position i / 1088 = first + b from
    ⟨⟨position i / 1088 - first, by have := inside i; omega⟩, (Nat.add_sub_cancel' (inside i).1).symm⟩
  have all := pi fun b : Fin count => (call (B := Bits (Fin 1088)) IsProj.id).comp (circuit (h (first + b)))
  have pick : IsProj fun (v : Fin count → Bits (Fin 1088)) i => bitAt (v (block i)) (position i % 1088) :=
    IsProj.pi fun i => isProj_bitAt (isProj_at IsProj.id (block i)) _
  exact ((all.select pick).mono (by simp) (by simp)).congr fun _ _ => by simp only [found]

end HashCircuit

/-- **What it costs to run a component** (Lemma 10.3), with its seed and its coins built in. One circuit generates the
key, and stores what decapsulation needs. After that, an encapsulation or a decapsulation takes `τ` gates and `ν`
calls. -/
structure Component.Costs {P : Params} {Coins PK CT : Type} [Finite PK] [Finite CT] (K : Component P Coins PK CT)
    (τ ν : ℕ) : Prop where
  encaps : ∀ x, HashCircuit (fun H pk => K.encaps H pk x) τ ν
  decaps : ∀ σ, ∃ (Stored : Type) (_ : Fintype Stored) (store : P.Hash → Bits Stored)
      (decaps : P.Hash → Bits Stored × Bits CT → Bits Unit × Key P),
    Fintype.card Stored ≤ 2 ^ 50 ∧
    HashCircuit (fun H (_ : Unit) => ((K.keyPair H σ).isSome, (K.keyPair H σ).getD 0, K.ζ H σ, store H))
      (2 ^ 55) (2 ^ 30) ∧
    HashCircuit decaps τ ν ∧ ∀ H ct, (K.keyPair H σ).isSome → decaps H (store H, ct) = K.decaps H σ ct

end EitherKEM
