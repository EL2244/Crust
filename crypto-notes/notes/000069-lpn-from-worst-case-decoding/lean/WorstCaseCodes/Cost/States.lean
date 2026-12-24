import WorstCaseCodes.Cost.Detectors

/-!
# Practice and decoding take polynomial time

A state holds fewer than `2 K` recipes for each position, so it stays short however long the decoder practices, and even if
some estimate was inaccurate. Each round takes polynomial time, and there are polynomially many rounds (Section 3.5).
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

variable {h : ℕ} {α : Type} {e : α → Tree}

/-- Polynomially many attempts can be run and compared. -/
@[ptime] theorem pcalls_lightest {Q A ι : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (A a)] [∀ a, Finite (ι a)]
    [∀ a, Coded (ι a)] {O : ∀ a, Q a → Law (A a)} {n : α → ℕ} {x : ∀ a, Str (n a)} {attempts : ∀ a, ι a → Law (Str (n a))}
    (hO : Callable e Q A) (hι : Listed e ι) (hn : PTime e n) (hx : PTime e x)
    (hattempts : PCalls (ext e ι) (fun p => attempts p.1 p.2) fun p => O p.1) :
    PCalls e (fun a => lightest (x a) (attempts a)) O :=
  (PCalls.pi hO hι (by polytime) hattempts).map (by simp only [List.minOn, List.foldl_map, minOn]; polytime)

/-! ## States stay short -/

namespace Dossier
variable {P : Params h}

instance : Coded (Dossier P) :=
  .comap (fun D : Dossier P => (D.level, D.voters, D.pending)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ same => by cases same; rfl

/-- There are at most `K` voters, and fewer than `K` partial detectors are pending. -/
abbrev Short (D : Dossier P) : Prop := D.voters.length ≤ K h ∧ D.pending.length < K h

theorem Short.store {D : Dossier P} (short : D.Short) (R : Recipe P) : (D.store R).Short := by
  unfold Dossier.store
  split_ifs with room
  exacts [⟨short.1, room⟩, ⟨short.2, Nat.succ_pos _⟩]

end Dossier

theorem State.short_of_mem_practice {P : Params h} {σ σ' : State P} {solver : Solver P.k P.m} (short : ∀ i, (σ i).Short)
    (possible : σ' ∈ (σ.practice solver).support) (i : Fin P.n) : (σ' i).Short := by
  obtain ⟨pair, -, possible⟩ := Law.mem_support_bind.1 possible
  obtain ⟨passed, -, rfl⟩ := Law.mem_support_map.1 possible
  cases (allOf P.Choice).find? passed with
  | none => exact short i
  | some c =>
    rw [Option.elim_some]
    split_ifs
    exacts [(short i).store _, short i]

variable {P : α → Params h} (hP : PTime e P) {solver : ∀ a, Solver (P a).k (P a).m} {x y Φ : ∀ a, Str (P a).n}
include hP

/-- A state whose dossiers are short has polynomial length. -/
theorem State.small_if_short : SmallIf e fun a (σ : State (P a)) => ∀ i, (σ i).Short := by
  have lists := SmallIf.length_le (.const (K h)) (Recipe.bounded hP)
  obtain ⟨_, hsize, le⟩ := (SmallIf.of_bounded (P := fun _ _ => True) (.const (Fin (h + 1)))).prod (lists.prod lists)
  have positions : Listed e fun a => Fin (P a).n := by polytime
  obtain ⟨_, htotal, le⟩ : Bounded e fun a => {σ : State (P a) // ∀ i, (σ i).Short} :=
    .of_psize <| PSize.pi (f := fun p : Σ a, {σ : State (P a) // ∀ i, (σ i).Short} => p.2.1) (positions.pull _ .self) <|
      (hsize.pull _ .self).of_le fun ⟨⟨a, σ, short⟩, i⟩ =>
        le a ((σ i).level, (σ i).voters, (σ i).pending) ⟨trivial, (short i).1, (short i).2.le⟩
  exact ⟨_, htotal, fun a σ short => le a ⟨σ, short⟩⟩

/-! ## One round -/

namespace State
variable {σ : ∀ a, State (P a)} (hσ : PTime e σ)
include hσ

@[ptime] theorem pcalls_flags {u : ∀ a, Str (P a).k} (hu : PTime e u) :
    PCalls e (fun a => (σ a).flags (solver a) (u a)) solver := by
  simp only [flags, Dossier.detect, Fin.getElem_fin]
  polytime

/-- The loads in the test of admissibility are computed in binary. -/
@[ptime] theorem ptime_weakSpot {l : α → ℕ} (hy : PTime e y) (hΦ : PTime e Φ) (hl : PTime e l) :
    PTime e fun a => (σ a).weakSpot (y a) (Φ a) (l a) :=
  .recurrence (σ := fun a => (σ a).weakSpot (y a) (Φ a))
    (f := fun a l Ψ => {i | i ∈ Ψ ∨ (σ a i).level.val = l ∧ ¬Admissible (P a).b (σ a i).spots Ψ}) (by polytime)
    (fun _ _ _ => rfl) hl (by simp only [weakSpot]; polytime) (by polytime)

@[ptime] theorem ptime_candidate {c : ∀ a, (P a).Choice} (hy : PTime e y) (hΦ : PTime e Φ) (hc : PTime e c) :
    PTime e fun a => (σ a).candidate (y a) (Φ a) (c a) := by polytime

@[ptime] theorem pcalls_learn (hy : PTime e y) (hΦ : PTime e Φ) :
    PCalls e (fun a => (σ a).learn (solver a) (y a) (Φ a)) solver := by polytime

@[ptime] theorem pcalls_pairs : PCalls e (fun a => (σ a).pairs (solver a)) solver := by polytime [PCalls.after]

@[ptime] theorem pcalls_practice : PCalls e (fun a => (σ a).practice (solver a)) solver := by polytime

@[ptime] theorem pcalls_decode (hx : PTime e x) : PCalls e (fun a => (σ a).decode (solver a) (x a)) solver := by polytime

end State

/-! ## All rounds -/

@[ptime] theorem Params.pcalls_rounds {t : α → ℕ} (ht : PTime e t) :
    PCalls e (fun a => (Law.pure (P a).start).steps (fun σ => State.practice σ (solver a)) (t a)) solver :=
  .steps (by polytime) (State.small_if_short hP) (by polytime) (fun _ _ => ⟨Nat.zero_le _, Nat.succ_pos _⟩)
    (fun _ _ short _ => State.short_of_mem_practice short) (by polytime) ht (by polytime)

@[ptime] theorem Params.pcalls_decode (hx : PTime e x) : PCalls e (fun a => (P a).decode (solver a) (x a)) solver := by
  polytime

end WorstCaseCodes
