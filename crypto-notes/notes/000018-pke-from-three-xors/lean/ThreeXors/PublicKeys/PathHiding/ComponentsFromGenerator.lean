import ThreeXors.Background.Circuits.StretchingInPolynomialTime
import ThreeXors.Background.Garbling.HardwiringHiddenInputs
import ThreeXors.PublicKeys.PathHiding.NodeProgramRunningTime

/-! # All generators from one

A polynomial-time generator that stretches by one bit gives all components of the node program (a `Kit`), with a
polynomial loss in security (`exists_kit`). The order of the choices avoids a circle: first the generators of the outer
garbling, then the inner circuit, which runs them, and last the generators for garbling the inner circuit. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 16384

namespace Pke.Path.Pass

open Unif Generator Garble

variable {α : Type} {e : α → Unif.Tree} {n σ o d u w : α → ℕ}

/-- Every polynomial-time tree program has a polynomial-time kit whose inner circuit is correct, and whose generators
are pseudorandom if `step` is. The bits of a node's data get distinct addresses whenever there are enough addresses. -/
theorem exists_kit (hn : PTime e n) {step : ∀ a, V (n a) → V (n a) × F2}
    (time : PTime (ext e fun a => V (n a)) fun p => step p.1 p.2) (hσ : PTime e σ) (ho : PTime e o) (hd : PTime e d)
    (hu : PTime e u) (levels : PBound e fun a => 2 ^ u a) (hw : PTime e w) {P : ∀ a, Program (V (σ a)) (V (o a))}
    (hP : Program.Computed e P) :
    ∃ (Γ : α → Type) (_ : ∀ a, Coded (Γ a)) (_ : ∀ a, Fintype (Γ a))
      (K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)), Kit.Computed e K ∧
      (∀ a, (K a).toProgram = P a ∧ (K a).depth = d a ∧ (K a).Fits ∧
        (len (Short (n a) (u a) (w a) (V (σ a)) (V (o a)) (Key (n a) (u a) (w a))) ≤ 2 ^ w a →
          Function.Injective (K a).place)) ∧
      ∃ T, PBound e T ∧ ∀ a s ε ε', Pseudorandom (s + T a) ε (step a) → T a * ε ≤ ε' → (K a).Secure s ε' := by
  have key : PSpace e fun a => V (n a) := .cube hn
  -- The generators of the outer garbling, each by stretching `step` to the length needed.
  obtain ⟨double, hdouble, T1, h1, s1⟩ := exists_stretched_generator key
    (Y := fun a => F2 → V (n a)) (by ptime) time
  obtain ⟨label, hlabel, T2, h2, s2⟩ := exists_stretched_generator key
    (Y := fun a => Label (n a)) (by ptime) time
  obtain ⟨gate, hgate, T3, h3, s3⟩ := exists_stretched_generator key
    (Y := fun a => F2 × (F2 → V (n a))) (by ptime) time
  obtain ⟨coin, hcoin, T4, h4, s4⟩ := exists_stretched_generator key
    (Y := fun _ => F2) (.const F2) time
  obtain ⟨block, hblock, T5, h5, s5⟩ := exists_stretched_generator key
    (Y := fun a => Piece (n a)) (by ptime) time
  obtain ⟨seed, hseed, T6, h6, s6⟩ := exists_stretched_generator key
    (Y := fun a => Kids (n a) × V (n a) × V (n a) × (F2 → F2 → V (n a))) (by ptime) time
  -- The addresses of the bits of a node's data.
  have short : PSpace e fun a =>
      Short (n a) (u a) (w a) (V (σ a)) (V (o a)) (Key (n a) (u a) (w a)) := by ptime
  obtain ⟨place, hplace, inj⟩ := short.idx.exists_code_of_le hw
  let B (a : α) : Base (n a) (u a) (w a) (σ a) (o a) :=
    ⟨⟨double a, label a, gate a, coin a, block a, seed a⟩, P a, d a, place a⟩
  have hB : Base.Computed e B :=
    ⟨hn, hu, hw, hσ, ho, levels, hP, hd, hplace,
      hdouble, hlabel, hgate, hcoin, hblock, hseed⟩
  -- The inner circuit.
  have cells : PSpace e fun a => Wiring (w a) × Piece (n a) := by ptime
  obtain ⟨Γ, _, _, net, gates, hnet, fits⟩ := exists_uNet (f := fun a => choose (B a).piece) (by ptime) cells
    (by ptime) hB.choose (i₀ := fun _ => .inl (.inl ())) (i₁ := fun _ => .inr (.inl ()))
    (PTime.const ()).inl.inl (PTime.const ()).inl.inr fun _ => Sum.inl_ne_inr
  -- The generators for the labels and for garbling the inner circuit.
  have := cells.idx
  obtain ⟨lab, hlab, T7, h7, s7⟩ := exists_stretched_generator key
    (Y := fun a => Cell (Wiring (w a)) (Piece (n a)) → F2 → V (n a)) (by ptime) time
  obtain ⟨pad, hpad, T8, h8, s8⟩ := exists_stretched_generator key
    (Y := fun a => F2 → V (n a) × Pads (n a) (Γ a)) (by ptime) time
  obtain ⟨coins, hcoins, T9, h9, s9⟩ := exists_stretched_generator key
    (Y := fun a => Coins (n a) (Γ a)) (by ptime) time
  obtain ⟨pads, hpads, T10, h10, s10⟩ := exists_stretched_generator key
    (Y := fun a => Pads (n a) (Γ a)) (by ptime) time
  refine ⟨Γ, _, _, fun a => ⟨B a, lab a, pad a, coins a, pads a, net a⟩,
    ⟨hB, gates, hlab, hpad, hcoins, hpads, hnet⟩, fun a => ⟨rfl, rfl, fits a, inj a⟩,
    fun a => T1 a + T2 a + T3 a + T4 a + T5 a + T6 a + T7 a + T8 a + T9 a + T10 a,
    ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10,
    fun a s ε ε' secure loss => ?_⟩
  -- The sum of the ten losses bounds each of them.
  have lift {Y : Type} [Bits Y] [Finite Y] [Nonempty Y] {G : V (n a) → Y} {T : ℕ}
      (h : ∀ s ε, Pseudorandom (s + T) ε (step a) → Pseudorandom s (T * ε) G)
      (le : T ≤ T1 a + T2 a + T3 a + T4 a + T5 a + T6 a + T7 a + T8 a + T9 a + T10 a := by omega) :=
    (h s ε (secure.mono (Nat.add_le_add_left le s) le_rfl)).mono le_rfl
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) secure.nonneg).trans loss)
  exact ⟨⟨lift (s1 a), lift (s2 a), lift (s3 a), lift (s4 a), lift (s5 a), lift (s6 a)⟩, lift (s7 a), lift (s8 a),
    lift (s9 a), lift (s10 a)⟩

end Pke.Path.Pass
