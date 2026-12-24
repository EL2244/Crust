import Shared.Complexity.Circuit.OnBits
import Shared.Cryptography.Indist
import Shared.Probability.Duality.Minimax

/-! # The distribution of the public index is irrelevant (Section 10.1)

The paper's distributions are rational, as those of Three XORs have to be. Ours may have any real probabilities. But a hard
distribution is a good strategy in a game with rational payoffs, and such a game has rational optimal strategies.

The paper then goes through the proofs that it quotes, to see that they do not need a uniform index. In the project of Three XORs,
these proofs let the index be a uniform element of any finite type, with any presentation as bits. So we let the index be a
position in a list, and present it as the entry at that position. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

theorem exists_rat_eq_pr (Ω : Type) [Finite Ω] [Nonempty Ω] (E : Ω → Prop) : ∃ q : ℚ, q = (unif Ω).pr E := by
  classical
  have _ := Fintype.ofFinite Ω
  exact ⟨(Finset.univ.filter E).card / Fintype.card Ω, by simp [pr_unif]⟩

/-- If some law keeps the mean gain of all small tests within `p`, then so does a uniform entry of some list. -/
theorem exists_rational_law {X Test : Type} [Finite X] [Finite Test] {small : Test → Prop} {p : ℝ} (μ : Law X)
    (gain : X → Test → ℚ) (hard : ∀ D, small D → |μ.ex fun x => gain x D| ≤ p) :
    ∃ (r : ℕ) (list : Fin (r + 1) → X), ∀ D, small D → |(unif _).ex fun w => gain (list w) D| ≤ p := by
  have inhabited := μ.nonempty
  rcases isEmpty_or_nonempty {D // small D} with none | some
  · exact ⟨0, fun _ => inhabited.some, fun D h => none.elim ⟨D, h⟩⟩
  let signed (x : X) : {D // small D} ⊕ {D // small D} → ℚ := Sum.elim (fun D => gain x D) fun D => -gain x D
  have both (ν : Law X) : (∀ D, small D → |ν.ex fun x => gain x D| ≤ p) ↔ ∀ D, (ν.ex fun x => signed x D) ≤ p := by
    simp only [signed, abs_le', Sum.forall, Subtype.forall, Sum.elim_inl, Sum.elim_inr, Rat.cast_neg, Law.ex_neg, forall_and]
  obtain ⟨value, r, _, list, tests, upper, lower⟩ := minimax_rational (fun x D => signed x D) fun x D => ⟨_, rfl⟩
  obtain ⟨best, -, wins⟩ := exists_pure_of_mixed (law tests) μ fun x _ => lower x
  exact ⟨r, list, (both (law list)).2 fun D => (upper D).trans (wins.trans ((both μ).1 hard best))⟩

/-- If an output looks uniform given an index of any distribution, then it does so given a uniform `Index` that shows the same
bits. -/
theorem exists_uniform_index {W Seed Y : Type} [Bits W] [Finite W] [Finite Seed] [Nonempty Seed] [Bits Y] [Finite Y] [Nonempty Y]
    {S : ℕ} {ε : ℝ} {index : Law W} (out : W → Seed → Y)
    (secure : (index.bind fun w => law fun seed => (w, out w seed)) ≈[S, ε] index.prod (unif Y)) :
    ∃ (Index : Type) (_ : Bits Index) (_ : Finite Index) (_ : Nonempty Index) (entry : Index → W),
      len Index = len W ∧ IsProj entry ∧ (law fun p : Index × Seed => (p.1, out (entry p.1) p.2)) ≈[S, ε] unif _ := by
  choose real real_eq using exists_rat_eq_pr Seed
  choose ideal ideal_eq using exists_rat_eq_pr Y
  obtain ⟨r, entry, fooled⟩ := exists_rational_law (small := (HasCirc · S)) (p := ε) index
    (fun w (D : W × Y → F2) => real (fun seed => D (w, out w seed) = 1) - ideal fun y => D (w, y) = 1) fun D small => by
      simp only [Rat.cast_sub, real_eq, ideal_eq, Law.ex_sub]
      exact secure D small
  simp only [Rat.cast_sub, real_eq, ideal_eq, Law.ex_sub] at fooled
  let shown : Bits (Fin (r + 1)) := .comap entry
  refine ⟨Fin (r + 1), shown, inferInstance, inferInstance, entry, rfl, bit_mem_inputs (α := Fin (r + 1)), fun D small => ?_⟩
  -- A circuit sees only the bits of its input, so it can be run on the entry in place of its position.
  obtain ⟨F, small, same⟩ := small.exists_on_bits
  let D' (p : W × Y) : F2 := F (bits p :) ()
  have agrees (p : Fin (r + 1) × Y) : D p = D' (entry p.1, p.2) :=
    (congrFun (same p) ()).symm.trans (congrArg (F · ()) (funext fun i => by cases i <;> rfl))
  simpa only [pr_law, pr_unif_prod, agrees] using
    fooled D' ((IsProj.apply (δ := fun _ => F2) ()).comp_circ (small.comp_proj (IsProj.id (α := W × Y)).bits))

end WorstCaseLpn
