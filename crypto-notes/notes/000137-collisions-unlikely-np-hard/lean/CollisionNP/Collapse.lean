import CollisionNP.ArthurMerlin
import CollisionNP.Statements

/-!
# If NP is in coAM, the hierarchy collapses to its second level

This is the theorem of Boppana, Håstad and Zachos, which the paper cites. If coNP has Arthur-Merlin proofs, then so has Σ₂,
since Merlin can send the witness for the first quantifier. And AM lies in Π₂, by Lautemann's argument: a few shifts of a
very large set always have a common point, while some shifts of a very small set have none. So Σ₂ = Π₂.
-/

noncomputable section

namespace CollisionNP

open Complexity

/-! ## Shifts of a set of strings -/

section Shifts

variable {N k : ℕ} {F : List Bool → Prop} {ε : ℝ}

/-- The shifts of the set `F` by the strings `s i` have a common point. -/
def ShiftsMeet (F : List Bool → Prop) (s : Fin k → Fin N → Bool) : Prop :=
  ∃ r : Fin N → Bool, ∀ i, F (List.ofFn fun j => s i j ^^ r j)

theorem pr_shift (F : List Bool → Prop) (s : Fin N → Bool) :
    ((unif (Fin N → Bool)).pr fun r => F (List.ofFn fun j => s j ^^ r j)) = coinProb N F :=
  have twice : Function.Involutive fun (r : Fin N → Bool) j => s j ^^ r j := fun r => by simp
  (pr_unif_equiv twice.toPerm fun r => F (List.ofFn r)).trans (coinProb_eq_pr N F).symm

/-- Any few shifts of a very large set meet. -/
theorem shiftsMeet_of_large (large : coinProb N (¬F ·) ≤ ε) (few : k * ε < 1) (s : Fin k → Fin N → Bool) :
    ShiftsMeet F s := by
  have missed := (unif (Fin N → Bool)).pr_exists_le_card_mul_const fun i => (pr_shift (¬F ·) (s i)).trans_le large
  obtain ⟨r, -, hr⟩ := Law.exists_not_of_pr_lt_one _ (missed.trans_lt (by simpa using few))
  exact ⟨r, by simpa using hr⟩

/-- Random shifts of a very small set do not meet. -/
theorem exists_not_shiftsMeet (small : coinProb N F ≤ ε) (many : 2 ^ N * ε ^ k < 1) :
    ∃ s : Fin k → Fin N → Bool, ¬ShiftsMeet F s := by
  have each (r : Fin N → Bool) :
      ((unif (Fin k → Fin N → Bool)).pr fun s => ∀ i, F (List.ofFn fun j => s i j ^^ r j)) ≤ ε ^ k := by
    simp only [Bool.xor_comm _ (r _)]
    rw [pr_unif_forall fun s : Fin N → Bool => F (List.ofFn fun j => r j ^^ s j), pr_shift, Fintype.card_fin]
    exact pow_le_pow_left₀ coinProb_nonneg small k
  obtain ⟨s, -, hs⟩ := Law.exists_not_of_pr_lt_one _
    ((Law.pr_exists_le_card_mul_const _ each).trans_lt (by simpa using many))
  exact ⟨s, hs⟩

end Shifts

variable {α : Type} {e : α → Tree} {p : α → Prop}

/-- AM is contained in Π₂. -/
theorem AMProvable.not_sigmaTwo (h : AMProvable e p fun a => ¬p a) : PIn e (fun a => ¬p a) (SigmaP 2) := by
  obtain ⟨m, hm, amplify⟩ := h.amplify
  obtain ⟨q, hq, error⟩ := amplify (fun a => m a + 1) (by ptime)
  have meet : Provable (ext e fun a => Fin (m a + 1) → Fin ((m a + 1) * m a) → Bool) fun x => ShiftsMeet (q x.1) x.2 := by
    unfold ShiftsMeet
    polytime
  refine (PIn.exists_bounded (C := PiP 1) (q := fun a (s : Fin (m a + 1) → Fin ((m a + 1) * m a) → Bool) =>
    ¬ShiftsMeet (q a) s) (PiP_one ▸ PIn.not meet)).congr fun a => ⟨fun no => ?_, fun ⟨s, hs⟩ yes => hs ?_⟩
  · refine exists_not_shiftsMeet ((error a _ le_rfl).2 no) ?_
    rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity), ← pow_mul]
    exact pow_lt_pow_right₀ one_lt_two (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _))
  · refine shiftsMeet_of_large ((error a _ le_rfl).1 yes) ?_ s
    rw [mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_two_pow_self

/-- If coNP has Arthur-Merlin proofs, then so has Σ₂. -/
theorem amProvable_of_sigmaTwo (refute : ∀ L ∈ NP, AMProvable enc (· ∉ L) (· ∈ L)) (h : PIn e p (SigmaP 2)) :
    AMProvable e p fun a => ¬p a := by
  obtain ⟨q, b, ⟨L, hL, f, hf, spec⟩, hb, short, eq⟩ := PIn.verifier (C := PiP 1) h
  rw [PiP_one] at hL
  have inner := ((refute Lᶜ hL).pull f hf).pull (e' := ext e fun a => {w : List Bool // w.length ≤ b a})
    (fun x => ⟨x.1, x.2.1⟩) .self
  refine (AMProvable.ex (β := fun a => {w : List Bool // w.length ≤ b a}) (yes := fun a w => q a w.1)
    (no := fun a w => ¬q a w.1) (inner.mono (fun x h => not_not.2 ((spec ⟨x.1, x.2.1⟩).1 h))
      fun x => mt (spec ⟨x.1, x.2.1⟩).2) (.list (.const Bool) hb.pbound) (by ptime)).mono (fun a yes => ?_)
    fun a no w h => no ((eq a).2 ⟨w.1, h⟩)
  obtain ⟨w, h⟩ := (eq a).1 yes
  exact ⟨⟨w, short a w h⟩, h⟩

/-- **Boppana, Håstad and Zachos.** If every language in NP is in coAM, the hierarchy collapses to its second level. -/
theorem collapse_of_refutable (refute : ∀ L ∈ NP, AMProvable enc (· ∉ L) (· ∈ L)) : Collapse := by
  refine ⟨fun L hL => AMProvable.inAM ((refute L hL).mono (fun _ => id) fun _ => not_not.1),
    PH_eq_of_PiP_subset fun L hL => mem_iff_pIn.2 ?_⟩
  exact (amProvable_of_sigmaTwo refute (mem_iff_pIn.1 (mem_co.1 hL))).not_sigmaTwo.congr fun _ => not_not.symm

/-- The same, in terms of the classes alone. -/
theorem boppana_hastad_zachos (h : NP ⊆ co AM) : PH = SigmaP 2 :=
  (collapse_of_refutable fun _ hL => (amProvable_of_inAM (h hL)).mono (fun _ => id) fun _ => not_not.2).2

/-- One NP-hard problem in coAM is enough. -/
theorem collapse_of_npHard {α : Type} [Coded α] {L : PromiseProblem α} (hard : L.NPHard) (h : L.compl.InAM) : Collapse :=
  collapse_of_refutable fun M hM => amProvable_of_inAM ((hard M hM).compl.inAM h)

end CollisionNP
