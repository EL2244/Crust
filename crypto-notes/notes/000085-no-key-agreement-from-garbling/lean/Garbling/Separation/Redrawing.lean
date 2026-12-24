import Garbling.Separation.Concentration

/-! # Drawing entries again -/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Function

variable {α ι A J X : Type} {F : Format} {T : Law Table} {mode : Mode} {s : Finset Query} {K h n : ℕ}

theorem entry_hash (v : List Bool) (length : v.length = n) : entry mode (.hash v) = law (Answer.word (n := n)) := by
  subst length; cases mode <;> rfl

theorem entry_garble (z : LabeledCircuit) : entry mode (.garble z) = law (Answer.word (n := 4 * z.shape.u)) := by
  cases mode <;> rfl

theorem reversible_of_piecewise {μ : Law A} {patch : A → Table → Table} (D : Finset Query)
    (same : ∀ H (φ : Table → ℝ), (μ.ex fun a => φ (patch a H)) = (tableOn mode s).ex fun H' => φ (D.piecewise H' H)) :
    Reversible (tableOn mode s) μ patch := by
  intro φ
  have fixed : Reads (fun _ => ()) fun _ => D := fun _ _ _ => ⟨rfl, rfl⟩
  have swap := fixed.ex_swap (mode := mode) (s := s) fun H H' => φ H' (D.piecewise H H')
  simp only [Finset.piecewise_idem_left, Finset.piecewise_idem_right, Finset.piecewise_same] at swap
  rw [Law.ex_congr _ fun H => same H (φ · H), Law.ex_congr _ fun H => same H (φ H), swap, Law.ex_comm]

/-- Drawing one entry again is reversible. -/
theorem reversible_update {q : Query} (mem : q ∈ s) (uniform : entry mode q = law (Answer.word (n := n))) :
    Reversible (tableOn mode s) (unif (Word n)) fun w H => update H q (.word w) :=
  reversible_of_piecewise {q} fun H φ => by
    simp only [Finset.piecewise_singleton]
    rw [ex_tableOn_apply mem fun r => φ (update H q r), uniform]; rfl

/-- So is drawing several. -/
theorem reversible_extend [Fintype J] {p : J → Query} (inj : Injective p) (mem : ∀ j, p j ∈ s) :
    Reversible (tableOn mode s) (Law.pi fun j => entry mode (p j)) (extend p) :=
  reversible_of_piecewise (Finset.univ.image p) fun H φ => by
    have (H' : Table) : (Finset.univ.image p).piecewise H' H = extend p (fun j => H' (p j)) H := funext fun q => by
      by_cases h : ∃ j, p j = q
      · obtain ⟨j, rfl⟩ := h; rw [inj.extend_apply]; simp
      · rw [extend_apply' _ _ _ h]; exact ite_eq_right (by simpa using h)
    simp only [this]
    rw [← Law.pi_map_comp (fun q : s => entry mode q) (e := fun j => ⟨p j, mem j⟩) fun _ _ h =>
      inj (congrArg Subtype.val h)]
    simp [tableOn, mem]

/-- Suppose that the challenge depends on a secret `i` only through some hash values, and that no fixed query is likely
to be one of them. Then the challenge may as well be made from fresh values `a`, and the adversary learns nothing about
the secret. -/
theorem Dominated.forget {ν : Law ι} {μ : Law A} {patch : ι → A → Table → Table} {ε : ℝ} {B : X → Table → Law α}
    {c : ι → Table → X} {c' : A → Table → X} (cheap : ∀ x, RandomLocal F (B x) h) (test : ι → α → Prop)
    (reversible : ∀ i, Reversible T μ (patch i)) (rare : ∀ H a q, (ν.pr fun i => patch i a H q ≠ H q) ≤ ε)
    (garble : ∀ i a H z, patch i a H (.garble z) = H (.garble z)) (fresh : ∀ i a H, c i (patch i a H) = c' a H) :
    Dominated F T K (fun H => ν.ex fun i => (B (c i H) H).pr (test i))
      fun H => (μ.ex fun a => ν.ex fun i => (B (c' a H) H).pr (test i)) + (K + 1 + h) * ε := by
  have nonneg : 0 ≤ ε := (ν.pr_nonneg _).trans (rare (fun _ => .error) μ.nonempty.some (.hash []))
  have spread (H a) : Spread F H ν (patch · a H) ε
    | .ask q => (rare H a q).trans' (ν.pr_mono fun i bad same =>
        bad (alike_of_garble_eq (garble i a H) fun _ e => by cases e; exact same))
    | .reveal _ _ =>
      (ν.pr_eq_zero fun i bad => bad (alike_of_garble_eq (garble i a H) fun _ e => nomatch e)).le.trans nonneg
  refine (Dominated.redraw (Φ := fun i H => (B (c i H) H).pr (test i)) reversible spread (fun i H free => ?_)
    (fun _ _ => Law.pr_nonneg _ _) fun _ _ => Law.pr_le_one _ _).trans (.of_le fun H _ => ?_)
  · exact (μ.pr_eq_zero fun a bad => bad (by simpa only [CollisionFree, garble] using free)).le.trans nonneg
  · have := μ.ex_mono fun a => (cheap (c' a H)).pr_le (spread H a) test
    rw [Law.ex_add, Law.ex_const] at this
    simp only [fresh]
    rw [Law.ex_comm]
    linarith

end Garbling.Separation
