import ThreeXors.PublicKeys.PathHiding.NodeProgramAndEncoding
import Foundations.Math.Fold

/-! # Correctness of the encoding

Theorem 14.10(a). If the obfuscator and both garblings are perfectly correct, then reading the encoding at a leaf always
gives the output of the tree program there (`read_enc`). At each depth the reader holds the obfuscated program of the
current node and its labels for all remaining levels. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path.Pass.System

variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  {S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ} [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]

section Step
variable {e : Group u w → Pc} {i : ℕ} {a : St} {p : (Group u w → Cell Om Pc → V n) × Text}

/-- The truth table of the real program of a node that is not a leaf. -/
private theorem program_inner {i : V u} (ne : num i ≠ S.depth) (k : V n) (τ : Kids n) (b : F2) (g : Group u w) :
    S.program (S.normal i a (S.whole k) τ, 0) (b, g) =
      S.entry i (S.record (Frame.succ i) (S.next a b) (τ b)) g fun c v => S.pad (S.lab (S.leaf k g) c v) b := by
  simp [Parts.program, Frame.normal, ne, S.value_whole]

/-- The program of a leaf always returns the output of its state. -/
private theorem program_leaf {i : V u} (eq : num i = S.depth) (k : KX) (τ : Kids n) (x : F2 × Group u w) :
    S.program (S.normal i a k τ, 0) x = (0, 0, S.out a) := by
  simp [Parts.program, Frame.normal, eq]

omit [Zero Out] [Zero R] in
/-- When the threshold is zero, the hidden input carries the seed of the child. -/
private theorem hidden_record (i : V u) (κ : V n × V n × V n) (j : V w) :
    S.hidden (S.record i a κ) j = (0, (i, a, S.whole κ.1, κ.2.1), j) := by
  simp [Parts.hidden, Frame.record, num]

variable (S e i a p) in
/-- The invariant of the reader: `p` consists of the labels of a node at depth `i` in the state `a`, for all levels from
`i` on, and an obfuscation of its program. -/
private def Holds : Prop :=
  ∃ k τ ρ, p.2 = S.obf (S.normal (bin u i) a (S.whole k) τ, 0) ρ ∧
    ∀ g, i ≤ num g.1 → p.1 g = S.labels k g (S.cells e g)

/-- A step of the reader carries the invariant from a node to its child. -/
private theorem Holds.descend (h : S.Exact) (lt : i < S.depth) (hp : S.Holds e i a p) (b : F2) :
    S.Holds e (i + 1) (S.next a b) (S.descend e (bin u i) b p) := by
  obtain ⟨k, τ, ρ, text, labels⟩ := hp
  have level : num (bin u i) = i := num_bin (lt.trans h.depth_lt)
  -- The obfuscation is correct, so the reader sees the truth table of the node program.
  have table (g) : S.eval p.2 (b, g) = S.entry (bin u i) (S.record (bin u (i + 1)) (S.next a b) (τ b)) g
      fun c v => S.pad (S.lab (S.leaf k g) c v) b := by
    rw [text, h.obf, program_inner (level.trans_ne lt.ne), Frame.succ, level]
  refine ⟨(τ b).1, S.kids (τ b).2.1, S.coins (τ b).2.1, ?_, fun g hg => funext fun c => ?_⟩
  · -- At level `i`, the inner garblings yield the pieces of the outer garbling.
    rw [← h.outer]
    refine congrArg S.unpack (funext fun j => ?_)
    rw [table, labels _ level.ge, Parts.entry, ite_eq_left rfl, hidden_record]
    refine (h.inner _ _ (fun c v => (S.pad (S.lab (S.leaf k (bin u i, j)) c v) b).2) _).trans ?_
    exact ite_eq_right zero_ne_one
  · -- At the deeper levels, removing the pads gives the labels of the child.
    have above : g.1 ≠ bin u i := fun eq => by
      rw [eq, level] at hg
      omega
    simp only [System.descend]
    rw [table, labels g (by omega), Parts.entry, ite_eq_right above]
    simp only [System.labels, Frame.record, S.value_whole, add_add_cancel_right]

end Step

/-- **The encoding is perfectly correct.** -/
theorem read_enc (h : S.Exact) (a : St) (r) (z : V S.depth) :
    S.encoding.read (S.encoding.enc a r) z = S.toProgram.value a z := by
  obtain ⟨e, k, τ, ρ⟩ := r
  have root : (0 : V u) = bin u 0 := funext fun _ => by simp [bin, binDigit]
  obtain ⟨k', τ', ρ', text, -⟩ := finRange_foldl_induction
    (f := fun p (i : Fin S.depth) => S.descend e (bin u i) (z i) p)
    (a := (S.encoding.enc a (e, k, τ, ρ)).2) (fun i => S.Holds e i (S.node a ((List.ofFn z).take i)))
    ⟨k, τ, ρ, root ▸ rfl, fun _ _ => rfl⟩ fun i p hp => by
      have next : S.node a ((List.ofFn z).take (i + 1)) = S.next (S.node a ((List.ofFn z).take i)) (z i) := by
        rw [List.take_succ_eq_append_getElem (by simp), List.getElem_ofFn]
        exact List.foldl_concat ..
      exact next ▸ hp.descend h i.2 (z i)
  refine (congrArg (fun T => (S.eval T 0).2.2) text).trans ?_
  rw [h.obf, Fin.val_last, program_leaf (num_bin h.depth_lt), List.take_of_length_le (by simp)]
  rfl

end Pke.Path.Pass.System
