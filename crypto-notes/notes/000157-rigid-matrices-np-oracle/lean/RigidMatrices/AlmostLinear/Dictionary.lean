import RigidMatrices.AlmostLinear.Blocks
import RigidMatrices.AlmostLinear.Lifting

/-!
# A thin matrix is a sparse matrix times a small one

This is the paper's factorization `U = D W`, which we call a *dictionary* for `U`. We keep its levels apart, so it is a
sum of `ν + 1` products, each of a sparse matrix with `r` words.

The recursion of `Blocks.lean` ends after at most `ν` levels, when the blocks have no more than `s` words. The pieces
that it decomposes have orders between `s` and `r`. That is why the second theorem lets the algorithm choose the order.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset

/-- What the levels of the recursion have split off. -/
abbrev Dictionary (p ν : ℕ) : Type := ℕ → Level p ν

variable {p ν t : ℕ}

/-- The sum over the first levels. -/
def Dictionary.value (d : Dictionary p ν) (levels : ℕ) : Thin ν ℕ := ∑ t ∈ range levels, (d t).value

theorem Dictionary.exists_longer (d : Dictionary p ν) (t : ℕ) (L : Level p ν) :
    ∃ d' : Dictionary p ν, d'.value (t + 1) = d.value t + L.value :=
  ⟨Function.update d t L, (sum_range_succ ..).trans <|
    congrArg₂ (· + ·) (sum_congr rfl fun i lt => by simp [(mem_range.1 lt).ne]) (by simp)⟩

/-- The state of the recursion: the levels so far, and what remains, in blocks of `2 ^ logWidth` words. -/
structure Progress (p ν : ℕ) where
  dictionary : Dictionary p ν
  logWidth : Fin (logRank ν + 1)
  coefficient : ℕ → ℕ → Fin p
  word : ℕ → ℕ → Fin (2 ^ logRank ν) → Fin p

instance : Data (Progress p ν) := .comap fun s => (s.dictionary, s.logWidth, s.coefficient, s.word)

/-- The invariant after `t` levels: the blocks have become narrower, and the two parts add up to `U`. -/
def Progress.After (s : Progress p ν) (U : Thin ν (Fin p)) (t : ℕ) : Prop :=
  (s.logWidth.val ≤ logSparsity ν ∨ s.logWidth + t ≤ logRank ν) ∧ Agrees U
    (s.dictionary.value t + inBlocks ν s.logWidth (fun u i => (s.coefficient u i).val) fun β i c => (s.word β i c).val)

variable [Fact p.Prime] {U : Thin ν (Fin p)}

theorem residues_inBlocks (e : ℕ) (X : ℕ → ℕ → ℕ) (words) :
    residues p (inBlocks ν e X words) = inBlocks ν e (fun u i => (X u i : ZMod p)) fun β i c => words β i c := by
  ext
  simp [residues, inBlocks]

namespace Progress

/-- A state may be given by residue classes. -/
theorem exists_after (d : Dictionary p ν) {e : ℕ} (X words) (narrow : e ≤ logSparsity ν ∨ e + t ≤ logRank ν)
    (same : residues p (naturals U) = residues p (d.value t) + inBlocks ν e X words) :
    ∃ s : Progress p ν, s.After U t := by
  refine ⟨⟨d, ⟨e, by have := parameters ν; omega⟩, fun u i => ⟨_, ZMod.val_lt (X u i)⟩,
    fun β i c => ⟨_, ZMod.val_lt (words β i c)⟩⟩, narrow, agrees_iff.2 ?_⟩
  simpa only [residues_add, residues_inBlocks, ZMod.natCast_zmod_val] using same

/-- At the start there is one block, and its words are the unit vectors. -/
theorem exists_start (U : Thin ν (Fin p)) : ∃ s : Progress p ν, s.After U 0 := by
  refine exists_after (e := logRank ν) (fun _ => ⟨⟨0, 0⟩, 0⟩) (fun u i => (U (.ofNat _ u) (.ofNat _ i)).val)
    (fun _ i c => if i = c then 1 else 0) (.inr le_rfl) ?_
  ext u c
  simp [Dictionary.value, inBlocks, residues, naturals, Fin.val_inj]

/-- Once the blocks are narrow, one more level completes the dictionary. -/
theorem After.finish {s : Progress p ν} (h : s.After U t) (narrow : s.logWidth ≤ logSparsity ν) :
    ∃ d : Dictionary p ν, Agrees U (d.value (t + 1)) := by
  obtain ⟨L, same⟩ := inBlocks_of_narrow (X := fun u i => ((s.coefficient u i).val : ZMod p))
    (fun β i c => (s.word β i c).val) narrow
  obtain ⟨d, longer⟩ := s.dictionary.exists_longer t L
  exact ⟨d, agrees_iff.2 (by rw [h.2.eq, longer, residues_add, residues_add, residues_inBlocks, same])⟩

/-- If all the pieces can be decomposed, the recursion goes on. -/
theorem After.next {s : Progress p ν} (h : s.After U t)
    (decomposable : ∀ β : Fin (2 ^ ν), Decomposable (2 ^ s.logWidth.val / 2 ^ logRatio ν) (2 ^ logSparsity ν)
      (piece s.logWidth (fun u i => ((s.coefficient u i).val : ZMod p)) β)) :
    ∃ s : Progress p ν, s.After U (t + 1) := by
  rcases le_or_gt s.logWidth.val (logSparsity ν) with narrow | wide
  · obtain ⟨d, agrees⟩ := h.finish narrow
    exact exists_after d 0 0 (.inl narrow) (by ext; simp [agrees.eq, inBlocks])
  obtain ⟨d, ⟨e, lt⟩, X, words⟩ := s
  obtain ⟨progress, agrees⟩ := h
  dsimp only at *
  have : 0 < logRatio ν ∧ logRatio ν ≤ e := by
    have := parameters ν
    have : logRatio ν = min (4 * (ν.sqrt + 1)) ((ν + 2) / 3) ∧ logSparsity ν = logRank ν / 2 := ⟨rfl, rfl⟩
    omega
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + logRatio ν := ⟨e - logRatio ν, by omega⟩
  obtain ⟨L, X', words', same⟩ := inBlocks_of_decomposable (e := e) (X := fun u i => ((X u i).val : ZMod p))
    (fun β i c => (words β i c).val) (by omega)
    fun β => (decomposable β).mono (Nat.div_le_of_le_mul (by rw [Nat.pow_add, Nat.mul_comm])) le_rfl
  obtain ⟨d', longer⟩ := d.exists_longer t L
  exact exists_after (e := e) d' X' words' (by omega)
    (by rw [agrees.eq, longer, residues_add, residues_add, residues_inBlocks, same, add_assoc])

end Progress

/-- The prover finds a dictionary for any thin matrix modulo `p`. -/
theorem finds_dictionary :
    OrAborts (Hard p) fun x : Σ ν, Thin ν (Fin p) => ∃ d : Dictionary p x.1, Agrees x.2 (d.value (x.1 + 1)) := by
  have pieces := decomposes (p := p) (Γ := Σ z : Σ ν, Progress p ν, Fin (2 ^ z.1))
    (fun z => piece z.1.2.logWidth (fun u i => ((z.1.2.coefficient u i).val : ZMod p)) z.2)
    fun ⟨⟨ν, s⟩, _⟩ => Nat.pow_le_pow_right Nat.two_pos ((Nat.le_of_lt_succ s.logWidth.2).trans (Nat.sub_le ..))
  refine (maintains (fun x : Σ ν, Thin ν (Fin p) => x.1) (fun x t (s : Progress p x.1) => s.After x.2 t) ?_).mono ?_
  · refine .mono (.forall ?_) fun _ decomposable after => after.next decomposable
    exact pieces.comp (fun z : Σ z : Σ y : Σ x : Σ ν, Thin ν (Fin p), Fin x.1, Progress p y.1.1, Fin (2 ^ z.1.1.1) =>
      ⟨⟨z.1.1.1.1, z.1.2⟩, z.2⟩) (by checkable) fun _ => rfl
  · intro ⟨ν, U⟩ recursion
    obtain ⟨s, after⟩ : ∃ s : Progress p ν, s.After U ν := recursion (Progress.exists_start U)
    exact after.finish (by have := after.1; have := parameters ν; omega)

/-- The matrix that `a` dictionaries stand for modulo `p ^ a`. -/
def Dictionary.total (a : ℕ) (d : ℕ → Dictionary p ν) : Thin ν ℕ := expansion p a fun i => (d i).value (ν + 1)

/-- The prover finds `a` dictionaries for any thin matrix modulo `p ^ a`. -/
theorem finds_dictionaries {Γ : Type} [Context Γ] {a : Γ → ℕ} (U : ∀ γ, Thin (logOrder γ) (Fin (p ^ a γ)))
    (hU : PolyAccessible U := by checkable) (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    OrAborts (Hard p) fun γ => ∃ d : ℕ → Dictionary p (logOrder γ), Agrees (U γ) (Dictionary.total (a γ) d) :=
  lifting (w := fun ν => 2 ^ logRank ν) (D := Dictionary p) (fun ν d => d.value (ν + 1)) finds_dictionary
    (fun _ _ => ⟨⟨0, 0⟩, 0⟩) U hU ha few

end RigidMatrices.AlmostLinear
