import MALowerBound.Arithmetization.Configurations

/-!
# A computation in bounded space is a sequence of polynomials (Lemma 9.2)

* `Formulas`: a formula, which may ask the oracle, agrees with a polynomial of low degree that is easy to evaluate.
* `Tapes`, `Configurations`: the next configuration of a machine is given by formulas in the bits of the present one.
* `Squaring`, `Computations`: so the transition matrix is such a polynomial, and repeated squaring gives the family.

The paper treats linear space and then pads. We treat space `m ^ a` directly, with `O(m ^ a)` variables.
-/

noncomputable section

namespace MALowerBound

open Complexity OracleMachine Classical

/-- A machine that uses space `O(m ^ a)` is a computation on `O(m ^ a)` bits. -/
theorem exists_computation (W : World) {H : Lang} {a : ℕ} (ha : 1 ≤ a) (h : H ∈ DSPACEWith W.A fun n => n ^ a) :
    ∃ (M : OracleMachine) (C : Computation W H (M.Track × ℕ)) (c : ℕ), ∀ m, (C.bits m).length ≤ c * (m ^ a + 1) := by
  obtain ⟨M, c, h⟩ := h
  let s (m : ℕ) := c * m ^ a + c
  let l (m : ℕ) := m + 2 * s m + 2
  have fits {m : ℕ} (x : Fin m → Bool) (t : ℕ) : Fits (List.ofFn x) (s m) (M.runWith W.A (List.ofFn x) t) := by
    have space := (h (List.ofFn x)).2 t
    rw [List.length_ofFn] at space
    exact ⟨inputHead_runWith_le t, space.1, space.2⟩
  refine ⟨M,
    { bits m := sorted (Finset.univ ×ˢ Finset.range (l m))
      run {m} x t := trackBit (List.ofFn x) (s m) (M.runWith W.A (List.ofFn x) t)
      start m name := firstBit m (s m) name.1 name.2
      Next m := NextBit W.A m (l m)
      flags := {(.state none, 0), (.symbol .output true, 0)}
      flags_subset m := by simp [l]
      run_zero m x name := trackBit_first x (s m) name.1 name.2
      run_succ m x t ξ agree name used := by
        simpa [runWith, Function.iterate_succ_apply'] using (fits x t).nextBit_iff (A := W.A) (l := l m) (by simp [l])
          (fun track j lt => agree _ (by simpa using lt)) name (by simpa using used)
      mem_iff m x := by
        obtain ⟨t, halted, output⟩ := (h (List.ofFn x)).1
        refine ⟨fun yes => ⟨t, by simp [trackBit, symbolBit, cell, halted, output, yes]⟩, fun ⟨u, flags⟩ => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, trackBit,
          decide_eq_true_eq] at flags
        simpa [runWith_eq_of_halted flags.1.symm halted, symbolBit, cell, output] using flags.2
      fast_bits := by polytime
      fast_start := ptime_firstBit (by polytime) (by polytime) (by polytime) (by polytime)
      arithmetized := arithmetized_nextBit (by polytime) (by polytime) (by polytime) },
    Fintype.card M.Track * (2 * c + 2), fun m => ?_⟩
  have : m ≤ m ^ a := Nat.le_self_pow (by omega) m
  simp only [length_sorted, Finset.card_product, Finset.card_univ, Finset.card_range, mul_assoc, l, s]
  exact Nat.mul_le_mul_left _ (by nlinarith)

/-- **Lemma 9.2.** A language in space `m ^ a` is decided by a family with `O(m ^ a)` variables and quadratically many
polynomials. -/
theorem exists_family (W : World) {H : Lang} {a : ℕ} (ha : 1 ≤ a) (h : H ∈ DSPACEWith W.A fun n => n ^ a) :
    ∃ 𝓕 : Family W, 𝓕.Decides H ∧ ∃ c, ∀ m, 𝓕.M m ≤ c * (m ^ a + 1) ∧ 𝓕.I m ≤ 𝓕.M m ^ 2 := by
  obtain ⟨_, C, c, short⟩ := exists_computation W ha h
  obtain ⟨𝓕, decides, size⟩ := C.exists_family
  exact ⟨𝓕, decides, 3 * c, fun m => ⟨by rw [(size m).1, mul_assoc]; exact Nat.mul_le_mul_left 3 (short m), (size m).2⟩⟩

end MALowerBound
