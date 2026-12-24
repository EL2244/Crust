import BraidConjugacy.Tubes.Solve
import BraidConjugacy.Tubes.Recursion

/-!
# The algorithm finds a conjugator if there is one

With no budget this is always so. A budget suffices if it is a large enough polynomial in the input and the length of
some conjugator, or if it is at least the order of every permutation that occurs. For a single braid the exponent
`t = 0` will do.

The paper obtains ordinary words by removing large twists afterwards (Section 19). Here the outer algorithm returns
ordinary words from the start, and only the exponent `t` has to be kept small.
-/

noncomputable section

namespace BraidConjugacy

open Finset Complexity

/-- Each braid that the first tuple generates has a power, at most the `Q`-th, that permutes the strands as some braid
of the centralizer does. If the tuple commutes, this holds with `Q = 1`. -/
def Problem.TurnsWithin (I : Problem) (Q : ℕ) : Prop :=
  ∀ g ∈ I.group, ∃ q, 0 < q ∧ q ≤ Q ∧ ∃ z ∈ Br 0 I.1, (∀ β ∈ I.group, Commute z β) ∧ perm z = perm g ^ q

theorem perm_delete {A : Finset ℕ} {i : ℕ} (β : Braid) (h : i ∈ A) :
    perm (delete A β) (rankIn A i) = rankIn (β • A) (perm β i) := by
  obtain ⟨c, e⟩ := encircles_iff.1 ((encircles_of i).smul β)
  refine ((encircles_of _).smul _).unique (encircles_iff.2 ⟨keep (β • A) c, ?_⟩)
  simpa [e, keep_of, h] using (keep_smul A β (.of i)).symm

/-- The property passes to the contents of a tube, by deleting the other strands. -/
theorem Problem.TurnsWithin.contents {I : Problem} {T : Frame} {A A' : Finset ℕ} {Q : ℕ} (turns : I.TurnsWithin Q)
    (h : I.Permutes T) (hA : A ∈ T.tubes) : (I.contents A A').TurnsWithin Q := by
  intro _ mem
  obtain ⟨g, hg, fix, rfl⟩ := h.exists_of_mem_group_contents hA mem
  obtain ⟨q, pos, le, z, -, central, e⟩ := turns g hg
  rw [← map_pow] at e
  have fix' (q : ℕ) : g ^ q • A = A := (MulAction.stabilizer Braid A).pow_mem fix q
  have stay : z • A = A := by rw [smul_strands, e, ← smul_strands, fix']
  refine ⟨q, pos, le, _, delete_mem A z, fun _ mem => ?_, Equiv.ext fun k => ?_⟩
  · obtain ⟨β, hβ, fix, rfl⟩ := h.exists_of_mem_group_contents hA mem
    simpa only [Commute, SemiconjBy, delete_mul, fix, stay] using congrArg (delete A) (central β hβ).eq
  rw [← map_pow, ← delete_pow fix]
  rcases lt_or_ge k #A with lt | ge
  · obtain ⟨i, hi, rfl⟩ := exists_rankIn_eq lt
    rw [perm_delete _ hi, perm_delete _ hi, stay, fix', e]
  · rw [perm_of_outside (delete_mem _ _) (.inr ge), perm_of_outside (delete_mem _ _) (.inr ge)]

namespace OuterAlgorithm

variable {O : OuterAlgorithm} {budget : Option ℕ} {I : Problem} {φ : Braid} {A : Finset ℕ}

/-- The recursive calls. -/
def children (O : OuterAlgorithm) (I : Problem) : List Problem := (O.comparisons I).map fun k => I.contents k.1 k.2

/-- The pairs of tubes for which the recursive call succeeds. -/
def solved (O : OuterAlgorithm) (budget : Option ℕ) (I : Problem) : TubePairs :=
  (O.comparisons I).filter fun k => (O.solve budget (I.contents k.1 k.2)).isSome

theorem mem_comparisons_smul (h : I.HasTubes (O.frame I) (O.frame' I)) (hA : A ∈ (O.frame I).tubes) :
    (A, φ • A) ∈ O.comparisons I ↔ φ • A ∈ (O.frame' I).tubes := by
  simp [mem_comparisons, Splits, h.permutes, h.valid', h.proper, hA]

/-- One call succeeds if the calls for the tubes do, and if a suitable exponent is tried in the rigid case. -/
theorem solve_isSome (valid : I.Valid) (hφ : I.Conjugator φ)
    (rest : I.HasTubes (O.frame I) (O.frame' I) → (∀ A ∈ (O.frame I).tubes, (A, φ • A) ∈ O.solved budget I) ∧
      (I.Rigid (O.frame I) (O.candidates I) (fun ℓ => (codeLength I + ℓ + 1) ^ O.degree) →
        ∃ c ∈ O.candidates I, I.Admissible (O.frame I) c.1 c.2 ∧ ∃ t ∈ O.exponents budget I (O.solved budget I) c,
          ∀ A ∈ (O.frame I).tubes, (A, (braid c.1 * braid c.2 ^ t.val) • A) ∈ O.solved budget I)) :
    (O.solve budget I).isSome := by
  classical
  rw [solve, step]
  by_cases small : I.1 ≤ 1
  · rw [ite_eq_left small]; rfl
  rw [ite_eq_right small, Option.isSome_map, List.filter_congr (q := fun k => (O.solve budget (I.contents k.1 k.2)).isSome)
    fun k hk => by rw [dite_eq_left hk], ← solved, choose, List.find?_isSome]
  obtain ⟨tubes, outer⟩ := O.correct I valid (by omega) ⟨φ, hφ⟩
  have splits : O.Splits I := ⟨tubes.permutes, tubes.valid', tubes.proper⟩
  simp only [decide_eq_true_eq]
  rcases outer with rigid | flexible
  · -- One of the candidates, with one of its exponents, passes the test.
    obtain ⟨c, hc, ok, t, ht, good⟩ := (rest tubes).2 rigid
    refine ⟨(c.1, c.2, t), List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨t, ht, rfl⟩⟩), splits, ok,
      fun B hB => ?_⟩
    have hA := tubes.permutes.representative_mem_tubes hB
    rw [Problem.comparedFor, Problem.Admissible.target_eq ok tubes.valid hA]
    exact good _ hA
  · -- The braid that realizes the matching of the tubes passes the test.
    obtain ⟨matching, good⟩ := Problem.partner_spec tubes hφ (rest tubes).1
    obtain ⟨on, conj, image⟩ := flexible _ matching _ rfl
    refine ⟨_, List.mem_cons_self, splits, ⟨on, conj, onStrands_nil, one_mem _, fun _ _ => by simp [one_mem]⟩,
      fun B hB => ?_⟩
    simpa [Problem.comparedFor, Choice.target, image _ (tubes.permutes.representative_mem_tubes hB)] using good B hB

/-- **With no budget, the algorithm succeeds on all conjugate tuples.** -/
theorem solve_complete (valid : I.Valid) (hφ : I.Conjugator φ) : (O.solve none I).isSome := by
  induction hn : I.1 using Nat.strong_induction_on generalizing I φ with | _ n ih => ?_
  refine solve_isSome valid hφ fun tubes => ?_
  have exact (A) (hA : A ∈ (O.frame I).tubes) (φ : Braid) : (A, φ • A) ∈ O.solved none I ↔
      φ • A ∈ (O.frame' I).tubes ∧ ∃ β, (I.contents A (φ • A)).Conjugator β := by
    have valid := Problem.valid_contents (I := I) (card_smul_strands φ A)
    rw [solved, List.mem_filter, ← mem_comparisons_smul tubes hA]
    exact and_congr_right fun mem => ⟨fun h => ⟨_, (solve_sound (Option.some_get h).symm valid).2⟩,
      fun ⟨β, hβ⟩ => ih _ (hn ▸ card_lt_of_mem_comparisons mem) valid hβ rfl⟩
  have good (A) (hA : A ∈ (O.frame I).tubes) :=
    (exact A hA φ).2 ⟨tubes.canonical φ hφ A hA, _, tubes.permutes.conjugator_contents hA hφ⟩
  refine ⟨good, fun rigid => ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_Br_iff.1 hφ.mem
  obtain ⟨ψ, g, mem, on, conj, on', hg, comm, t, -, same⟩ := rigid w hw hφ
  have ok : I.Admissible (O.frame I) ψ g := ⟨on, conj, on', tubes.permutes.group_le hg, comm⟩
  exact ⟨_, mem, ok, _, List.mem_singleton_self _, exponent_spec tubes.permutes ok exact (s := t) fun A hA =>
    (same A hA).symm ▸ good A hA⟩

/-- The budget `Q` suffices, since changing a conjugator by a braid of the centralizer lowers `t` by `q`. -/
theorem solve_of_turnsWithin {Q : ℕ} (valid : I.Valid) (hφ : I.Conjugator φ) (turns : I.TurnsWithin Q) :
    (O.solve (some Q) I).isSome := by
  induction hn : I.1 using Nat.strong_induction_on generalizing I φ with | _ n ih => ?_
  refine solve_isSome valid hφ fun tubes => ?_
  have good {φ} (hφ : I.Conjugator φ) (A) (hA : A ∈ (O.frame I).tubes) : (A, φ • A) ∈ O.solved (some Q) I :=
    have mem := (mem_comparisons_smul tubes hA).2 (tubes.canonical φ hφ A hA)
    List.mem_filter.2 ⟨mem, ih _ (hn ▸ card_lt_of_mem_comparisons mem) (Problem.valid_contents (card_smul_strands φ A))
      (tubes.permutes.conjugator_contents hA hφ) (turns.contents tubes.permutes hA) rfl⟩
  refine ⟨good hφ, fun rigid => ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_Br_iff.1 hφ.mem
  obtain ⟨ψ, g, mem, on, conj, on', hg, comm, t, -, same⟩ := rigid w hw hφ
  obtain ⟨q, pos, le, z, hz, central, e⟩ := turns _ hg
  have preserves := tubes.permutes.group_le hg
  refine ⟨_, mem, ⟨on, conj, on', preserves, comm⟩, ⟨t % q⟩,
    List.mem_map_of_mem (List.mem_range.2 (by have := Nat.mod_lt t pos; omega)), fun A hA => ?_⟩
  have lower : I.Conjugator (braid w * (z ^ (t / q))⁻¹) := ⟨mul_mem hφ.mem (inv_mem (pow_mem hz _)), fun f hf =>
    SemiconjBy.mul_left (hφ.conj f hf) ((central _ (Problem.braid_mem hf)).pow_left _).inv_left⟩
  convert good lower A hA using 2
  have undo : (z ^ (t / q))⁻¹ • A = (braid g ^ (q * (t / q)))⁻¹ • A := by simp [smul_strands, e, pow_mul]
  rw [mul_smul (braid w), undo,
    ← same _ (Frame.MapsTubes.smul_mem_tubes (inv_mem (pow_mem preserves _)) tubes.valid tubes.valid hA),
    ← mul_smul, mul_assoc]
  congr 2
  rw [eq_mul_inv_iff_mul_eq, ← pow_add, Nat.mod_add_div]

/-- A budget that is polynomial in the length of a conjugator suffices. This is the paper's Corollary 18.7 for words in
the Artin generators. -/
theorem solve_of_short {s ℓ : ℕ} {w : Word} (valid : I.Valid) (hw : OnStrands 0 I.1 w) (hφ : I.Conjugator (braid w))
    (short : w.length ≤ ℓ) (enough : ∀ J, Calls O.children I J → (codeLength J + ℓ + 1) ^ O.degree ≤ s) :
    (O.solve (some s) I).isSome := by
  induction hn : I.1 using Nat.strong_induction_on generalizing I w with | _ n ih => ?_
  refine solve_isSome valid hφ fun tubes => ?_
  have good (A) (hA : A ∈ (O.frame I).tubes) : (A, braid w • A) ∈ O.solved (some s) I :=
    have mem := (mem_comparisons_smul tubes hA).2 (tubes.canonical _ hφ A hA)
    List.mem_filter.2 ⟨mem, ih _ (hn ▸ card_lt_of_mem_comparisons mem) (Problem.valid_contents (card_smul_strands _ A))
      (onStrands_deleteWord A w) (by simpa using tubes.permutes.conjugator_contents hA hφ)
      ((length_deleteWord_le A w).trans short) (fun J h => enough J (.head (List.mem_map.2 ⟨_, mem, rfl⟩) h)) rfl⟩
  refine ⟨good, fun rigid => ?_⟩
  obtain ⟨ψ, g, mem, on, conj, on', hg, comm, t, le, same⟩ := rigid w hw hφ
  exact ⟨_, mem, ⟨on, conj, on', tubes.permutes.group_le hg, comm⟩, ⟨t⟩, List.mem_map_of_mem <| List.mem_range.2 <|
    Nat.lt_succ_of_le (le.trans ((Nat.pow_le_pow_left (by omega) _).trans (enough I .refl))),
    fun A hA => (same A hA).symm ▸ good A hA⟩

end OuterAlgorithm

end BraidConjugacy
