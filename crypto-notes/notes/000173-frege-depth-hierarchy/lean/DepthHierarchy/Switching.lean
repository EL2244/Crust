import DepthHierarchy.Switching.MissingShare
/-!
# The switching lemma for tables (Section 14)

A narrow term that reads a value has too few other literals to touch every share. So the terms of a DNF fall into groups according
to the share that they miss. Each group collapses under the random projection, because the uncolored rows are hidden from it
(`pr_deep_of_misses`), and there are few groups, however many tables there are.
-/
namespace DepthHierarchy
open ProofSystems Complexity Lift

namespace Switching
open Classical
variable {τ : ThreeCNF} {q K M k h n : ℕ}

/-- **A narrow term misses a share.** If one of at most `n` literals reads a hidden value, they miss one of the first `n` shares. -/
theorem exists_missing_share {γ : Shuffle τ q M} {t y} (reads : Reads (projection γ) t y) (narrow : t.length ≤ n) (hq : n ≤ q) :
    ∃ i : Fin n, Misses (i.castLE hq) t := by
  obtain ⟨l, hl, s, image⟩ := reads
  have value : share l.1 = none := by
    generalize l.1 = w at image
    cases w <;> first | rfl | cases image
  by_contra touches_all
  have all (i : Option (Fin n)) : i.map (Fin.castLE hq) ∈ (t.map fun l => share l.1).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    cases i with
    | none => exact ⟨l, hl, value⟩
    | some i => exact by_contra fun none => touches_all ⟨i, fun l hl same => none ⟨l, hl, same⟩⟩
  have := (Finset.card_le_card_of_injOn (s := .univ) _ (fun i _ => all i)
    (Option.map_injective (Fin.castLE_injective hq)).injOn).trans (List.toFinset_card_le _)
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin, List.length_map] at this
  omega

/-- The group `F_i` of the terms that miss share `i`. -/
noncomputable def group (F : DNF (Var τ q K)) (i : Fin q) : DNF (Var τ q K) := F.filter (Misses i ·)

variable {F : DNF (Var τ q (rows q M))}

/-- The first `n` groups collapse together. -/
theorem pr_some_group_deep (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : n ≤ q) :
    (unif (Shuffle τ q M)).pr (fun γ => ∃ i : Fin n, Deep τ.toCNF (projection γ) (group F (i.castLE hq)) h) ≤ n / 2 ^ h := by
  refine (Law.pr_exists_le_card_mul_const _ fun i : Fin n => pr_deep_of_misses (i.castLE hq)
    (fun t ht => narrow t (List.mem_filter.1 ht).1) (fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2) hk hh hM).trans ?_
  simp [div_eq_mul_inv]

/-- **Lemma 14.2(a).** With `k` shares, a tree of height `k h` locally represents a `k`-DNF, except with probability `k 2⁻ʰ`. It runs
the trees of the groups one after another. -/
theorem switching_lemma_few_shares (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k ≤ q) :
    (unif (Shuffle τ q M)).pr (fun γ => ¬Shallow τ.toCNF (k * h) fun π => Satisfies ((projection γ).pull π) F) ≤ k / 2 ^ h := by
  refine (Law.pr_mono _ fun γ fails => by_contra fun short => fails ?_).trans (pr_some_group_deep narrow hk hh hM hq)
  have groups := Shallow.any fun i : Fin k => shallow_of_not_deep fun deep => short ⟨i, deep⟩
  have all := (Shallow.const (h := 0) (Satisfies ((projection γ).pull ∅) F)).or groups
  rw [Nat.zero_add] at all
  refine all.congr fun π => ⟨?_, fun ⟨t, ht, holds⟩ => ?_⟩
  · rintro (⟨t, ht, holds⟩ | ⟨i, t, ht, holds⟩)
    · exact ⟨t, ht, fun l hl => Projection.pull_mono _ (Set.empty_subset π) (holds l hl)⟩
    · exact ⟨t, (List.mem_filter.1 ht).1, holds⟩
  by_cases reads : ∃ y, Reads (projection γ) t y
  · obtain ⟨i, misses⟩ := exists_missing_share reads.choose_spec (narrow t ht) hq
    exact .inr ⟨i, t, List.mem_filter.2 ⟨ht, decide_eq_true misses⟩, holds⟩
  · -- A term that reads no hidden value has become a constant.
    refine .inl ⟨t, ht, fun l hl => ?_⟩
    have holds := holds l hl
    rw [Projection.mem_pull] at holds ⊢
    rcases image : projection γ l.1 with c | ⟨y, s⟩
    · rwa [image] at holds
    · exact absurd ⟨y, l, hl, s, image⟩ reads

/-- **Lemma 14.2(b).** With `k h` shares, a tree of height `h` will do, except with probability `k h 2⁻ʰ`. The terms along a path of
the canonical tree all miss one share, so the path lies in the tree of one group. -/
theorem switching_lemma_many_shares (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k * h ≤ q) :
    (unif (Shuffle τ q M)).pr (fun γ => ¬Shallow τ.toCNF h fun π => Satisfies ((projection γ).pull π) F) ≤
      (k * h : ℕ) / 2 ^ h := by
  refine (Law.pr_mono _ fun γ fails => ?_).trans (pr_some_group_deep narrow hk hh hM hq)
  obtain ⟨ts, length, p⟩ : Deep τ.toCNF (projection γ) F h := by_contra fun short => fails (shallow_of_not_deep short)
  obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (l := ts) (by omega)
  obtain ⟨y, l, hl, image⟩ := (p.causes t ht).2
  have few : ts.flatten.length ≤ k * h := by
    have := List.sum_le_length_nsmul (ts.map List.length) k (List.forall_mem_map.2 fun t ht => narrow t (p.causes t ht).1)
    simpa [length, Nat.mul_comm] using this
  obtain ⟨i, misses⟩ := exists_missing_share ⟨l, List.mem_flatten_of_mem ht hl, image⟩ few hq
  exact ⟨i, ts, length, p.filter fun t ht => decide_eq_true fun l hl => misses l (List.mem_flatten_of_mem ht hl)⟩

/-! ## Many DNFs at once -/

theorem exists_dnf {W : Type} [Finite W] {P : Set (Literal W) → Prop} (narrow : Narrow k P) :
    ∃ F : DNF W, F.WidthAtMost k ∧ ∀ π, Satisfies π F ↔ P π := by
  have := Fintype.ofFinite W
  let terms := Finset.univ.filter fun t : Finset (Literal W) => t.card ≤ k ∧ ∀ π : Set _, (∀ l ∈ t, l ∈ π) → P π
  have mem {t} : t ∈ terms.toList ↔ t.card ≤ k ∧ ∀ π : Set _, (∀ l ∈ t, l ∈ π) → P π := by
    simp only [terms, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨terms.toList.map Finset.toList, List.forall_mem_map.2 fun t ht => by simpa using (mem.1 ht).1, fun π => ⟨?_, fun hπ => ?_⟩⟩
  · rintro ⟨_, listed, holds⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 listed
    exact (mem.1 ht).2 π fun l hl => holds l (Finset.mem_toList.2 hl)
  · obtain ⟨t, short, holds, enough⟩ := narrow π hπ
    exact ⟨t.toFinset.toList, List.mem_map_of_mem (mem.2 ⟨t.toFinset_card_le.trans short,
      fun π' h => enough π' fun l hl => h l (List.mem_toFinset.2 hl)⟩), fun l hl => holds l (by simpa using hl)⟩

/-- By a union bound, one outcome of the random projection serves `S` DNFs. -/
theorem switches_of_pr_le {S D : ℕ} (hS : S * n < 2 ^ h) (each : ∀ F : DNF (Var τ q (rows q M)), F.WidthAtMost k →
      (unif (Shuffle τ q M)).pr (fun γ => ¬Shallow τ.toCNF D fun π => Satisfies ((projection γ).pull π) F) ≤ n / 2 ^ h) :
    Switches (lift q M τ).toCNF τ.toCNF S k D := by
  intro ι s P few narrow
  have rare : (unif (Shuffle τ q M)).pr (fun γ => ∃ j ∈ s, ¬Shallow τ.toCNF D fun π => P j ((projection γ).pull π)) < 1 := by
    refine (Law.pr_exists_mem_le_card_mul _ s (p := n / 2 ^ h) fun j hj => ?_).trans_lt ?_
    · obtain ⟨F, width, same⟩ := exists_dnf (narrow j hj)
      simpa only [same] using each F width
    · rw [← mul_div_assoc, div_lt_one (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_right n few).trans_lt hS
  obtain ⟨γ, -, good⟩ := Law.exists_not_of_pr_lt_one _ rare
  exact ⟨projection γ, projection_preserves γ, fun j hj => by_contra fun fails => good ⟨j, hj, fails⟩⟩

end Switching

open Switching
variable {q M k h S : ℕ}

/-- With as many shares as a term has literals, `S` DNFs collapse together to trees of height `k h`. -/
theorem switches_few_shares (τ : ThreeCNF) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k ≤ q)
    (hS : S * k < 2 ^ h) : Switches (lift q M τ).toCNF τ.toCNF S k (k * h) :=
  switches_of_pr_le hS fun _ narrow => switching_lemma_few_shares narrow hk hh hM hq

/-- With `h` times as many shares, they collapse to trees of height `h`. -/
theorem switches_many_shares (τ : ThreeCNF) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k * h ≤ q)
    (hS : S * (k * h) < 2 ^ h) : Switches (lift q M τ).toCNF τ.toCNF S k h :=
  switches_of_pr_le hS fun _ narrow => switching_lemma_many_shares narrow hk hh hM hq

end DepthHierarchy
