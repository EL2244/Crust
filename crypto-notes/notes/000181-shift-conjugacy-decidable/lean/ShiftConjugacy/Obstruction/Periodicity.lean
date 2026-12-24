import ShiftConjugacy.Obstruction.PositiveSteps
/-!
# The sign-gyration number modulo k depends on the entries only modulo k^k

Each of its terms looks at one orbit of length k or at two of length at most k/2, and so at no more than k edges of R.
Hence it is a polynomial of degree at most k in each entry of R, in the sense that its differences of order k + 1
vanish. Such a function with values modulo k has period k^k. This is what will give a meaning to negative entries.
-/
namespace ShiftConjugacy.SignGyration
open Finset

/-! ## Differences -/

section
variable {M : Type} [AddCommGroup M]

/-- A function of degree `d` with values modulo k has period k^d. Over one period of its difference it gains a constant,
and k of these constants make 0. -/
theorem periodic_of_differences {k d : ℕ} {φ : ℕ → ZMod k} (h : ∀ n, (fwdDiff 1)^[d + 1] φ n = 0) (n : ℕ) :
    φ (n + k ^ d) = φ n := by
  induction d generalizing φ n with
  | zero => exact sub_eq_zero.1 (h n)
  | succ d ih =>
    have gain (n : ℕ) : φ (n + k ^ d) = φ n + (φ (k ^ d) - φ 0) := by
      induction n with
      | zero => simp
      | succ n e =>
        have : φ _ - φ _ = φ _ - φ _ := ih (φ := fwdDiff 1 φ) h n
        rw [add_right_comm]
        linear_combination this + e
    have gains (c : ℕ) : φ (n + k ^ d * c) = φ n + c * (φ (k ^ d) - φ 0) := by
      induction c with
      | zero => simp
      | succ c e => rw [mul_add_one, ← add_assoc, gain, e]; push_cast; ring
    rw [pow_succ, gains, ZMod.natCast_self, zero_mul, add_zero]

/-- The difference of a function of sets with respect to each of the elements `0, …, d - 1`. -/
def mixedDifference : ℕ → (Finset ℕ → M) → Finset ℕ → M
  | 0, F, s => F s
  | d + 1, F, s => mixedDifference d F (insert d s) - mixedDifference d F s

variable {d : ℕ} {F F' : Finset ℕ → M} {s : Finset ℕ}

theorem mixedDifference_add :
    mixedDifference d (fun s => F s + F' s) s = mixedDifference d F s + mixedDifference d F' s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [mixedDifference, ih]; abel

theorem mixedDifference_sum {α : Type} {t : Finset α} {F : α → Finset ℕ → M} :
    mixedDifference d (fun s => ∑ x ∈ t, F x s) s = ∑ x ∈ t, mixedDifference d (F x) s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [mixedDifference, ih, sum_sub_distrib]

/-- It vanishes on a function that looks at fewer than `d` elements. -/
theorem mixedDifference_indicator {T : Finset ℕ} (hT : #T < d) (w : M) :
    mixedDifference d (fun s => if T ⊆ s then w else 0) s = 0 := by
  obtain ⟨n, hn, out⟩ := exists_mem_notMem_of_card_lt_card (t := range d) (hT.trans_eq (card_range d).symm)
  clear hT
  have ignore (d : ℕ) (s) : mixedDifference d (fun s => if T ⊆ s then w else 0) (insert n s) =
      mixedDifference d (fun s => if T ⊆ s then w else 0) s := by
    induction d generalizing s with
    | zero => simp only [mixedDifference, subset_insert_iff_of_notMem out]
    | succ d ih => rw [mixedDifference, insert_comm, ih, ih]; rfl
  rw [mem_range] at hn
  induction d, hn using Nat.le_induction generalizing s with
  | base => rw [mixedDifference, ignore, sub_self]
  | succ d _ ih => rw [mixedDifference, ih, ih, sub_self]

/-- On a function of the size of the set, it is the ordinary difference of order `d`. -/
theorem mixedDifference_card {φ : ℕ → M} {Z : Finset ℕ} {n : ℕ} (h : ∀ s ⊆ Z, F s = φ (n + #s)) (hs : s ⊆ Z)
    (hd : ∀ i < d, i ∈ Z ∧ i ∉ s) : mixedDifference d F s = (fwdDiff 1)^[d] φ (n + #s) := by
  induction d generalizing s with
  | zero => exact h s hs
  | succ d ih =>
    obtain ⟨inZ, out⟩ := hd d d.lt_succ_self
    rw [mixedDifference, ih hs fun i hi => hd i (by omega), ih (insert_subset inZ hs), card_insert_of_notMem out,
      Function.iterate_succ_apply']
    · rfl
    · intro i hi
      simpa [hi.ne] using hd i (by omega)

end

/-! ## Adding parallel edges -/

variable {E F ι κ : Type} [Edges E] [Edges F] [Fintype ι] [Fintype κ] {k : ℕ}

/-! Some edges of a graph `U` are `extra`, and each of these has an `index`. For a set `s` of indices, we look at the
graph that keeps only the extra edges with an index in `s`. -/

section
variable (U : Finset E) (H : Finset F) (extra : E → Prop) [DecidablePred extra] (index : E → ℕ)

/-- The indices of the extra edges on an orbit of length `j`. -/
def indicesUsed (j : ℕ) (x : ℤ → E × F) : Finset ℕ :=
  ((range j).filter fun t : ℕ => extra (x t).1).image fun t : ℕ => index (x t).1

/-- An orbit survives when all its edges are kept, and its base point stays the same. -/
theorem bases_kept (j : ℕ) (s : Finset ℕ) :
    bases j (cycles (concat (U.filter fun e => extra e → index e ∈ s) H) j) (reading name) =
      (bases j (cycles (concat U H) j) (reading name)).filter (indicesUsed extra index j · ⊆ s) := by
  ext x
  rw [mem_filter]
  simp only [indicesUsed, mem_filter, mem_bases, mem_cycles, IsPath, mem_concat, image_subset_iff, mem_range]
  constructor
  · rintro ⟨⟨path, period⟩, base⟩
    exact ⟨⟨⟨fun t => by have := path t; tauto, period⟩, base⟩, fun t ht => by have := path t; tauto⟩
  · rintro ⟨⟨⟨path, period⟩, base⟩, used⟩
    have kept (t : ℤ) : extra (x t).1 → index (x t).1 ∈ s := by
      rw [← period.apply_natMod]
      exact fun e => used _ ⟨Int.natMod_lt period.pos.ne', e⟩
    exact ⟨⟨fun t => by have := path t; have := kept t; tauto, period⟩, base⟩

/-- The sign-gyration number modulo k is a function of `s` of degree at most k. -/
theorem exists_low_degree : ∃ Φ : Finset ℕ → ZMod k, mixedDifference (k + 1) Φ ∅ = 0 ∧
    ∀ s, Φ s = graphClass k (U.filter fun e => extra e → index e ∈ s) H := by
  let T : ℕ → (ℤ → E × F) → Finset ℕ := indicesUsed extra index
  let B j := bases j (cycles (concat U H) j) (reading name)
  have card j x : #(T j x) ≤ j := card_image_le.trans ((card_filter_le _ _).trans (card_range j).le)
  have sub : ∀ j s, _ = (B j).filter (T j · ⊆ s) := bases_kept U H extra index
  -- Each term of the number for the whole graph is there as soon as at most k particular edges are kept.
  refine ⟨fun s => ∑ x ∈ B k, (if T k x ⊆ s then (start k (reading name (regroup x)) : ZMod k) else 0) +
    ∑ j ∈ range (k / 2 + 1), ∑ x ∈ B j, ∑ y ∈ B j, if T j x ∪ T j y ⊆ s then
      (if necklace j (reading name x) < necklace j (reading name y) ∧
        necklace j (reading name (regroup y)) < necklace j (reading name (regroup x)) then halfTurns j k else 0) else 0,
    ?_, ?_⟩
  · simp only [mixedDifference_add, mixedDifference_sum]
    rw [sum_eq_zero fun x _ => mixedDifference_indicator (Nat.lt_succ_of_le (card k x)) _, zero_add]
    refine sum_eq_zero fun j hj => sum_eq_zero fun x _ => sum_eq_zero fun y _ => mixedDifference_indicator ?_ _
    have := (card_union_le (T j x) (T j y)).trans (add_le_add (card j x) (card j y))
    have := mem_range.1 hj
    omega
  · intro s
    simp only [graphClass, recodingClass, signGyration, gyration, sign_eq, sub, sum_filter, union_subset_iff]
    refine congrArg _ (sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_)
    by_cases h : T j x ⊆ s
    · rw [ite_eq_left h]
      exact sum_congr rfl fun y _ => if_congr (and_iff_right h) rfl rfl
    · simp [h]

end

variable [DecidableEq ι] [DecidableEq κ] (a : ι ↪ ℕ) (b : κ ↪ ℕ) (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ)

/-- Adding k^k parallel edges changes nothing. -/
theorem natClass_add_single (i : ι) (j : κ) :
    natClass k a b (R + Matrix.single i j (k ^ k)) S = natClass k a b R S := by
  classical
  suffices ∀ n, (fwdDiff 1)^[k + 1] (fun n => natClass k a b (R + Matrix.single i j n) S) n = 0 by
    simpa using periodic_of_differences this 0
  intro n
  -- The extra edges are k + 1 more from i to j, with names beyond those in use.
  let G := graph a b (R + Matrix.single i j n)
  let N := G.sup Edge.num + 1
  have old {e} (he : e ∈ G) : ¬ N ≤ e.num := not_le.2 (Nat.lt_succ_of_le (le_sup he))
  let new (t : ℕ) : Edge ℕ := ⟨a i, b j, N + t⟩
  obtain ⟨Φ, low, eq⟩ :=
    exists_low_degree (k := k) (G ∪ (range (k + 1)).image new) (graph b a S) (N ≤ ·.num) (·.num - N)
  rw [← low]
  refine (mixedDifference_card (Z := range (k + 1)) (n := n) (fun s hs => ?_) (empty_subset _) (by simp)).symm
  refine (eq s).trans (graphClass_congr (Counts.sameCounts (fun f => ?_) counts_graph) fun _ => rfl)
  rw [sum_filter, sum_union, sum_image, sum_congr rfl fun e he => ite_eq_left fun h => absurd h (old he), counts_graph]
  · simp [new, src, tgt, inter_eq_right.2 hs, Matrix.single_apply, add_mul, sum_add_distrib, ite_and, add_assoc]
  · intro t _ t' _ h
    simpa [new] using h
  · refine disjoint_left.2 fun e he h => ?_
    obtain ⟨t, -, rfl⟩ := mem_image.1 h
    exact old he (Nat.le_add_right _ _)

/-- **The entries of R may be reduced modulo k^k.** -/
theorem natClass_mod_left : natClass k a b (R.map (· % k ^ k)) S = natClass k a b R S := by
  have add (X : Matrix ι κ ℕ) : ∀ R, natClass k a b (R + k ^ k • X) S = natClass k a b R S := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X Y hX hY => exact fun R => by rw [smul_add, ← add_assoc, hY, hX]
    | h_std_basis i j n =>
      induction n with
      | zero => simp
      | succ n ih =>
        intro R
        rw [Matrix.single_add, smul_add, ← add_assoc, Matrix.smul_single _ i j 1, smul_eq_mul, mul_one,
          natClass_add_single, ih]
  rw [← add (R.map (· / k ^ k))]
  exact congrArg (natClass k a b · S) (Matrix.ext fun i j => Nat.mod_add_div _ _)

end ShiftConjugacy.SignGyration
