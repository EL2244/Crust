import PermutablePRP.Background.Hybrid
import PermutablePRP.Tables.Bijection
import PermutablePRP.Tables.Hypergeometric

/-!
# Hypergeometric tables give a uniform permutation (Lemma 7.5)

The probability of a permutation is the product of those of its tables, and this product telescopes to `1 / N!`. If the tables
are only nearly hypergeometric, their errors add up.
-/

noncomputable section
namespace PermutablePRP
open Equiv Finset Function
open scoped Nat

variable {N : ℕ}

/-! ## The telescoping product -/

theorem prod_words_succ (n : ℕ) (f : Word → ℝ) : ∏ u ∈ words (n + 1), f u = ∏ u ∈ words n, f (false :: u) * f (true :: u) := by
  have longer : words (n + 1) = (univ ×ˢ words n).image fun p : Bool × Word => p.1 :: p.2 := by
    ext (_ | ⟨_ | _, u⟩) <;> simp
  rw [longer, prod_image fun _ _ _ _ h => Prod.ext_iff.2 (List.cons.inj h), prod_product, Fintype.prod_bool, prod_mul_distrib,
    mul_comm]

theorem prod_rects (f : Rect → ℝ) :
    ∏ r ∈ rects N, f r = ∏ i ∈ range (width N), ∏ j ∈ range (width N), ∏ u ∈ words i, ∏ v ∈ words j, f (u, v) := by
  have byLength (g : Word → ℝ) : ∏ u ∈ (range (width N)).biUnion words, g u = ∏ i ∈ range (width N), ∏ u ∈ words i, g u :=
    prod_biUnion fun i _ j _ ne => disjoint_left.2 fun u hi hj => ne ((mem_words.1 hi).symm.trans (mem_words.1 hj))
  simp only [rects, prod_product, byLength]
  exact prod_congr rfl fun i _ => prod_comm

/-- The paper's `P_{i,j}`: the product of the factorials of the counts of all rectangles of one shape. -/
def factorials (C : Counts) (i j : ℕ) : ℝ := ∏ u ∈ words i, ∏ v ∈ words j, ((C u v)! : ℝ)

theorem Consistent.prod_probability {C : Counts} (h : Consistent N C) : ∏ r ∈ rects N, (tableAt C r).probability = 1 / N ! := by
  let P := factorials C
  have nonzero (i j : ℕ) : P i j ≠ 0 := (prod_pos fun u _ => prod_pos fun v _ => Nat.cast_pos.2 (Nat.factorial_pos _)).ne'
  -- The row sums, the column sums, the totals and the entries of one shape are the counts of four neighboring shapes.
  have shape (i j : ℕ) (hi : i < width N) (hj : j < width N) : ∏ u ∈ words i, ∏ v ∈ words j, (tableAt C (u, v)).probability =
      (P i (j + 1) / P (i + 1) (j + 1)) / (P i j / P (i + 1) j) := by
    trans P (i + 1) j * P i (j + 1) / (P i j * P (i + 1) (j + 1))
    · simp only [P, factorials, prod_words_succ, ← prod_mul_distrib, ← prod_div_distrib]
      refine prod_congr rfl fun u hu => prod_congr rfl fun v hv => ?_
      have mem : (u, v) ∈ rects N := mem_rects.2 ⟨(mem_words.1 hu).trans_lt hi, (mem_words.1 hv).trans_lt hj⟩
      rw [Table.probability, h.margins_tableAt mem, h.total_marginsAt mem]
      rfl
    · field_simp [nonzero]
  have telescope (f : ℕ → ℝ) (hf : ∀ i, f i ≠ 0) (n : ℕ) : ∏ i ∈ range n, f (i + 1) / f i = f n / f 0 :=
    prod_range_induction _ (f · / f 0) (div_self (hf 0)) n fun i _ => by field_simp [hf]
  have row (i : ℕ) (hi : i ∈ range (width N)) :
      ∏ j ∈ range (width N), ∏ u ∈ words i, ∏ v ∈ words j, (tableAt C (u, v)).probability =
        (P (i + 1) 0 / P (i + 1) (width N)) / (P i 0 / P i (width N)) := by
    rw [prod_congr rfl fun j hj => shape i j (mem_range.1 hi) (mem_range.1 hj),
      telescope (fun j => P i j / P (i + 1) j) fun _ => div_ne_zero (nonzero _ _) (nonzero _ _)]
    field_simp [nonzero]
  -- A piece of one row or of one column has at most one dot.
  have thin (i j : ℕ) (hi : i ≤ width N) (hj : j ≤ width N) (last : i = width N ∨ j = width N) : P i j = 1 := by
    refine prod_eq_one fun u hu => prod_eq_one fun v hv => ?_
    obtain rfl := mem_words.1 hu
    obtain rfl := mem_words.1 hv
    have single {w : Word} (hw : w.length = width N) : size N w ≤ 1 := (size N w).eq_zero_or_pos.elim (by omega) fun pos => by
      obtain ⟨x, rfl⟩ := exists_of_size_pos hw pos
      simp
    have le : C u v ≤ 1 := last.elim (fun e => ((h.columns u hi).le hj).trans (h.fullWidth u ▸ single e))
      fun e => ((h.rows v hj).le hi).trans (h.fullHeight v ▸ single e)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with e | e <;> simp [e]
  have whole : P 0 0 = N ! := by simp [P, factorials, words, h.fullWidth]
  rw [prod_rects, prod_congr rfl row, telescope (fun i => P i 0 / P i (width N)) fun _ => div_ne_zero (nonzero _ _) (nonzero _ _)]
  simp [thin, whole]

/-! ## Random rules

Each rectangle makes its choice with its own sample of `μ`. The samples are indexed by names of rectangles. -/

variable {ι : Type} [Fintype ι] {name : Rect → ι} {μ ν : Law (Margins → ℕ)} {ε : ℝ}

/-- The permutation that results. -/
def randomPerm (N : ℕ) (name : Rect → ι) (μ : Law (Margins → ℕ)) : Law (Perm (Fin N)) :=
  (μ.iid ι).map fun choice => Rule.perm (fun r => choice (name r)) N

/-- The table that results for the margins `m`. -/
def randomTable (μ : Law (Margins → ℕ)) (m : Margins) : Law Table := μ.map fun choice => m.table (choice m)

variable (distinct : Set.InjOn name (rects N))
include distinct

/-- **Lemma 7.5.** -/
theorem randomPerm_eq_unif (exact : ∀ m : Margins, m.Balanced → m.total ≤ N → randomTable μ m = hypergeometric m) :
    randomPerm N name μ = unif _ := by
  refine Law.ext_mass fun π => ?_
  have hπ := consistent_count π
  have own := Law.pi_map_comp (fun _ : ι => μ) (e := fun r : rects N => name r) distinct.injective
  calc (randomPerm N name μ).mass π
      = (μ.iid (rects N)).pr fun choice => ∀ r : rects N,
          (marginsAt (count π) r).table (choice r (marginsAt (count π) r)) = tableAt (count π) r := by
        rw [Law.iid, ← own]
        exact Law.pr_congr (μ.iid ι) fun choice => (Rule.perm_eq_iff _).trans Subtype.forall'
    _ = ∏ r : rects N, (randomTable μ (marginsAt (count π) r)).mass (tableAt (count π) r) :=
        Law.pr_pi_forall _ fun (r : rects N) (choice : Margins → ℕ) =>
          (marginsAt (count π) r).table (choice (marginsAt (count π) r)) = tableAt (count π) r
    _ = ∏ r ∈ rects N, (tableAt (count π) r).probability := by
        refine (prod_congr rfl fun ⟨r, hr⟩ _ => ?_).trans (prod_coe_sort ..)
        rw [exact _ (hπ.balanced hr) (hπ.total_le hr), mass_hypergeometric (hπ.balanced hr), ite_eq_left (hπ.margins_tableAt hr)]
    _ = (unif _).mass π := by rw [hπ.prod_probability, mass_unif, Fintype.card_perm, Fintype.card_fin]

omit [Fintype ι] in
/-- When the other choices are fixed, a rectangle's margins are fixed too, and its choice matters only through its table. -/
theorem exists_margins [DecidableEq ι] (choice : ι → Margins → ℕ) (i : ι) : ∃ m : Margins, m.Balanced ∧ m.total ≤ N ∧
    ∀ f g : Margins → ℕ, m.table (f m) = m.table (g m) →
      Rule.perm (fun r => update choice i f (name r)) N = Rule.perm (fun r => update choice i g (name r)) N := by
  obtain ⟨m, balanced, le, margins⟩ : ∃ m : Margins, m.Balanced ∧ m.total ≤ N ∧ ∀ r ∈ rects N, name r = i →
      ∀ g, marginsAt (Rule.counts (fun r => update choice i g (name r)) N) r = m := by
    by_cases used : ∃ r ∈ rects N, name r = i
    · obtain ⟨r, hr, rfl⟩ := used
      have h := Rule.consistent_counts (N := N) fun r => choice (name r)
      refine ⟨_, h.balanced hr, h.total_le hr, fun r' hr' same g => ?_⟩
      obtain rfl := distinct hr' hr same
      have ⟨hu, hv⟩ := mem_rects.1 hr
      ext <;> refine Rule.counts_congr fun s hs => update_of_ne (fun same => ?_) ..
      all_goals
        obtain rfl := distinct (mem_rects_of_mem_around hs (by grind) (by grind)) hr same
        simp [mem_around, mem_prefixes] at hs
    · exact ⟨⟨0, 0, 0, 0⟩, rfl, Nat.zero_le _, fun r hr same => absurd ⟨r, hr, same⟩ used⟩
  refine ⟨m, balanced, le, fun f g same => (Rule.perm_eq_iff _).2 fun r hr => Eq.trans ?_ ((Rule.perm_eq_iff _).1 rfl r hr)⟩
  by_cases here : name r = i
  · rw [Rule.marginsAt_perm _ hr, margins r hr here]
    simpa only [Rule.table, here, update_self] using same
  · simp only [Rule.table, update_of_ne here]

/-- Replacing the distribution of one table after another. -/
theorem close_randomPerm (close : ∀ m : Margins, m.Balanced → m.total ≤ N → Close ε (randomTable μ m) (randomTable ν m)) :
    Close (Fintype.card ι * ε) (randomPerm N name μ) (randomPerm N name ν) := by
  classical
  intro E
  simp only [randomPerm, Law.pr_eq, Law.ex_map]
  refine abs_ex_pi_sub_le fun choice i => ?_
  obtain ⟨m, balanced, le, only⟩ := exists_margins distinct choice i
  have corner (f : Margins → ℕ) := only f (fun _ => (m.table (f m)).t₀₀) <| by
    simpa only [balanced.margins_table] using (m.table (f m)).table_margins.symm
  simpa only [randomTable, Law.pr_eq, Law.ex_map, ← corner] using
    close m balanced le fun T => E (Rule.perm (fun r => update choice i (fun _ => T.t₀₀) (name r)) N)

/-- Nearly hypergeometric tables give a nearly uniform permutation. -/
theorem close_randomPerm_unif (close : ∀ m : Margins, m.Balanced → m.total ≤ N → Close ε (randomTable μ m) (hypergeometric m)) :
    Close (Fintype.card ι * ε) (randomPerm N name μ) (unif _) := by
  -- An exact rule draws a table in advance for each of the finitely many margins that can occur.
  let possible : Finset Margins := (range (N + 1) ×ˢ range (N + 1) ×ˢ range (N + 1) ×ˢ range (N + 1)).image
    fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  let ν : Law (Margins → ℕ) :=
    (Law.pi fun m : possible => hypergeometric m).map fun T m => if h : m ∈ possible then (T ⟨m, h⟩).t₀₀ else 0
  have exact (m : Margins) (balanced : m.Balanced) (le : m.total ≤ N) : randomTable ν m = hypergeometric m := by
    have mem : m ∈ possible := mem_image.2 ⟨(m.r₀, m.r₁, m.s₀, m.s₁), by
      simp only [mem_product, mem_range]; unfold Margins.Balanced Margins.total at *; omega, rfl⟩
    refine Eq.trans ?_ (Law.pi_map_apply (fun m : possible => hypergeometric m) ⟨m, mem⟩)
    refine Law.map_congr_support (μ := Law.pi fun m : possible => hypergeometric m) fun T hT => ?_
    have margins : (T ⟨m, mem⟩).margins = m := by_contra fun ne =>
      Law.mem_support.1 (Law.mem_support_pi.1 hT ⟨m, mem⟩) (by rw [mass_hypergeometric balanced, ite_eq_right ne])
    simpa only [dite_eq_left mem, margins] using (T ⟨m, mem⟩).table_margins
  rw [← randomPerm_eq_unif distinct exact]
  exact close_randomPerm distinct fun m balanced le => exact m balanced le ▸ close m balanced le

end PermutablePRP
