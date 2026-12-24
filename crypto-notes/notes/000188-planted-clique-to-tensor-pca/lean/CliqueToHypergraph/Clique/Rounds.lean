import CliqueToHypergraph.Clique.Sieve
import CliqueToHypergraph.Clique.Subsets

/-!
# From one rich set to the clique, in rounds

The paper calls the spectral algorithm of Alon, Krivelevich and Sudakov here. We count neighbors instead, in the manner
of Dekel, Gurel-Gurevich and Peres. Each round sieves a third of the vertices that are still fresh and multiplies the
richness by nine. Once the richness is `16 ln N`, the sieve makes no more mistakes.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {N κ : ℕ} {T q δ : ℝ} {U E : Finset (Fin N)} {find : Graph N → Finset (Fin N) → Finset (Fin N)}

/-- Except with probability `δ`, the map `find` turns any rich set that is chosen inside `U` into the clique. -/
def Recovers (κ : ℕ) (T : ℝ) (U : Finset (Fin N)) (find : Graph N → Finset (Fin N) → Finset (Fin N)) (δ : ℝ) : Prop :=
  ∀ V : Finset (Fin N) → Graph N → Finset (Fin N), (∀ X, ChosenInside U (V X)) →
    ((uniformSubset N κ).ex fun X => (withClique X).pr fun G => Rich T X (V X G) ∧ find G (V X G) ≠ X) ≤ δ

/-- What a round asks of the richness `T` and of the fraction `q` of fresh vertices. The rounds keep `T q²` fixed. -/
structure RoundBounds (N κ : ℕ) (T q : ℝ) : Prop where
  clique_le : κ ≤ N
  rich : 10000 ≤ T
  pos : 0 < q
  le_one : q ≤ 1
  dense : N ≤ 4 * (T * q ^ 2) * κ ^ 2
  enough : 1000 * T ≤ q ^ 2 * κ
  enough_at_last : 1000 * (144 * Real.log N) ^ 2 ≤ T * q ^ 2 * κ

namespace RoundBounds

theorem fresh (h : RoundBounds N κ T q) : 1000 * T ≤ q * κ :=
  h.enough.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one h.pos.le h.le_one two_ne_zero) κ.cast_nonneg)

theorem next (h : RoundBounds N κ T q) (early : T ≤ 16 * Real.log N) : RoundBounds N κ (9 * T) (q / 3) where
  clique_le := h.clique_le
  rich := by linarith [h.rich]
  pos := by linarith [h.pos]
  le_one := by linarith [h.le_one]
  dense := by linarith [h.dense]
  enough := le_of_mul_le_mul_left (a := T) (by
    linarith [h.enough_at_last, pow_le_pow_left₀ (by linarith [h.rich]) early 2]) (by linarith [h.rich])
  enough_at_last := by linarith [h.enough_at_last]

/-- The exponentially small errors beat the polynomial factors. -/
theorem exp_le (h : RoundBounds N κ T q) : 30000 * T ^ 2 * Real.exp (-(T / 16)) ≤ 1 / T := by
  have hT : 0 < T := by linarith [h.rich]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hT, one_mul]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 10)
  norm_num only [Nat.factorial]
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.rich 7) (pow_pos hT 3).le, pow_pos hT 3]

end RoundBounds

/-- We may suppose that a fresh part has half its share of the clique. -/
theorem ex_pr_le_of_share (hκ : κ ≤ N) (hq : 0 ≤ q) (large : q * N ≤ E.card) (enough : T / 16 ≤ q ^ 2 * κ / 2)
    (hδ : 0 ≤ δ) {bad : Finset (Fin N) → Graph N → Prop}
    (h : ∀ X, q * κ / 2 ≤ (X ∩ E).card → (withClique X).pr (bad X) ≤ δ) :
    ((uniformSubset N κ).ex fun X => (withClique X).pr (bad X)) ≤ δ + Real.exp (-(T / 16)) :=
  (Law.ex_le_add_pr _ hδ (fun _ => Law.pr_le_one _ _) fun X share => h X (not_lt.1 share)).trans <|
    add_le_add le_rfl ((pr_uniformSubset_few hκ E hq large).trans (Real.exp_le_exp.2 (neg_le_neg enough)))

/-- One round reduces recovery from richness `T` to recovery from richness `9 T`. -/
theorem Recovers.after_round (later : Recovers κ (9 * T) (U ∪ E) find (1 / (9 * T))) (h : RoundBounds N κ T q)
    (fresh : Disjoint E U) (large : q / 3 * N ≤ E.card) :
    Recovers κ T U (fun G V => find G (sieve T E G V)) (1 / T) := by
  intro V chosen
  have hT : 0 < T := by linarith [h.rich]
  have square : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith [h.rich])
  have round := ex_pr_le_of_share (T := T) (δ := 14000 * T ^ 2 * Real.exp (-(T / 16))) h.clique_le
    (by linarith [h.pos]) large (by linarith [h.enough]) (by positivity) fun X share =>
    ((chosen X).pr_sieve_not_rich_le (T' := 9 * T) hT.le fresh (by linarith) (by linarith [h.fresh]) share).trans <| by
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      rw [← le_sub_iff_add_le', div_le_iff₀ (pow_pos (by linarith [h.fresh]) 2)]
      linarith [mul_le_mul_of_nonneg_left h.dense hT.le, mul_le_mul_of_nonneg_right square (sq_nonneg (q * κ)),
        sq_nonneg (q * κ)]
  have later := later _ fun X => (chosen X).round T E
  refine le_trans ?_ ((add_le_add round later).trans ?_)
  · rw [← Law.ex_add]
    exact Law.ex_mono _ fun X => Law.pr_le_add _ fun G => by tauto
  · rw [mul_comm 9, ← div_div]
    linarith [h.exp_le, one_div_pos.2 hT, mul_le_mul_of_nonneg_right square (Real.exp_pos (-(T / 16))).le]

open Classical in
/-- Add to `V` all the vertices that pass. -/
def enlarge (T : ℝ) (G : Graph N) (V : Finset (Fin N)) : Finset (Fin N) := V ∪ sieve T Vᶜ G V

/-- The last round finds exactly the fresh vertices of the clique, and these find the others. -/
theorem recovers_at_last (h : RoundBounds N κ T q) (large : q * N ≤ Uᶜ.card) (late : 16 * Real.log N ≤ T) :
    Recovers κ T U (fun G V => enlarge T G (sieve T Uᶜ G V)) (1 / T) := by
  intro V chosen
  have hT : 0 < T := by linarith [h.rich]
  have union : N * Real.exp (-(T / 8)) ≤ Real.exp (-(T / 16)) := by
    refine (mul_le_mul_of_nonneg_right (Real.le_exp_log N) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine (ex_pr_le_of_share (T := T) (δ := 2 * Real.exp (-(T / 16))) h.clique_le h.pos.le large (by linarith [h.enough])
    (by positivity) fun X share => ?_).trans ?_
  · have many : T ≤ (X ∩ Uᶜ).card := by linarith [h.fresh]
    have rich : Rich T X (X ∩ Uᶜ) := ⟨card_pos.1 (Nat.cast_pos.1 (hT.trans_le many)), by
      rw [inter_eq_left.2 inter_subset_left, pow_two]; exact mul_le_mul_of_nonneg_right many (Nat.cast_nonneg _)⟩
    have fixed : ChosenInside (X ∩ Uᶜ) fun _ => X ∩ Uᶜ := ⟨fun _ => Subset.rfl, fun _ _ _ => rfl⟩
    refine (Law.pr_le_add _ fun G ⟨start, wrong⟩ => ?_).trans <| (add_le_add
      ((chosen X).pr_sieve_ne_le (X := X) hT.le disjoint_compl_left)
      (fixed.pr_sieve_ne_le (X := X) hT.le disjoint_compl_left)).trans (by linarith)
    by_contra! right
    refine wrong ?_
    simp only [enlarge, right.1 start, right.2 rich]
    rw [← sdiff_eq_inter_compl X (X ∩ Uᶜ), union_sdiff_of_subset inter_subset_left]
  · linarith [h.exp_le, Real.exp_pos (-(T / 16)),
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (by linarith [h.rich] : 1 ≤ T)) (Real.exp_pos (-(T / 16))).le]

/-! ## The cost of the rounds -/

/-- A circuit of size `s` computes the set `find G V` from the graph and the set `V`. -/
def RefinesIn (s : ℕ) (find : Graph N → Finset (Fin N) → Finset (Fin N)) : Prop :=
  HasCirc (fun (z : Graph N × (Fin N → Bool)) u => decide (u ∈ find z.1 (marked z.2))) s

private theorem marked_decide_mem (S : Finset (Fin N)) : (marked fun u => decide (u ∈ S)) = S := by ext; simp

theorem RefinesIn.mono {s t : ℕ} (h : RefinesIn s find) (le : s ≤ t) : RefinesIn t find := HasCirc.mono h le

theorem RefinesIn.easy {s t : ℕ} (h : RefinesIn s find) {V : Graph N → Finset (Fin N)}
    (hV : ∀ u, Easy t fun G => u ∈ V G) (u : Fin N) : Easy ((2 * s + 1) * (t + 1)) fun G => u ∈ find G (V G) :=
  ((Easy.bit (localCirc_apply (HasCirc.localCirc h) u)).call (f := fun G => (G, fun u => decide (u ∈ V G)))
    (IsProj.id.localCirc.prodMk (.pi fun u => (hV u).localCirc))).congr (by simp [marked_decide_mem])

theorem RefinesIn.comp {s t : ℕ} {first : Graph N → Finset (Fin N) → Finset (Fin N)} (h : RefinesIn s find)
    (h' : RefinesIn t first) : RefinesIn (s + t) fun G V => find G (first G V) := by
  simpa only [RefinesIn, marked_decide_mem, zero_add] using
    HasCirc.comp h ((IsProj.id.fst.hasCirc (s := 0)).prodMk h')

theorem refinesIn_sieve : ∃ K : ℕ, ∀ (N Z : ℕ) (T : ℝ), 2 ≤ Z → N ≤ Z →
    RefinesIn (Z ^ K) (enlarge (N := N) T) ∧ ∀ E : Finset (Fin N), RefinesIn (Z ^ K) (sieve T E) := by
  classical
  obtain ⟨K, small⟩ : ∃ K : ℕ, ∀ (N Z : ℕ) (T : ℝ) (op : Fin N → Prop → Prop → Prop), 2 ≤ Z → N ≤ Z →
      HasCirc (fun (z : Graph N × (Fin N → Bool)) u =>
        decide (op u (z.2 u) (Passes T (marked z.2) (adjacent z.1 u)))) (Z ^ K) := by
    apply Exists.intro
    intro N Z T op hZ hN
    apply HasCirc.mono
    · apply HasCirc.pi_const
      intro u
      apply easy_iff.1
      simp only [Passes, marked, div_le_iff₀ (two_pos (α := ℝ)), Real.sqrt_le_iff]
      easy_rules [Easy.op (op u)]
    · poly_size
  exact ⟨K, fun N Z T hZ hN => ⟨(small N Z T (fun _ a b => a ∨ ¬ a ∧ b) hZ hN).congr (by simp [enlarge, mem_sieve]),
    fun E => (small N Z T (fun u _ b => u ∈ E ∧ b) hZ hN).congr (by simp [mem_sieve])⟩⟩

/-- With `L` rounds before the last, we can start from any richness above `16 ln N / 9 ^ L`. -/
theorem exists_recovers_of_rounds {s : ℕ}
    (cost : ∀ T, RefinesIn s (enlarge (N := N) T) ∧ ∀ E : Finset (Fin N), RefinesIn s (sieve T E)) (L : ℕ)
    (h : RoundBounds N κ T q) (large : q * N ≤ Uᶜ.card) (rounds : 16 * Real.log N ≤ 9 ^ L * T) :
    ∃ find, RefinesIn ((L + 2) * s) find ∧ Recovers κ T U find (1 / T) := by
  induction L generalizing T q U with
  | zero =>
    exact ⟨_, ((cost T).1.comp ((cost T).2 Uᶜ)).mono (by omega), recovers_at_last h large (by linarith)⟩
  | succ L ih =>
    rcases le_total (16 * Real.log N) T with late | early
    · obtain ⟨find, small, works⟩ := ih h large
        (late.trans (le_mul_of_one_le_left (by linarith [h.rich]) (one_le_pow₀ (by norm_num))))
      exact ⟨find, small.mono (Nat.mul_le_mul_right _ (by omega)), works⟩
    have two : 2 ≤ Uᶜ.card := Nat.cast_le (α := ℝ).1 <| by
      push_cast
      linarith [h.fresh, h.rich, mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h.clique_le) h.pos.le]
    have third {k : ℕ} (le : Uᶜ.card ≤ 3 * k) : q / 3 * N ≤ k := by
      have : (Uᶜ.card : ℝ) ≤ 3 * k := by exact_mod_cast le
      linarith
    obtain ⟨E, fresh, half⟩ := exists_subset_card_eq (Nat.div_le_self Uᶜ.card 2)
    have rest : (U ∪ E)ᶜ.card + E.card = Uᶜ.card := by
      rw [compl_union, ← sdiff_eq_inter_compl, card_sdiff_add_card_eq_card fresh]
    obtain ⟨find, small, works⟩ := ih (U := U ∪ E) (h.next early) (third (by omega)) (rounds.trans_eq (by ring))
    exact ⟨_, (small.comp ((cost T).2 E)).mono (by linarith),
      works.after_round h (disjoint_compl_left.mono_left fresh) (third (by omega))⟩

/-- **Recovery.** A circuit of polynomial size turns a set of richness `T` into the clique, except with probability
`1 / T`. -/
theorem exists_recovers : ∃ K : ℕ, ∀ (N κ Z : ℕ) (T q : ℝ) (U : Finset (Fin N)), 2 ≤ Z → N ≤ Z → RoundBounds N κ T q →
    q * N ≤ Uᶜ.card → ∃ find, RefinesIn (Z ^ K) find ∧ Recovers κ T U find (1 / T) := by
  obtain ⟨K, cost⟩ := refinesIn_sieve
  apply Exists.intro
  intro N κ Z T q U hZ hN h large
  have rounds : 16 * Real.log N ≤ 9 ^ N * T := by
    have : (N : ℝ) ≤ 9 ^ N := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
    linarith [Real.log_le_self N.cast_nonneg, mul_le_mul_of_nonneg_left h.rich (N.cast_nonneg.trans this),
      N.cast_nonneg (α := ℝ)]
  obtain ⟨find, small, works⟩ := exists_recovers_of_rounds (fun T => cost N Z T hZ hN) N h large rounds
  refine ⟨find, small.mono ?_, works⟩
  · poly_size

end CliqueToHypergraph
