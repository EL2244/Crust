import MaxCutOneWay.Reduction.Retries
import MerklePuzzles.Method.Listing
import MerklePuzzles.Cost.Calls

/-!
# The inverter does the prover's job (Sections 3 and 4)

A false positive of the piece `W` is a clique `j` such that `W(j)` is a nonzero combination of the masks. Some mask `R`
then has a coefficient `θ ≠ 0`. The table `W - θ R` is uniform whatever `W` is, and `j` is one of its zeros modulo the
other masks. So we try every mask and coefficient, and give the inverter many retries on each.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

section
variable {k b r l : ℕ} [Fact (2 ≤ k)] [NeZero b] {F : Type} [Field F] [Fintype F]
  (inverter : Labels k b (Entry F r l) × (Fin l → F) → Law (Clique k b)) (m : ℕ) [NeZero m]

/-- One retry, which is disguised by the random symmetries of `findZero` and given to the inverter. -/
def askAgain (s : Labels k b (Entry F r l)) : Law (Clique k b) := (retry m s).bind ((cliques k b).findZero inverter)

/-- The inverter's answers for a piece and its masks: `m ^ (k + 1)` for each guess of a mask and its coefficient. -/
def listing (p : Labels k b (Fin (r + l) → F) × Labels k b (Masks F r l)) :
    Law ((Fin (r + 1) × F) × Fin (m ^ (k + 1)) → Clique k b) :=
  Law.pi fun i => askAgain inverter m fun e => masked i.1.1 i.1.2 (p.1 e) (p.2 e)

/-- The probability that all the retries on the index `s` miss the clique `j`. -/
def missed (j : Clique k b) (s : Labels k b (Entry F r l)) : ℝ := (askAgain inverter m s).pr (· ≠ j) ^ m ^ (k + 1)

/-- If a clique is not listed, then the retries for any one guess have missed it. -/
theorem pr_unlisted_le (W : Labels k b (Fin (r + l) → F)) (R : Labels k b (Masks F r l)) (j : Clique k b)
    (mask : Fin (r + 1)) (θ : F) : ((listing inverter m (W, R)).pr fun list => ∀ i, list i ≠ j) ≤
      missed inverter m j fun e => masked mask θ (W e) (R e) :=
  have nonneg (s) : 0 ≤ missed inverter m j s := pow_nonneg (Law.pr_nonneg _ _) _
  have le_one (s) : missed inverter m j s ≤ 1 := pow_le_one₀ (Law.pr_nonneg _ _) (Law.pr_le_one _ _)
  calc _ = ∏ g : Fin (r + 1) × F, missed inverter m j fun e => masked g.1 g.2 (W e) (R e) := by
        rw [listing, Law.pr_pi_forall _ fun _ j' => j' ≠ j, Fintype.prod_prod_type]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, missed]
    _ ≤ _ := (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {(mask, θ)}) (fun _ _ => nonneg _)
        fun _ _ _ => le_one _).trans_eq (Finset.prod_singleton ..)

/-- **Each false positive of each piece is missed with exponentially small probability.** This is where the worst case
disappears: the piece is arbitrary, and the inverter works only on uniform puzzles. -/
theorem listing_complete : (cliques k b).Complete (listing inverter m)
    (Real.exp (-(m * (recovery ((cliques k b).Φ F r l) inverter / 8)))) := by
  intro W j
  -- Fix the labels `a` of the masks on `j`. They decide whether `j` is a false positive.
  rw [(cliques k b).ex_plant j]
  refine Law.ex_le_const _ fun a => ?_
  simp only [Hypergraph.sum_plant]
  by_cases positive : FalsePositive ((cliques k b).sum W j) (∑ t, a t)
  swap
  · simpa only [positive, false_and, Law.pr_false, Law.ex_const] using (Real.exp_pos _).le
  -- For the right mask and coefficient, `j` is a zero of the masked table, whose other labels are uniform.
  obtain ⟨mask, θ, nonzero, zero⟩ := positive.exists_masked
  refine (Law.ex_mono _ fun R => (Law.pr_mono _ fun _ h => h.2).trans
    (pr_unlisted_le inverter m W ((cliques k b).plant j a R) j mask θ)).trans ?_
  rw [(cliques k b).ex_map_plant j a (fun e => bijective_masked mask nonzero (W e)) (missed inverter m j)]
  -- So the inverter finds `j` on average over these labels, and the retries find it for almost all of them.
  have finds := (cliques k b).findZero_finds inverter j (fun t => masked mask θ (W (t, (cliques k b).place t j)) (a t))
    (by rw [sum_masked]; exact positive.1.comp _ Fin.succAbove_right_injective) (by rw [sum_masked]; exact zero)
  exact (retries_find m j _ _ finds).trans_eq (by congr 1; ring)

end

/-! ## The cost -/

theorem mul_exp_neg_le_one {G t : ℕ} (le : G ≤ 2 ^ t) : G * Real.exp (-t) ≤ 1 := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul, ← Real.exp_one_pow]
  grw [← Real.exp_one_gt_two]
  exact_mod_cast le

-- Instance search finds the sizes of long tuples of tables.
set_option synthInstance.maxSize 2048

variable [Scale] [Model] (k b q r l : ℕ → ℕ) [∀ N, Fact (2 ≤ k N)] [∀ N, NeZero (b N)] [∀ N, Fact (q N).Prime]

/-- An algorithm of cost `n ^ (e + o(1))` inverts Φ with constant probability at the `good` lengths. -/
def HasInverter (good : Filter ℕ) (e : ℝ) : Prop :=
  ∃ inverter : ∀ N, Description (k N) (b N) (r N) (l N) (ZMod (q N)) × (Fin (l N) → ZMod (q N)) →
      Law (Clique (k N) (b N)),
    Samples e inverter ∧ ∀ᶠ N in good, 1 / 20 ≤ recovery Φ (inverter N)

/-- At the `good` lengths, the false positives of any piece can be listed at the cost `n ^ (L + o(1))`. Each is missed
with probability at most `1 / G`, for any polynomial `G` in the scale. -/
def HasListing (good : Filter ℕ) (L : ℝ) : Prop :=
  ∀ G : ℕ → ℕ, Poly G → ∃ (length : ℕ → ℕ) (ε : ℕ → ℝ)
    (list : ∀ N, Labels (k N) (b N) (Fin (r N + l N) → ZMod (q N)) ×
      Labels (k N) (b N) (Masks (ZMod (q N)) (r N) (l N)) → Law (Fin (length N) → Clique (k N) (b N))),
    Param length ∧ Grows length L ∧ Samples L list ∧ (∀ N, G N * ε N ≤ 1) ∧
      ∀ᶠ N in good, (cliques (k N) (b N)).Complete (list N) (ε N)

variable {k b q r l} [Param k] [Small k] [Param b] [Param q] [Small q] [Param r] [Small r] [Param l] [Small l]
  {δ e ρ : ℝ} [vertices : Grows b δ] {good : Filter ℕ}

section
variable {inverter : ∀ N, Labels (k N) (b N) (Entry (ZMod (q N)) (r N) (l N)) × (Fin (l N) → ZMod (q N)) →
    Law (Clique (k N) (b N))}
  (cost : Samples e inverter) (tables : 2 * δ ≤ e) (m : ℕ → ℕ) [∀ N, NeZero (m N)] [Param m]
include cost tables

/-- A retry costs as much as one call to the inverter. -/
theorem samples_askAgain : Samples e fun N => askAgain (inverter N) (m N) := by
  have := vertices.nonneg
  have := cost.nonneg
  have : Count (fun N => Fin ((k N).choose 2) × Fin (b N) × Fin (b N)) e := Count.infer
  have _ {X : ℕ → Type} [∀ N, Stored (X N)] : Local fun N (_ : X N) => (default : Fin ((k N).choose 2)) :=
    .fin_numeral 0
  have redrawing : Fast e fun N (p : Labels (k N) (b N) (Entry (ZMod (q N)) (r N) (l N)) ×
      (Fin (k N) × Fin (b N) → ZMod (m N)) × Labels (k N) (b N) (Entry (ZMod (q N)) (r N) (l N))) =>
      keepBetween (fun v => p.2.1 v = 0) p.1 p.2.2 := Fast.of_local (by unfold keepBetween; locality)
  have disguising : Fast e fun N (p : Labels (k N) (b N) (Entry (ZMod (q N)) (r N) (l N)) ×
      Disguise (Clique (k N) (b N)) (Fin ((k N).choose 2)) (ZMod (q N)) (r N) (l N)) =>
      (cliques (k N) (b N)).disguise p.1 p.2 := Fast.of_local
  have asking : Samples e fun N => (cliques (k N) (b N)).findZero (inverter N) :=
    Samples.draw ((cost.comp disguising).step fun _ p j => j - p.2.shift)
  exact Samples.draw (k := fun N s (c : (Fin (k N) × Fin (b N) → ZMod (m N)) × _) =>
    (cliques (k N) (b N)).findZero (inverter N) (keepBetween (fun v => c.1 v = 0) s c.2)) (asking.comp redrawing)

/-- There are only `n ^ o(1)` guesses, so the list costs as much as the retries for one of them. -/
theorem samples_listing [retries : Grows (fun N => m N ^ (k N + 1)) ρ] :
    Samples (ρ + e) fun N => listing (inverter N) (m N) := by
  have := vertices.nonneg
  have := retries.nonneg
  have : Param fun N => m N ^ (k N + 1) := Param.pow retries.poly
  have guesses : Fast (ρ + e) fun N
      (p : Labels (k N) (b N) (Fin (r N + l N) → ZMod (q N)) × Labels (k N) (b N) (Masks (ZMod (q N)) (r N) (l N)))
      (i : (Fin (r N + 1) × ZMod (q N)) × Fin (m N ^ (k N + 1))) e => masked i.1.1 i.1.2 (p.1 e) (p.2 e) :=
    Fast.of_local
  exact Samples.each guesses (samples_askAgain cost tables m)

end

/-- **An inverter lists the false positives,** with about `(log n) ^ (k + 1)` retries for each guess. -/
theorem HasInverter.hasListing (h : HasInverter k b q r l good e) (tables : 2 * δ ≤ e)
    (retries : ∀ c : ℕ, Grows (fun N => (c * logScale N) ^ k N) ρ) : HasListing k b q r l good (ρ + e) := by
  intro G poly
  obtain ⟨inverter, cost, succeeds⟩ := h
  have := vertices.nonneg
  have := cost.nonneg
  have := (retries 0).nonneg
  -- If `G` has `c log n` bits, then `160 c log n` colours are enough.
  obtain ⟨c, short⟩ := poly.exists_lt_two_pow
  obtain ⟨m, _, _, _, _, enough⟩ : ∃ m : ℕ → ℕ, (∀ N, NeZero (m N)) ∧ Param m ∧ Small m ∧
      Grows (fun N => m N ^ k N) ρ ∧ ∀ N, 160 * (c * logScale N) ≤ m N :=
    ⟨fun N => 160 * (c + 1) * logScale N, fun N => ⟨(Nat.mul_pos (by omega) (Nat.succ_pos _)).ne'⟩, inferInstance,
      inferInstance, retries _, fun N => by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)⟩
  have many : Grows (fun N => m N ^ (k N + 1)) ρ := (.infer : Grows (fun N => m N ^ k N * m N) ρ)
  have : Param fun N => m N ^ (k N + 1) := Param.pow many.poly
  have asked := cost.call
    (fun N (p : Labels (k N) (b N) (Entry (ZMod (q N)) (r N) (l N)) × (Fin (l N) → ZMod (q N))) =>
      (byEdge.symm p.1, p.2)) ((local_byEdge_symm.comp Local.id.fst).pair Local.id.snd)
  -- The list has one entry for each call.
  let length (N : ℕ) := count ((Fin (r N + 1) × ZMod (q N)) × Fin (m N ^ (k N + 1)))
  have param : Param length := Index.param
  have few : Grows length ρ := (Count.infer (J := fun N => (Fin (r N + 1) × ZMod (q N)) × Fin (m N ^ (k N + 1)))).grows
  have numbered := (samples_listing asked tables m).step (fun N _ list (i : Fin (length N)) => list (number.symm i))
    (.table (Local.id.fst.snd.app Local.id.snd.ofNumber))
  -- It misses a false positive with probability `exp (-c log n)`.
  refine ⟨length, _, _, param, few.mono, numbered, fun N => mul_exp_neg_le_one (short N).le, ?_⟩
  filter_upwards [succeeds] with N succeeds
  refine ((listing_complete (fun p => inverter N (byEdge.symm p.1, p.2)) (m N)).renumber number.symm).mono ?_
  have : 160 * ((c * logScale N : ℕ) : ℝ) ≤ m N := by exact_mod_cast enough N
  rw [recovery_byEdge, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left succeeds (m N).cast_nonneg]

end MaxCutOneWay
