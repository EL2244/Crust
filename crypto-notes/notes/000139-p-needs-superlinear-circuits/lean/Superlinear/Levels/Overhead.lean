import Superlinear.Oracles.Pooling
import Superlinear.Levels.Sizes

/-! # Look-ups and translations from the tools (Lemma 19.3, Steps 2 to 4)

If the oracle can be removed, many runs of a program are together close to a signed sum, and each further multiple of
the size gives a further multiple of the accuracy. That is what an overhead means in Definitions 7.6 and 7.7. Look-ups
are send-receive, and a translation is a permutation, so both have programs. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {α β γ : Type} {F : α → β → ℝ} {N b p c κ w z data scale bound : ℕ}

/-! ## From programs to signed sums -/

/-- A mixture of small weight has small values. -/
theorem Mixture.abs_le {Λ : Type} {S : Finset Λ} {D : (Λ → α × β) → ℝ} {ε : ℝ} (h : Mixture S D ε) (q : Λ → α × β) :
    |D q| ≤ ε := by
  induction h with
  | product c K unit small eq =>
    rw [eq, abs_mul, abs_prod]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg c) ?_) small
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => (unit l).abs_le _ _
  | add _ _ le eq ih ih' =>
    rw [eq]
    exact (abs_add_le _ _).trans ((add_le_add ih ih').trans le)

variable [Strings α] [Strings β] [Strings γ]

/-- **Step 2.** Runs of a program that cost at most `E` in all are within `1 / 2 ^ E` of a signed sum of size
`O(scale * E)`. The last batch is filled up with an input and output that the program accepts. -/
theorem Runs.near_signedSum (h : Runs O N F c) (removable : O.Removable scale) (batch : 0 < N) {idle : α × β}
    (accepted : F idle.1 idle.2 = 1) : ∃ E₀, ∀ E ≥ E₀, ∀ (Λ : Type) [Fintype Λ], (Fintype.card Λ + N) * c ≤ E →
      ∃ Φ : (Λ → α × β) → ℝ, IsSignedSum Φ (10 * scale * E) ∧ ∀ q, |Φ q - ∏ l, F (q l).1 (q l).2| ≤ 1 / 2 ^ E := by
  have : Nonempty (Fin N) := ⟨⟨0, batch⟩⟩
  obtain ⟨E₀, pooled⟩ := (h.each (N' := 1) (Fin N) (by simp)).pooled removable
  refine ⟨E₀, fun E large Λ _ budget => ?_⟩
  -- Place the runs in `k` batches.
  obtain ⟨k, enough, few⟩ : ∃ k, Fintype.card Λ < N * k ∧ N * k ≤ Fintype.card Λ + N :=
    ⟨_, Nat.lt_mul_div_succ _ batch, Nat.add_le_add_right (Nat.mul_div_le _ N) N⟩
  obtain ⟨slot⟩ : Nonempty (Λ ↪ Fin k × Fin N) := Function.Embedding.nonempty_of_card_le (by lengths; linarith)
  let filled (q : Λ → α × β) : Fin k × Fin N → α × β := Function.extend slot q fun _ => idle
  have product (q : Λ → α × β) : ∏ l, F (q l).1 (q l).2 = ∏ i, ∏ j, F (filled q (i, j)).1 (filled q (i, j)).2 := by
    rw [← Fintype.prod_prod_type fun s => F (filled q s).1 (filled q s).2]
    refine Fintype.prod_of_injective slot slot.injective _ _ (fun s outside => ?_) fun l => ?_
    · simpa only [filled, Function.extend_apply' _ _ s outside] using accepted
    · simp only [filled, slot.injective.extend_apply]
  -- Pool the batches.
  obtain ⟨Φ, cheap, error⟩ := pooled E large (Fin k)
    (le_trans (by lengths; linarith [Nat.mul_le_mul_right c few]) (Nat.le_mul_of_pos_left E removable.pos))
  have grouped : HasCirc (fun (q : Fin k × Fin N → α × β) i => (fun j => (q (i, j)).1, fun j => (q (i, j)).2)) 0 := by
    gates
  refine ⟨_, cheap.comp (grouped.comp_proj (IsProj.extend slot IsProj.id (IsProj.const fun _ => idle))), fun q => ?_⟩
  rw [product]
  exact error.abs_le fun i => (fun j => (filled q (i, j)).1, fun j => (filled q (i, j)).2)

/-- A program costs `κ` for each of its `data` bits. Then any large number of runs has the overhead `O(scale * κ)`. -/
theorem Runs.overhead (h : Runs O N F (κ * data)) (removable : O.Removable scale) (batch : 0 < N) (pos : 0 < κ * data)
    (le : 20 * scale * κ ≤ bound) (idle : α × β) (accepted : F idle.1 idle.2 = 1) :
    ∃ n, ∀ (Λ : Type) [Fintype Λ], n ≤ Fintype.card Λ →
      HasOverhead (fun q : Λ → α × β => ∏ l, F (q l).1 (q l).2) (Fintype.card Λ * data) bound := by
  obtain ⟨E₀, near⟩ := h.near_signedSum removable batch accepted
  refine ⟨E₀ + N, fun Λ _ many θ accuracy => ?_⟩
  have budget : (Fintype.card Λ + N) * (κ * data) ≤ θ * (2 * Fintype.card Λ * (κ * data)) :=
    (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ accuracy)
  obtain ⟨Φ, cheap, close⟩ := near _ (le_trans (by omega) ((Nat.le_mul_of_pos_right _ pos).trans budget)) Λ budget
  refine ⟨Φ, cheap.mono ?_, fun q => (close q).trans (half_pow_le ?_)⟩
  · linarith only [Nat.mul_le_mul_right (θ * (Fintype.card Λ * data)) le]
  · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos two_pos (Nat.pos_of_mul_pos_right pos))).trans_eq (by ring)

/-- Rewiring the input of a task does not change its overhead. -/
theorem overhead_of_wiring {F : α → ℝ} {G : γ → ℝ} {data' : ℕ} (h : HasOverhead F data κ) (f : γ → α)
    (eq : ∀ x, G x = F (f x)) (same : data' = data) (circuit : HasCirc f 0 := by gates) : HasOverhead G data' κ := by
  intro θ pos
  obtain ⟨F', cheap, close⟩ := h θ pos
  rw [same]
  exact ⟨_, cheap.comp circuit, fun x => eq x ▸ close _⟩

/-! ## The two tasks -/

/-- A program for `2 ^ p` look-ups. The entries of the table are the senders, and the addresses are the receivers. -/
theorem Multiprefix.runs_lookups (M : Multiprefix O N (p + 1) κ w) :
    Runs O N (fun x (_ : Unit) => lookups p p x) (15 * (κ * 2 ^ (p + 1) * w)) := by
  have wide := M.wide
  have deliver := M.deliver (ι := Word p) (ι' := Word p) (K := Word p) (by lengths; omega) (by lengths; omega) le_rfl
  obtain ⟨F, runs, value⟩ := deliver.on (fun _ => True)
    fun x : (Word p → F2 × F2) × (Word p → Word p) => (fun a => (true, a, recode (Word w) (x.1 a)), x.2)
  have product : IsSignedSum (fun z : ((Word p → F2 × F2) × (Word p → Word p)) × (Word p → Word w) =>
      ∏ i, signedValue (recode (F2 × F2) (z.2 i))) _ := IsSignedSum.prod (s := 0) univ fun i _ => .value (by gates)
  have program :=
    runs.bind (Runs.of_bounded (M := 0) product fun z => (HasHeight.prod fun i _ => hasHeight_signedValue _).2)
  refine program.finish (fun x _ => ?_) ?_
  · simp only [value x trivial, sum_ind_eq, inbox, total, ite_true, sum_ite_eq', mem_univ, Complexity.bin_num,
      recode_recode (α := F2 × F2) (β := Word w) (by lengths; omega)]
    rfl
  · have pass : 2 ^ (p + 1) * 2 ≤ κ * 2 ^ (p + 1) * w := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ M.pos) (by omega)
    have := Nat.two_pow_pos p
    lengths
    omega

/-- **Step 3: look-ups**, in many groups of `2 ^ p` with the same table. The words are `z` times as long as an
address. -/
theorem Multiprefix.lookups_overhead (M : Multiprefix O N (p + 1) κ (z * p)) (removable : O.Removable scale)
    (batch : 0 < N) (le : 20 * scale * (30 * κ * z) ≤ bound) : LookupsHaveOverhead p bound := by
  have runs : Runs O N (fun x (_ : Unit) => lookups p p x) (30 * κ * z * (p * 2 ^ p)) :=
    M.runs_lookups.le (le_of_eq (by ring))
  have pos := Nat.mul_pos (Nat.mul_pos M.pos (Nat.zero_lt_of_lt M.wide)) (Nat.two_pow_pos p)
  obtain ⟨n, overhead⟩ :=
    runs.overhead removable batch (by linarith only [pos]) le ((fun _ => (1, 0), id), ()) (by simp [lookups])
  have groups : Word n × Word p ≃ Word (n + p) := recodeEquiv (by simp)
  refine ⟨n + p, by omega, overhead_of_wiring (overhead (Word n) (by simpa using Nat.lt_two_pow_self.le))
    (fun x l => ((x.1, fun i => x.2 (groups (l, i))), ())) (fun x => ?_) (by lengths; ring)⟩
  exact (groups.prod_comp fun i => signedValue (x.1 (x.2 i))).symm.trans (Fintype.prod_prod_type _)

/-- **Step 4: translations.** One permutation of words of `p` bits translates `p` arrays of bits. -/
theorem Permutes.translations_overhead (P : Permutes O N p κ (z * p)) (removable : O.Removable scale) (batch : 0 < N)
    (pos : 0 < p) (rate : 0 < κ) (wide : 0 < z) (le : 20 * scale * (30 * κ * z) ≤ bound) :
    TranslationsHaveOverhead p bound := by
  have permute := P (Word p) (Word p) _ (len_word p) le_rfl (by simpa using Nat.le_mul_of_pos_left p wide)
  have runs : Runs O N (fun x : Word p × (Word p → Word p) => moves (fun f => f + x.1) x.2)
      (30 * κ * z * (p * 2 ^ p)) :=
    (permute.pre (s := 2 ^ p * p) fun x : Word p × (Word p → Word p) => (fun f => f + x.1, x.2)).le
      (by linarith [Nat.le_mul_of_pos_left (2 ^ p * p) (Nat.mul_pos rate wide), Nat.zero_le (2 ^ p * p)])
  obtain ⟨n, overhead⟩ := runs.overhead removable batch (by positivity) le ((0, 0), 0)
    (ind_pos ⟨(Equiv.addRight (0 : Word p)).bijective, fun _ => rfl⟩)
  refine ⟨(n + 1) * p, Nat.mul_pos n.succ_pos pos, overhead_of_wiring (overhead (Fin (n + 1)) (by simp))
    (fun x l => ((x.1, fun f k => x.2.1 (finProdFinEquiv (l, k)) f), fun f k => x.2.2 (finProdFinEquiv (l, k)) f)) ?_
    (by lengths; ring)⟩
  rintro ⟨g, x, y⟩
  simp only [translations, moves, prod_ind]
  rw [← ind_eq_ite]
  exact ind_congr ⟨fun h l => ⟨(Equiv.addRight g).bijective, fun f => funext fun k => h _ f⟩,
    fun h => finProdFinEquiv.surjective.forall.2 fun c f => congrFun ((h c.1).2 f) c.2⟩

/-- The tools of a level move data cheaply at every address length `p` from their own up to that of the next level. -/
theorem Multiprefix.moves_data {L : ℕ} (M : Multiprefix O N b κ (L * (L * b))) (removable : O.Removable scale)
    (batch : 0 < N) (large : IsLarge L) (long : 20 ≤ b) (low : b ≤ p) (high : p ≤ L * b)
    (le : scale * κ * exactFactor L * L ^ 3 ≤ bound) :
    LookupsHaveOverhead p bound ∧ TranslationsHaveOverhead p bound := by
  have wide := large.absorbs (L * b)
  have words : L * (L * b) ≤ L * L * p := Nat.mul_assoc L L b ▸ Nat.mul_le_mul_left _ low
  have overhead : 20 * scale * (30 * (exactFactor L * κ) * (L * L)) ≤ bound := by
    linarith only [le, large.dominates 2 3 (scale * κ * exactFactor L), bound.zero_le]
  obtain ⟨P, -⟩ := M.longer_by (B := p) large long low (by omega) (by omega)
  obtain ⟨-, M'⟩ := M.longer_by (B := p + 1) large long (by omega) (by omega) (by omega)
  exact ⟨(M'.mono le_rfl words).lookups_overhead removable batch overhead,
    (P.mono le_rfl words).translations_overhead removable batch (by omega) M'.pos (Nat.mul_pos large.pos large.pos)
      overhead⟩

end Superlinear.Recursion
