import CircuitBounds.Switching.LongPaths
/-!
# Uniform records have few long paths (Section 12.2)

This is Razborov's encoding, counted with expectations. Give the free cells random contents too. A long path through `u`
cells then has the chance `4⁻ᵘ` that these cells hold just what its candidates propose. In that case a decoder, who sees the
contents but not the pointers, can retrace the path: she takes the first valid candidate that agrees with all contents, and
is advised which of its cells were queried and what the answers were. So it is enough to count the advice strings that lead
her to free cells only, each with the weight `4ᵘ`. Since she does not see the pointers, she is led to free cells very
rarely.
-/
noncomputable section
namespace CircuitBounds.Switching
open Finset
open Function (updateFinset)
variable {C Ω : Type} [DecidableEq C] (valid : Candidate C → Prop) {k : ℕ}

open Classical in
/-- The total weight of the advice strings that lead the decoder to `h` cells or more, all of them in `U`. -/
def decoded : List (Candidate C) → (h : ℕ) → (U : Finset C) → (C → Content) → ℝ
  | _, 0, _, _ => 1
  | [], _ + 1, _, _ => 0
  | c :: cs, h + 1, U, x =>
    if valid c ∧ ∀ v ∈ c.cells, x v = c.content v then
      ∑ S ∈ c.parts, if S ⊆ U then 4 ^ #S * ∑ a, decoded cs (h + 1 - #S) (U \ S) (updateFinset x S a) else 0
    else decoded cs (h + 1) U x

@[simp] theorem decoded_zero (cs U x) : decoded valid cs 0 U x = 1 := by cases cs <;> rfl

@[simp] theorem decoded_nil (h U x) : decoded valid [] (h + 1) U x = 0 := rfl

theorem decoded_nonneg (cs h U x) : 0 ≤ decoded valid cs h U x := by
  induction cs generalizing h U x with
  | nil => cases h <;> simp
  | cons c cs ih =>
    obtain _ | h := h
    · simp
    rw [decoded]
    split_ifs
    · exact sum_nonneg fun S _ => ite_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => ih ..)) le_rfl
    · exact ih ..

/-! ## The decoder retraces the long paths -/

section
variable [Fintype C]

theorem ex_resample (S : Finset C) (φ : (C → Content) → ℝ) :
    ((unif (C → Content)).ex fun x => (unif (C → Content)).ex fun w => φ (S.piecewise w x)) = (unif (C → Content)).ex φ := by
  rw [unif_fun C]
  exact congrArg (·.ex φ) (Law.pi_resample (fun _ : C => unif Content) (· ∈ S))

/-- The cells in `S` have prescribed contents with probability `4^(-|S|)`, independently of the others. -/
theorem ex_prescribed (S : Finset C) (t : C → Content) {g : (C → Content) → ℝ} (ignores : ∀ w x, g (S.piecewise w x) = g x) :
    ((unif (C → Content)).ex fun w => if ∀ v ∈ S, w v = t v then 4 ^ #S * g w else 0) = (unif (C → Content)).ex g := by
  have chance : ((unif (C → Content)).pr fun w => ∀ v ∈ S, w v = t v) = (4 ^ #S)⁻¹ := by
    rw [unif_fun C, Law.pr_pi_forall_mem _ S fun v a => a = t v]
    simp [pr_unif_eq]
  rw [← ex_resample S]
  refine Law.ex_congr _ fun x => ?_
  have same (w : C → Content) : (∀ v ∈ S, S.piecewise w x v = t v) ↔ ∀ v ∈ S, w v = t v := by simp +contextual [piecewise]
  simp only [same, ignores, Law.ex_ite, chance]
  simp

theorem longPaths_le_decoded (cs h U x) :
    (longPaths valid cs h U x : ℝ) ≤ (unif (C → Content)).ex fun w => decoded valid cs h U (U.piecewise w x) := by
  induction cs generalizing h U x with
  | nil => cases h <;> simp
  | cons c cs ih =>
    obtain _ | h := h
    · simp
    rw [longPaths]
    split_ifs with survives known
    · exact Nat.cast_zero.trans_le (Law.ex_nonneg _ _ fun _ => decoded_nonneg ..)
    · -- The procedure queries the cells in S. If they hold what c proposes, the decoder stops at c too.
      have mem (v) : v ∈ c.cells ∩ U ↔ v ∈ c.cells ∧ v ∈ U := mem_inter
      generalize c.cells ∩ U = S at known mem
      let rest (w) := ∑ a, decoded valid cs (h + 1 - #S) (U \ S) ((U \ S).piecewise w (updateFinset x S a))
      calc _ ≤ (unif (C → Content)).ex rest := by
            rw [Nat.cast_sum, Law.ex_sum]
            exact sum_le_sum fun a _ => ih ..
        _ = (unif (C → Content)).ex fun w => if ∀ v ∈ S, w v = c.content v then 4 ^ #S * rest w else 0 := by
            refine (ex_prescribed S c.content fun w w' => sum_congr rfl fun a _ => congrArg _ (funext fun v => ?_)).symm
            by_cases hv : v ∈ S <;> simp [piecewise, hv]
        _ ≤ _ := Law.ex_mono _ fun w => ?_
      split_ifs with lucky
      swap
      · exact decoded_nonneg ..
      have agrees (v) (hv : v ∈ c.cells) : U.piecewise w x v = c.content v := by
        unfold piecewise
        split_ifs with hU
        exacts [lucky v ((mem v).2 ⟨hv, hU⟩), survives.2 v hv hU]
      rw [decoded, ite_eq_left ⟨survives.1, agrees⟩]
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => ite_nonneg (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => decoded_nonneg ..)) le_rfl) (Candidate.mem_parts.2 ⟨known, fun v hv => ((mem v).1 hv).1⟩))
      rw [ite_eq_left (show S ⊆ U from fun v hv => ((mem v).1 hv).2)]
      refine congrArg _ (sum_congr rfl fun a _ => congrArg _ (funext fun v => ?_))
      by_cases hv : v ∈ S <;> simp [piecewise, updateFinset, hv]
    · -- The procedure skips c, and so does the decoder.
      refine (ih ..).trans_eq (Law.ex_congr _ fun w => ?_)
      rw [decoded, ite_eq_right fun ⟨ok, agrees⟩ => survives ⟨ok, fun v hv hU => by simpa [piecewise, hU] using agrees v hv⟩]

end

/-! ## The decoder rarely finds free cells -/

theorem sum_parts_le_one {c : Candidate C} (narrow : #c.cells ≤ k) {t : ℝ} (nonneg : 0 ≤ t) (small : 2 * k * t ≤ 1) :
    ∑ S ∈ c.parts, t ^ #S ≤ 1 := by
  have power : (t + 1) ^ #c.cells ≤ 2 :=
    calc _ ≤ Real.exp t ^ k := by grw [Real.add_one_le_exp t]; exact pow_le_pow_right₀ (Real.one_le_exp nonneg) narrow
      _ ≤ Real.exp (1 / 2) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; linarith
      _ ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have binomial : ∑ S ∈ c.parts, t ^ #S + 1 = (t + 1) ^ #c.cells := by
    rw [← sum_pow_mul_eq_add_pow, ← sum_erase_add _ _ (empty_mem_powerset c.cells)]
    simp only [Candidate.parts, one_pow, mul_one, card_empty, pow_zero]
  linarith

/-- Let any `u` cells be free with probability at most `δᵘ`. The induction keeps track of the set `Q` of cells that the
decoder has already found. -/
theorem ex_decoded_le (μ : Law Ω) (free : Ω → Finset C) {δ : ℝ} (nonneg : 0 ≤ δ) (small : 128 * k * δ ≤ 1)
    (rare : ∀ Q, μ.pr (Q ⊆ free ·) ≤ δ ^ #Q) (cs : List (Candidate C)) (narrow : ∀ c ∈ cs, #c.cells ≤ k) (h Q x) :
    (μ.ex fun ω => if Q ⊆ free ω then decoded valid cs h (free ω \ Q) x else 0) ≤ δ ^ #Q / 4 ^ h := by
  have found (cs Q x) : (μ.ex fun ω => if Q ⊆ free ω then decoded valid cs 0 (free ω \ Q) x else 0) ≤ δ ^ #Q / 4 ^ 0 := by
    simpa [Law.pr_eq] using rare Q
  induction cs generalizing h Q x with
  | nil =>
    obtain _ | h := h
    · exact found ..
    · simp only [decoded_nil, ite_self, Law.ex_const]
      positivity
  | cons c cs ih =>
    obtain _ | h := h
    · exact found ..
    have ih := ih (List.forall_mem_cons.1 narrow).2
    by_cases stops : valid c ∧ ∀ v ∈ c.cells, x v = c.content v
    swap
    · simpa only [decoded, ite_eq_right stops] using ih (h + 1) Q x
    -- Each cell in S gives a factor δ for being free, and three factors 4: for its weight, for its possible answers, and
    -- because h drops by one.
    let term (S : Finset C) (a) (ω) :=
      if Q ⊆ free ω ∧ S ⊆ free ω \ Q then decoded valid cs (h + 1 - #S) ((free ω \ Q) \ S) (updateFinset x S a) else 0
    have bound (S a) : μ.ex (term S a) ≤ δ ^ #Q / 4 ^ (h + 1) * (4 * δ) ^ #S := by
      by_cases disjoint : Disjoint Q S
      · have both (ω) : Q ⊆ free ω ∧ S ⊆ free ω \ Q ↔ Q ∪ S ⊆ free ω := by
          simp [union_subset_iff, subset_sdiff, disjoint.symm]
        have left (ω) : (free ω \ Q) \ S = free ω \ (Q ∪ S) := sdiff_sdiff_left
        have progress : (4 : ℝ) ^ (h + 1) ≤ 4 ^ (h + 1 - #S) * 4 ^ #S := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc _ ≤ δ ^ #(Q ∪ S) / 4 ^ (h + 1 - #S) := by simpa only [term, both, left] using ih _ (Q ∪ S) _
          _ = δ ^ #Q / (4 ^ (h + 1 - #S) * 4 ^ #S) * (4 * δ) ^ #S := by
              rw [card_union_of_disjoint disjoint, pow_add, mul_pow]
              field_simp
          _ ≤ _ := by gcongr
      · have never (ω) : term S a ω = 0 := ite_eq_right fun both => disjoint (subset_sdiff.1 both.2).2.symm
        rw [funext never, Law.ex_const]
        positivity
    calc _ = ∑ S ∈ c.parts, 4 ^ #S * ∑ a, μ.ex (term S a) := by
          simp only [← Law.ex_sum, ← Law.ex_const_mul, decoded, ite_eq_left stops]
          refine μ.ex_congr fun ω => ?_
          by_cases hQ : Q ⊆ free ω <;> simp [term, hQ]
      _ ≤ ∑ S ∈ c.parts, 4 ^ #S * ∑ _a : S → Content, δ ^ #Q / 4 ^ (h + 1) * (4 * δ) ^ #S :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => bound S a) (by positivity)
      _ = δ ^ #Q / 4 ^ (h + 1) * ∑ S ∈ c.parts, (4 * (4 * (4 * δ))) ^ #S := by
          rw [mul_sum]
          refine sum_congr rfl fun S _ => ?_
          simp [mul_pow]
          ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (sum_parts_le_one (narrow c List.mem_cons_self) (by positivity) (by linarith))

/-! ## Uniform records -/

variable {B Pos Tag : Type} [Fintype B] [Fintype Pos] [DecidableEq B] [DecidableEq Pos] [Nonempty Pos]

theorem pr_free_le (Q : Finset (B × Pos)) :
    (unif (B → Pos)).pr (Q ⊆ freeCells ·) ≤ (1 / Fintype.card Pos : ℝ) ^ #Q := by
  have free {p : B → Pos} (h : Q ⊆ freeCells p) {v} (hv : v ∈ Q) : p v.1 = v.2 := (mem_filter.1 (h hv)).2
  by_cases possible : ∃ p, Q ⊆ freeCells p
  · -- The cells lie in different blocks, and each prescribes a pointer.
    obtain ⟨p₀, h₀⟩ := possible
    have blocks : #(Q.image Prod.fst) = #Q :=
      card_image_of_injOn fun u hu v hv e => Prod.ext e (by rw [← free h₀ hu, ← free h₀ hv, e])
    calc _ ≤ (unif (B → Pos)).pr fun p => ∀ b ∈ Q.image Prod.fst, p b = p₀ b :=
          Law.pr_mono _ fun p h => forall_mem_image.2 fun v hv => (free h hv).trans (free h₀ hv).symm
      _ = _ := by
          rw [unif_fun B, Law.pr_pi_forall_mem _ _ fun b σ => σ = p₀ b]
          simp only [pr_unif_eq, prod_const, blocks]
  · rw [Law.pr_eq_zero _ fun p h => possible ⟨p, h⟩]
    positivity

/-- A table consists of tags, pointers and contents. -/
def Table.assemble : (B × Pos → Tag) × (B → Pos) × (B × Pos → Content) ≃ Table B Pos Tag where
  toFun t b := (t.2.1 b, fun σ => (t.1 (b, σ), t.2.2 (b, σ)))
  invFun z := (z.tag, fun b => (z b).1, z.content)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 12.2.** If the records are uniform, the expected number of long paths is at most `4⁻ʰ`. -/
theorem longPaths_ideal [Finite Tag] [Nonempty Tag] (valid : (B × Pos → Tag) → Candidate (B × Pos) → Prop)
    {all : List (Candidate (B × Pos))} (narrow : ∀ c ∈ all, #c.cells ≤ k) (large : 128 * k ≤ Fintype.card Pos) (h : ℕ) :
    ((unif (Table B Pos Tag)).ex fun z => Table.longPaths valid all h z) ≤ 1 / 4 ^ h := by
  have small : 128 * k * (1 / Fintype.card Pos : ℝ) ≤ 1 := by
    rw [mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast large) (by positivity)
  rw [← ex_unif_equiv Table.assemble, ex_unif_pair]
  refine Law.ex_le_const _ fun tag => ?_
  rw [ex_unif_pair]
  calc _ ≤ (unif (B → Pos)).ex fun p => (unif (B × Pos → Content)).ex (decoded (valid tag) all h (freeCells p)) := by
        refine Law.ex_mono _ fun p => ?_
        rw [← ex_resample (freeCells p) (decoded _ _ _ _)]
        exact Law.ex_mono _ fun x => longPaths_le_decoded (valid tag) all h (freeCells p) x
    _ ≤ _ := by
        rw [Law.ex_comm]
        exact Law.ex_le_const _ fun x => by
          simpa using ex_decoded_le (valid tag) _ freeCells (by positivity) small pr_free_le all narrow h ∅ x

end CircuitBounds.Switching
