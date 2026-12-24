import LossyFunctions.OneShot.Primitives
import Shared.Cryptography.OneWay.NextBits

/-!
# Goldreich and Levin's theorem, against quantum circuits

The decoder asks all its questions at once. A quantum circuit answers each of them with an independent run of the
predictor, and then the answers are those of one random function, to which the classical analysis applies.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Finset Function Shared.Quantum Hill

variable {M : QuantumModel} {Ω Y Z ι : Type} [Bits Y] [Bits Z] [Fintype ι] [DecidableEq ι] {S s c ν : ℕ} {ε : ℝ}

/-- The size of the decoder for `n` hidden bits, a view of `y` bits, a predictor of size `S` and the accuracy
`1 / c`. -/
def decoderSize (n y S c : ℕ) : ℕ := n * (n * c ^ 2 + 1) * (S + 8 * y + 4) + 9 * glSize n 0 c + 2 * n

theorem runs_glDecode {P : (ι → F2) → Y → Law F2} (hP : ∀ r, M.Runs (P r) S) (few : 2 ^ ν ≤ Fintype.card ι * c ^ 2 + 1)
    (ω : (ι → F2) × (Fin ν → ι → F2)) (guess : F2 × (Fin ν → F2)) :
    M.Runs (fun v => (Law.pi fun r => P r v).map fun p => glDecode p ω guess)
      (decoderSize (Fintype.card ι) (len Y) S c) := by
  let Q := univ.image fun p : ι × (Fin ν → F2) => affinePoint p.2 ω + Pi.single p.1 1
  have mem (i : ι) (a : Fin ν → F2) : affinePoint a ω + Pi.single i 1 ∈ Q := mem_image.2 ⟨(i, a), mem_univ _, rfl⟩
  have count : #Q ≤ Fintype.card ι * (Fintype.card ι * c ^ 2 + 1) :=
    card_image_le.trans (le_trans (by simp) (Nat.mul_le_mul_left _ few))
  clear_value Q
  have decode : HasCirc (fun (w : Q → F2) i => majority fun a : Fin ν → F2 => w ⟨_, mem i a⟩ + affinePoint a guess)
      (glSize (Fintype.card ι) 0 c) :=
    HasCirc.pi_const fun i => hasCirc_majority_of (m := Fintype.card ι * c ^ 2 + 1)
      (fun a : Fin ν → F2 => (IsProj.apply (δ := fun _ : Q => F2) ⟨_, mem i a⟩).op (· + ·)
        (.const (affinePoint a guess)))
      (by simpa using few)
  refine ((HasQCirc.map M.universal (HasQCirc.pi M.universal fun r : Q => hP r) decode).congr fun v => ?_).mono ?_
  · rw [← Law.pi_map_comp (fun r => P r v) Subtype.val_injective]
    rfl
  · have := Nat.mul_le_mul_right (S + 8 * len Y + 4) count
    simp only [decoderSize, len_fun, len_F2, Fintype.card_coe]
    linarith

theorem abs_agreement_le (pos : 0 < c) (many : Fintype.card ι * c ^ 2 ≤ 2 * 2 ^ ν) (p : (ι → F2) → F2) (x : ι → F2) :
    |agreement p x - 1 / 2| ≤ 1 / c +
      2 * 2 ^ ν * (unif (((ι → F2) × (Fin ν → ι → F2)) × F2 × (Fin ν → F2))).pr fun a => glDecode p a.1 a.2 = x := by
  have pos : (0 : ℝ) < c := Nat.cast_pos.2 pos
  rcases le_total (1 / c : ℝ) |agreement p x - 1 / 2| with far | near
  · have := le_pr_glDecode (ν := ν) (by positivity) far (by
      rw [show (2 * (1 / c) ^ 2 * 2 ^ ν : ℝ) = 2 * 2 ^ ν / c ^ 2 by field_simp, le_div_iff₀ (by positivity)]
      exact_mod_cast many)
    rw [div_le_iff₀ (by positivity)] at this
    linarith [abs_agreement_sub_le p x, one_div_pos.2 pos]
  · exact near.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (Law.pr_nonneg _ _)))

section
variable {μ : Law Ω} {y : Ω → Y} {x : Ω → ι → F2} {good : Ω → Prop} [DecidablePred good]

/-- If `x` is hard to find on the event `good`, then no predictor is correlated there with its inner products. -/
theorem ex_correlation_le (pos : 0 < c)
    (hard : ∀ A : Y → Law (ι → F2), M.Runs A (decoderSize (Fintype.card ι) (len Y) S c) →
      (μ.ex fun ω => (A (y ω)).pr fun z => good ω ∧ z = x ω) ≤ ε) {P : (ι → F2) → Y → Law F2}
    (hP : ∀ r, M.Runs (P r) S) :
    (μ.ex fun ω => if good ω then |((unif (ι → F2)).ex fun r => (P r (y ω)).pr (· = r ⬝ᵥ x ω)) - 1 / 2| else 0) ≤
      glError (Fintype.card ι) c ε := by
  obtain ⟨ν, many, few⟩ : ∃ ν, Fintype.card ι * c ^ 2 ≤ 2 * 2 ^ ν ∧ 2 ^ ν ≤ Fintype.card ι * c ^ 2 + 1 :=
    ⟨_, (Nat.lt_pow_succ_log_self one_lt_two _).le.trans_eq (pow_succ' 2 _), Nat.pow_log_le_add_one 2 _⟩
  let advice := unif (((ι → F2) × (Fin ν → ι → F2)) × F2 × (Fin ν → F2))
  let finds (ω : Ω) := advice.ex fun a => (Law.pi fun r => P r (y ω)).pr fun p => good ω ∧ glDecode p a.1 a.2 = x ω
  have nonneg (ω) : 0 ≤ finds ω := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have rarely : μ.ex finds ≤ ε :=
    (Law.ex_comm _ _ _).trans_le (advice.ex_le_const fun a => hard _ (runs_glDecode hP few a.1 a.2))
  refine (μ.ex_mono (ψ := fun ω => 1 / c + 2 * 2 ^ ν * finds ω) fun ω => ?_).trans ?_
  · split_ifs with h
    · have mean : ((unif (ι → F2)).ex fun r => (P r (y ω)).pr (· = r ⬝ᵥ x ω)) =
          (Law.pi fun r => P r (y ω)).ex (agreement · (x ω)) :=
        (Law.ex_congr _ fun r => (Law.pr_pi_apply (fun r => P r (y ω)) r _).symm).trans (Law.ex_comm _ _ _)
      have := (Law.pi fun r => P r (y ω)).abs_ex_sub_le fun p => abs_agreement_le pos many p (x ω)
      rw [Law.ex_const, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← mean] at this
      refine this.trans_eq (congrArg (fun p : ℝ => 1 / c + 2 * 2 ^ ν * p) ?_)
      simp only [finds, h, true_and]
      exact Law.ex_comm _ _ _
    · have := nonneg ω
      positivity
  · rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, glError]
    exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast few) zero_le_two) rarely
      (Law.ex_nonneg _ _ nonneg) (by positivity))

/-- So on that event an inner product may be replaced by a fresh bit. -/
theorem fools_dotProduct {D : Z → Law F2} (hD : M.Runs D S) (pos : 0 < c)
    (hard : ∀ A : Y → Law (ι → F2), M.Runs A (decoderSize (Fintype.card ι) (len Y) (S + 9 * s + 4 * len Z) c) →
      (μ.ex fun ω => (A (y ω)).pr fun z => good ω ∧ z = x ω) ≤ ε) :
    Fools D s (glError (Fintype.card ι) c ε) (μ.bind fun ω => law fun r : ι → F2 => ((y ω, r), r ⬝ᵥ x ω))
      (μ.bind fun ω => (unif (ι → F2)).bind fun r => law fun u : F2 => ((y ω, r), if good ω then u else r ⬝ᵥ x ω)) := by
  intro g hg
  let gap (b : F2) (ω : Ω) : ℝ :=
    if good ω then |((unif (ι → F2)).ex fun r => (D (g ((y ω, r), b))).pr (· = r ⬝ᵥ x ω)) - 1 / 2| else 0
  have bound (b : F2) : μ.ex (gap b) ≤ glError (Fintype.card ι) c ε :=
    ex_correlation_le pos hard (P := fun r v => D (g ((v, r), b))) fun r =>
      HasQCirc.comp M.universal hD (hg.comp_proj (by fun_prop))
  refine (μ.abs_ex_sub_le (e := fun ω => (gap 0 ω + gap 1 ω) / 2) fun ω => ?_).trans
    (by rw [Law.ex_div_const, Law.ex_add]; linarith [bound 0, bound 1])
  simp only [ex_law, Law.ex_bind]
  by_cases h : good ω
  · have point (d : F2 → Law F2) (b : F2) :
        (d b).pr (· = 1) - ((unif F2).ex fun u => (d u).pr (· = 1)) = ((d 1).pr (· = b) - (d 0).pr (· = b)) / 2 := by
      have zero (u) : (d u).pr (· = 0) = 1 - (d u).pr (· = 1) := ((d u).pr_congr (by decide)).trans ((d u).pr_not _)
      rw [ex_unif_F2]
      rcases F2.eq_zero_or_one b with rfl | rfl <;> linarith [zero 0, zero 1]
    simp only [gap, ite_eq_left h]
    rw [← Law.ex_sub, Law.ex_congr _ fun r => point (fun b => D (g ((y ω, r), b))) (r ⬝ᵥ x ω), Law.ex_div_const,
      Law.ex_sub, abs_div, abs_two]
    exact div_le_div_of_nonneg_right
      ((abs_sub_le _ (1 / 2) _).trans_eq (by rw [add_comm, abs_sub_comm (1 / 2)])) zero_le_two
  · simp [gap, h]

end

/-! ## Unpredictable bits from a one-way function -/

variable {n m k : ℕ} {f : Str n → Str m}

/-- At a fresh position, the earlier inner products do not reveal the string. -/
theorem ex_finds_hashed_le (hf : M.OneWay f (S + 9 * ((3 * n + 1) * (m + n)) + 4 * (3 * n + 1)) (1 / (2 ^ k) ^ 2))
    (i : Fin (3 * n + 1)) (R : Rows n m) {A : Str (3 * n + 1) → Law (Fin m ⊕ Fin n → F2)} (hA : M.Runs A S) :
    ((unif (Str n)).ex fun x => (A (entriesBefore i (Hill.stream f (R, x)))).pr fun z =>
      Fresh f k i x ∧ z = hashed f i x) ≤ 1 / 2 ^ k := by
  -- All the answers of `A` are drawn in advance.
  let μ := (Law.pi A).prod (unif (Str n))
  refine ((Law.ex_congr _ fun x => (Law.pr_pi_apply A _ _).symm).trans (Law.pr_prod' (Law.pi A) _ fun p =>
    Fresh f k i p.2 ∧ p.1 (entriesBefore i (Hill.stream f (R, p.2))) = hashed f i p.2).symm).trans_le ?_
  by_cases early : i.val < n
  · refine (pr_entriesBefore_le (μ := μ) _ i (fun p t => Fresh f k i p.2 ∧ p.1 t = hashed f i p.2)
      (ε := 1 / 2 ^ (i.val + k)) fun t => ?_).trans_eq (by rw [pow_add]; field_simp)
    rw [Law.pr_prod]
    refine Law.ex_le_const _ fun a => (Law.pr_mono _ fun x h => ?_).trans (pr_value_le f _ fun j => a t (.inl j))
    dsimp only at h
    exact ⟨by have := h.1; omega, by simp [h.2, hashed, early]⟩
  -- The inverter computes the inner products with its input, and guesses those with the preimage.
  let ask (t : Str (3 * n + 1)) (v : Str m) : Str (3 * n + 1) :=
    fun p => if p.val < n then R p ⬝ᵥ Sum.elim v fun _ => 0 else t p
  have runs (t) : M.Runs (fun v => (A (ask t v)).map fun z (j : Fin n) => z (.inr j))
      (S + 9 * ((3 * n + 1) * (m + n)) + 4 * (3 * n + 1)) := by
    have entry (p) : HasCirc (fun v => ask t v p) (m + n) := by
      simp only [ask]
      split_ifs
      · exact (hasCirc_const_dotProduct _ (by fun_prop)).mono (by simp)
      · exact (IsProj.const _).hasCirc
    let wire : Idx (Str n) → Idx (Fin m ⊕ Fin n → F2) := fun j => ⟨.inr j.1, j.2⟩
    have distinct : Injective wire := fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
    exact ((HasQCirc.comp M.universal hA (HasCirc.pi_const entry)).select (Z := Str n)
      (fun z j => z (.inr j)) wire distinct fun _ _ => rfl).mono (by simp)
  let E (p : (Str (3 * n + 1) → Fin m ⊕ Fin n → F2) × Str n) (t) : Prop :=
    (2 ^ (i.val - n) / 2 ^ k : ℝ) ≤ preimages f p.2 ∧ (fun j => p.1 (ask t (f p.2)) (.inr j)) = p.2
  have each (t) : μ.pr (E · t) ≤ 1 / (2 ^ k) ^ 2 / (2 ^ (i.val - n) / 2 ^ k) := by
    rw [le_div_iff₀ (by positivity), Law.pr_prod, ← Law.ex_mul_const]
    refine ((Law.pi A).ex_mono fun a => pr_finds_input_mul_le f (fun v j => a (ask t v) (.inr j)) _).trans
      (le_trans ?_ (hf _ (runs t)))
    exact ((Law.ex_comm _ _ _).trans (Law.ex_congr _ fun x =>
      Law.pr_pi_apply A (ask t (f x)) fun z => f (fun j => z (.inr j)) = f x)).le
  refine (Law.pr_mono _ fun p h => ⟨?_, ?_⟩).trans
    ((pr_revealed_le (fun p => Hill.stream f (R, p.2)) n i E each).trans_eq (by field_simp))
  · have many : 2 ^ (i.val - n) ≤ preimages f p.2 * 2 ^ k :=
      calc _ ≤ 2 ^ (Nat.log 2 (preimages f p.2) + k) := Nat.pow_le_pow_right two_pos (by have := h.1; omega)
        _ ≤ _ := (pow_add ..).trans_le (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (preimages_pos f p.2).ne'))
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast many
  · have same : ask (fun j => if n ≤ j.val ∧ j.val < i then Hill.stream f (R, p.2) j else 0) (f p.2) =
        entriesBefore i (Hill.stream f (R, p.2)) := by
      funext j
      simp only [ask, entriesBefore, Hill.stream, hashed]
      split_ifs <;> first | rfl | omega
    simp only [same, h.2, hashed, ite_eq_right early, Sum.elim_inr]

/-- Where a position is fresh, its bit may be replaced by a uniform one, given the public vectors and the earlier
bits. -/
theorem fools_stream {D : Z → Law F2} (hD : M.Runs D S) (pos : 0 < c)
    (hf : M.OneWay f (decoderSize (m + n) (3 * n + 1) (S + 9 * s + 4 * len Z) c +
      9 * ((3 * n + 1) * (m + n)) + 4 * (3 * n + 1)) (1 / (2 ^ k) ^ 2)) (i : Fin (3 * n + 1)) :
    Fools D s (glError (m + n) c (1 / 2 ^ k))
      (law fun w : Rows n m × Str n => ((w.1, entriesBefore i (Hill.stream f w)), Hill.stream f w i))
      ((unif (Rows n m × Str n)).bind fun w => law fun u : F2 =>
        ((w.1, entriesBefore i (Hill.stream f w)), if Fresh f k i w.2 then u else Hill.stream f w i)) := by
  rw [law_prod, unif_prod, unif_fun (Fin (3 * n + 1)), Law.iid, ← Law.pi_resample_one _ i]
  simp only [Law.bind_bind, Law.map_bind]
  refine Fools.bind _ fun R => ?_
  have next := fools_dotProduct (μ := unif (Str n)) (y := fun x => entriesBefore i (Hill.stream f (R, x)))
    (x := hashed f i)
    (good := Fresh f k i) (s := s) hD pos fun A hA => ex_finds_hashed_le hf i R (by simpa using hA)
  rw [show Fintype.card (Fin m ⊕ Fin n) = m + n by simp] at next
  have earlier (r x) : entriesBefore i (Hill.stream f (update R i r, x)) = entriesBefore i (Hill.stream f (R, x)) := by
    funext j
    simp only [entriesBefore, Hill.stream, update_apply]
    grind
  have current (r x) : Hill.stream f (update R i r, x) i = r ⬝ᵥ hashed f i x := by simp [Hill.stream]
  simp only [earlier, current]
  convert next.map_proj (f := fun p => ((update R i p.1.2, p.1.1), p.2)) (by fun_prop) using 1
  all_goals exact Law.bind_comm _ _ _

end LossyFunctions
