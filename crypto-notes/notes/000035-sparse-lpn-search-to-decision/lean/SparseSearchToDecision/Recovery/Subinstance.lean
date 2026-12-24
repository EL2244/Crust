import Shared.Probability.Concentration.Chernoff
import SparseSearchToDecision.Recovery.Basic

/-!
# Induced subinstances (Definition 8.1)

A general predicate does not allow us to shift the key, but we can restrict it to a constant fraction of its bits, taken
in any order. For an injection `ι`, keep the samples whose tuples lie in its image and rename their positions. They are
samples for the key `x ∘ ι`.

The paper imagines an infinite supply of samples and truncates it at the end. Here the supply is finite from the start,
and the first `M` samples of a subinstance have the right law up to a statistical distance of `exp (-M)`.
-/

noncomputable section
namespace SparseSearchToDecision.Recovery
open Complexity Cryptography Finset Function

/-! ## Keeping the samples that satisfy a condition -/

section Keep
variable {Z : Type} {M M' : ℕ}

/-- Puts `w` in front of `z`, and drops the last member of `z`. -/
def shiftIn (w : Z) (z : Fin M → Z) : Fin M → Z := Fin.init (Fin.cons w z : Fin (M + 1) → Z)

/-- The first `M` members of a sequence that satisfy `E`. If there are too few, then `pad` makes up the rest. -/
def keep (E : Z → Prop) [DecidablePred E] (pad : Fin M → Z) : {M' : ℕ} → (Fin M' → Z) → Fin M → Z
  | 0, _ => pad
  | _ + 1, W => if E (W 0) then shiftIn (W 0) (keep E pad (Fin.tail W)) else keep E pad (Fin.tail W)

variable {E : Z → Prop} [DecidablePred E]

/-- The padding does not matter if enough members satisfy `E`. -/
theorem keep_eq_of_lt (pad pad' : Fin M → Z) (W : Fin M' → Z) (j : Fin M) (enough : j.val < #{i | E (W i)}) :
    keep E pad W j = keep E pad' W j := by
  induction M' generalizing j with
  | zero => simp at enough
  | succ M' ih =>
    rw [Fin.card_filter_univ_succ] at enough
    rw [keep, keep]
    split_ifs at enough ⊢
    · obtain ⟨_ | j, lt⟩ := j
      · rfl
      · exact ih (Fin.tail W) ⟨j, by omega⟩ (Nat.lt_of_succ_lt_succ enough)
    · exact ih (Fin.tail W) j enough

theorem ex_shiftIn (ν : Law Z) (φ : (Fin M → Z) → ℝ) :
    (ν.ex fun w => (ν.iid (Fin M)).ex fun z => φ (shiftIn w z)) = (ν.iid (Fin M)).ex φ := by
  have drop_last := Law.pi_map_comp (fun _ : Fin (M + 1) => ν) (Fin.castSucc_injective M)
  rw [Law.pi_finCons] at drop_last
  exact congrArg (·.ex φ) drop_last

/-- One round of rejection sampling: if a rejected sample is replaced by a draw from the conditional law, then the
result has the conditional law. -/
theorem ex_accept_or_redraw (μ : Law Z) (g : Z → ℝ) :
    (μ.ex fun w => if E w then g w else (μ.cond E).ex g) = (μ.cond E).ex g :=
  calc _ = μ.ex fun w => (if E w then g w else 0) + if E w then 0 else (μ.cond E).ex g :=
        μ.ex_congr fun w => by split_ifs <;> simp
    _ = _ := by
        rw [Law.ex_add, ← Law.pr_mul_ex_cond, Law.ex_ite]
        ring

/-- If the padding is drawn from the conditional law, then the samples that are kept have exactly that law. -/
theorem ex_keep (μ : Law Z) (φ : (Fin M → Z) → ℝ) :
    ((μ.iid (Fin M')).ex fun W => ((μ.cond E).iid (Fin M)).ex fun pad => φ (keep E pad W)) =
      ((μ.cond E).iid (Fin M)).ex φ := by
  induction M' generalizing φ with
  | zero => simp [keep]
  | succ M' ih =>
    have round := ex_accept_or_redraw (E := E) μ fun w => ((μ.cond E).iid (Fin M)).ex fun z => φ (shiftIn w z)
    rw [ex_shiftIn] at round
    rw [← round, show μ.iid (Fin (M' + 1)) = _ from Law.pi_finCons _, Law.ex_bind]
    refine μ.ex_congr fun w => ?_
    by_cases kept : E w
    · simpa [keep, kept] using ih fun z => φ (shiftIn w z)
    · simpa [keep, kept] using ih φ

/-- If we expect to keep at least `8 M` samples, then by the Chernoff bound the padding is hardly ever used. -/
theorem close_keep (μ : Law Z) (pad : Fin M → Z) (long : 8 * M ≤ M' * μ.pr E) :
    Close (Real.exp (-M)) ((μ.iid (Fin M')).map (keep E pad)) ((μ.cond E).iid (Fin M)) := by
  let both := (μ.iid (Fin M')).prod ((μ.cond E).iid (Fin M))
  have fixed_pad : (both.map fun w => keep E pad w.1) = (μ.iid (Fin M')).map (keep E pad) :=
    congrArg (·.map (keep E pad)) (Law.prod_map_fst (μ.iid (Fin M')) ((μ.cond E).iid (Fin M)))
  have random_pad : (both.map fun w => keep E w.2 w.1) = (μ.cond E).iid (Fin M) := Law.ext' (ex_keep μ)
  have coupling := close_map_map both (fun w => keep E pad w.1) fun w => keep E w.2 w.1
  rw [fixed_pad, random_pad] at coupling
  refine coupling.mono ?_
  calc _ ≤ (both.map Prod.fst).pr fun W => (#{i | E (W i)} : ℝ) ≤ 8 * M / 2 := by
        rw [Law.pr_map]
        refine both.pr_mono fun w differ => not_lt.1 fun many => differ (funext fun j => keep_eq_of_lt _ _ _ _ ?_)
        exact j.isLt.trans (Nat.cast_lt (α := ℝ).1 (by linarith [Nat.cast_nonneg (α := ℝ) M]))
    _ ≤ Real.exp (-(8 * M / 8)) := by
        rw [Law.prod_map_fst]
        exact (Law.subPoisson_count_iid μ univ E).half (by simpa using long) (by positivity)
    _ = Real.exp (-M) := by congr 1; ring

/-- The circuit is a shift register, with one step for each sample. -/
theorem hasCirc_keep [Bits Z] {s : ℕ} (test : HasCirc (fun z => if E z then (1 : F2) else 0) s) (pad : Fin M → Z) :
    HasCirc (fun W : Fin M' → Z => keep E pad W) (M' * (s + 3 * (M * len Z))) := by
  have shift : IsProj fun w : Z × (Fin M → Z) => shiftIn w.1 w.2 :=
    .pi fun j => (IsProj.apply j.castSucc).comp (IsProj.cons IsProj.id.fst IsProj.id.snd)
  have step := (test.comp_proj IsProj.id.fst).ite (shift.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0))
  induction M' with
  | zero => exact (IsProj.const pad).hasCirc
  | succ M' ih =>
    have head : HasCirc (fun W : Fin (M' + 1) → Z => W 0) 0 := IsProj.hasCirc (by fun_prop)
    refine ((step.comp (head.prodMk (ih.comp_proj IsProj.id.tail))).congr fun W => ?_).mono (le_of_eq ?_)
    · by_cases kept : E (W 0) <;> simp [keep, kept]
    · rw [len_fun, Fintype.card_fin]
      ring

end Keep

/-! ## Subinstances -/

variable {n N k M M' T : ℕ} {ι : Fin n → Fin N}

/-- The tuple of the sample lies in the image of `ι`. -/
abbrev Within (ι : Fin n → Fin N) (z : Sample N k) : Prop := ∃ a : Tuple n k, ι ∘ a = z.1

theorem len_sample_le (two : 2 ≤ T) (N_le : N ≤ T) : len (Sample N k) ≤ T ^ (k + 2) := by
  have digits := len_position_le N_le
  have k_le := le_pow_self two k
  rw [len_prod, len_fun, len_F2, Fintype.card_fin]
  pow_bound

/-- Any function of a single sample can be looked up in a table. -/
theorem hasCirc_of_sample {Y : Type} [Bits Y] (f : Sample N k → Y) (two : 2 ≤ T) (N_le : N ≤ T)
    (short : len Y ≤ T ^ (k + 2)) : HasCirc f (T ^ (2 * k + 10)) := by
  have length := len_sample_le (k := k) two N_le
  refine (HasCirc.table f).mono ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  pow_bound

variable [NeZero n] [NeZero N]

/-- Applies the inverse of `ι` to the positions of a sample. -/
def pullBack (ι : Fin n → Fin N) (z : Sample N k) : Sample n k := (invFun ι ∘ z.1, z.2)

/-- **Definition 8.1.** The first `M` samples of the subinstance of `W` that is induced by `ι`. -/
def subinstance (ι : Fin n → Fin N) (M : ℕ) (W : Fin M' → Sample N k) (j : Fin M) : Sample n k :=
  pullBack ι (keep (Within ι) default W j)

theorem hasCirc_subinstance (ι : Fin n → Fin N) (two : 2 ≤ T) (n_le : n ≤ T) (N_le : N ≤ T) (M_le : M ≤ T)
    (M'_le : M' ≤ T) : HasCirc (fun W : Fin M' → Sample N k => subinstance ι M W) (T ^ (2 * k + 20)) := by
  have length := len_sample_le (k := k) two N_le
  have test := hasCirc_of_sample (fun z : Sample N k => if Within ι z then (1 : F2) else 0) two N_le
    (by rw [len_F2]; pow_bound)
  have rename (j : Fin M) := (hasCirc_of_sample (pullBack ι) two N_le (len_sample_le two n_le)).comp_proj
    (f := fun z : Fin M → Sample N k => z j) (by fun_prop)
  refine ((HasCirc.pi_const (f := fun (z : Fin M → Sample N k) j => pullBack ι (z j)) rename).comp
    (hasCirc_keep test default)).mono ?_
  rw [Fintype.card_fin]
  pow_bound

variable (model : Positions) (P : Predicate k)

/-- The tuples within the image of `ι` make up a constant share `c` of all tuples, and are random tuples there. -/
theorem exists_share_of_tuples (inj : Injective ι) (large : 2 * k ^ 2 ≤ n) (dense : N ≤ 8 * n) :
    ∃ c : ℝ, 1 / (2 * 8 ^ k) ≤ c ∧ ∀ a, (model.tuple N k).mass (ι ∘ a) = c * (model.tuple n k).mass a := by
  have large' : 2 * k ^ 2 ≤ N := large.trans (by simpa using Fintype.card_le_of_injective ι inj)
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have half := model.half_le_pr_allows large
  have half' := model.half_le_pr_allows large'
  have le_one := (unif (Tuple N k)).pr_le_one model.Allows
  simp only [model.mass_tuple large, model.mass_tuple large', Positions.allows_comp inj]
  generalize (unif (Tuple n k)).pr model.Allows = p at *
  generalize (unif (Tuple N k)).pr model.Allows = p' at *
  have p_pos : 0 < p := by linarith
  have p'_pos : 0 < p' := by linarith
  refine ⟨p * n ^ k / (p' * N ^ k), ?_, fun a => by field_simp⟩
  calc (1 : ℝ) / (2 * 8 ^ k) = 1 / 2 * n ^ k / (1 * (8 * n) ^ k) := by rw [mul_pow]; field_simp
    _ ≤ p * n ^ k / (p' * N ^ k) := by gcongr; exact mod_cast dense

/-- The samples within the image of `ι` make up a constant share `c` of all samples, and are samples for `x ∘ ι`. -/
theorem exists_share_of_samples (inj : Injective ι) (large : 2 * k ^ 2 ≤ n) (dense : N ≤ 8 * n) (x : Str N) :
    ∃ c : ℝ, 1 / (2 * 8 ^ k) ≤ c ∧ ∀ φ : Sample n k → ℝ,
      ((model.sample P x).ex fun z => if Within ι z then φ (pullBack ι z) else 0) =
        c * (model.sample P (x ∘ ι)).ex φ := by
  obtain ⟨c, constant, mass⟩ := exists_share_of_tuples model inj large dense
  refine ⟨c, constant, fun φ => ?_⟩
  simp only [Positions.sample, Law.ex_bind, Law.ex_map]
  rw [(model.tuple N k).ex_eq_sum_mass, (model.tuple n k).ex_eq_sum_mass, mul_sum]
  refine (Fintype.sum_of_injective (ι ∘ ·) inj.comp_left _ _ (fun a outside => ?_) fun a => ?_).symm
  · have dropped (y : F2) : ¬Within ι (a, y) := outside
    simp only [ite_eq_right (dropped _), Law.ex_const, mul_zero]
  · rw [mass, mul_assoc]
    congr 2
    refine Law.ex_congr _ fun y => ?_
    rw [ite_eq_left ⟨a, rfl⟩, pullBack, ← comp_assoc, invFun_comp inj, id_comp]

/-- A subinstance on at least an eighth of the positions is an instance for the key `x ∘ ι`, with a constant fraction of
the samples. -/
theorem close_subinstance (inj : Injective ι) (large : 2 * k ^ 2 ≤ n) (dense : N ≤ 8 * n)
    (enough : 16 * 8 ^ k * M ≤ M') (x : Str N) :
    Close (Real.exp (-M)) (((model.sample P x).iid (Fin M')).map (subinstance ι M))
      ((model.sample P (x ∘ ι)).iid (Fin M)) := by
  obtain ⟨c, constant, share⟩ := exists_share_of_samples model P inj large dense x
  have c_pos : 0 < c := lt_of_lt_of_le (by positivity) constant
  have chance : (model.sample P x).pr (Within ι) = c := by
    rw [Law.pr_eq, share fun _ => 1, Law.ex_const, mul_one]
  have kept : ((model.sample P x).cond (Within ι)).map (pullBack ι) = model.sample P (x ∘ ι) :=
    Law.ext' fun φ => by
      rw [Law.ex_map, Law.ex_cond (chance ▸ c_pos), share, chance, mul_div_cancel_left₀ _ c_pos.ne']
  have long : 8 * M ≤ M' * (model.sample P x).pr (Within ι) :=
    calc (8 * M : ℝ) = 16 * 8 ^ k * M * (1 / (2 * 8 ^ k)) := by field_simp; ring
      _ ≤ _ := mul_le_mul (mod_cast enough) (chance ▸ constant) (by positivity) (by positivity)
  rw [← kept, show Law.iid (Law.map _ (pullBack ι)) (Fin M) = _ from Law.pi_map _ _]
  exact (close_keep (model.sample P x) default long).map fun z j => pullBack ι (z j)

end SparseSearchToDecision.Recovery
