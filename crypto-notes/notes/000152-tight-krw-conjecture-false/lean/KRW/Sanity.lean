import KRW.Logarithmic.Implications
import KRW.Chains.Khrapchenko
import KRW.Encryption.Scheme
import Shared.ProofSystems.Communication.KarchmerWigderson

/-!
# The definitions behave as they should

The measure of a composition lies between the maximum and the sum, also for a partial inner function. So the conjecture is true
with a large enough loss, and what refutes it with a small one is no accident of the definitions. In particular, short or shallow
functions are no counterexample.
-/

noncomputable section

namespace KRW

open Complexity Communication Filter Measure

variable {ι κ : Type} [Finite ι] [Finite κ] {M : Measure}

/-- The version for total functions is the usual inequality between total functions. -/
theorem conjecture_total_iff {loss : ℕ → ℝ} : Conjecture M loss .total ↔
    ∀ (m n : ℕ) (f : BoolFn (Fin m)) (g : BoolFn (Fin n)), f.NonConstant → g.NonConstant →
      M.of f + M.of g - loss (m * n) ≤ M.of (f ⋄ g) := by
  refine ⟨fun h m n f g hf hg => by simpa using h m n f _ hf (hg.allowed _), fun h m n f g hf allowed => ?_⟩
  obtain ⟨g, hg, rfl⟩ := allowed.total
  simpa using h m n f g hf hg

theorem Measure.Decides.unary {α : Type} [Bits α] {d : ℝ} {v : α → Bool} (h : M.Decides d (v · = true)) (φ : Bool → Bool) :
    M.Decides d fun x => φ (v x) = true := by
  cases h0 : φ false <;> cases h1 : φ true
  · exact (const h.nonneg False).congr fun x => by cases v x <;> simp [h0, h1]
  · exact h.congr fun x => by cases v x <;> simp [h0, h1]
  · exact h.not.congr fun x => by cases v x <;> simp [h0, h1]
  · exact (const h.nonneg True).congr fun x => by cases v x <;> simp [h0, h1]

/-- A non-constant function restricts to a literal. -/
theorem BoolFn.NonConstant.exists_sensitive [DecidableEq ι] {f : BoolFn ι} (hf : f.NonConstant) :
    ∃ a i, f (Function.update a i true) ≠ f (Function.update a i false) := by
  have := Fintype.ofFinite ι
  obtain ⟨x, y, ne⟩ := hf
  by_contra! same
  have step (a : ι → Bool) (i : ι) (b c : Bool) : f (Function.update a i b) = f (Function.update a i c) := by
    cases b <;> cases c <;> simp [same]
  have walk (s : Finset ι) : f (s.piecewise x y) = f y := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [Finset.piecewise_insert, step _ i _ (s.piecewise x y i), Function.update_eq_self, ih]
  exact ne (by simpa using walk .univ)

/-- **Inequality (1.2)**, with an inner function that may be partial. -/
theorem between_max_and_sum {f : BoolFn ι} {g : PartialFn κ} (hf : f.NonConstant) (hg : g.NonConstant) :
    max (M.of f) (M.ofPartial g) ≤ M.ofPartial (f.toPartial ⋄ₚ g) ∧ M.ofPartial (f.toPartial ⋄ₚ g) ≤ M.of f + M.ofPartial g := by
  classical
  choose y hy using hg
  obtain ⟨H, agrees, cost⟩ := M.exists_extension (f.toPartial ⋄ₚ g)
  have value (z : ι → κ → Bool) (a : ι → Bool) (hz : ∀ i, a i ∈ g (z i)) : (H fun v => z v.1 v.2) = f a :=
    agrees _ _ (PartialFn.mem_comp.2 ⟨a, hz, mem_toPartial.2 rfl⟩)
  refine ⟨cost ▸ max_le (of_le_iff.2 ?_) (ofPartial_le_iff.2 ?_), ?_⟩
  · have := (M.decides_of H).comp (φ := fun (x : ι → Bool) v => y (x v.1) v.2)
      (.pi le_rfl fun v => ((Decides.var v.1).unary (y · v.2)).computes_bool)
    simpa only [fun x : ι → Bool => value (fun i => y (x i)) x fun _ => hy _, add_zero] using this
  · obtain ⟨a, i, ne⟩ := hf.exists_sensitive
    let z (x : κ → Bool) (j : ι) : κ → Bool := if j = i then x else y (a j)
    have hz : IsProj fun x (v : ι × κ) => z x v.1 v.2 := .pi fun v => (IsProj.apply v.2).comp (.ite _ .id (.const _))
    refine ⟨_, ((M.decides_of H).comp_proj _ hz).unary (· == f (Function.update a i true)), fun x b hb => ?_⟩
    rw [value (z x) (Function.update a i b) fun j => by by_cases h : j = i <;> simp [z, h, hb, hy]]
    cases b <;> simp [ne.symm]
  · obtain ⟨G, agrees, cost⟩ := M.exists_extension g
    exact cost ▸ (ofPartial_le_of (f.extends_toPartial.comp agrees)).trans (of_comp_le f G)

/-- With a partial outer function, as in (Self-composition), the composition is still no easier than the outer function. -/
theorem between_outer_and_sum {f : PartialFn ι} {g : PartialFn κ} (hg : g.NonConstant) :
    M.ofPartial f ≤ M.ofPartial (f ⋄ₚ g) ∧ M.ofPartial (f ⋄ₚ g) ≤ M.ofPartial f + M.ofPartial g := by
  constructor
  · choose y hy using hg
    obtain ⟨H, agrees, cost⟩ := M.exists_extension (f ⋄ₚ g)
    have := (M.decides_of H).comp (φ := fun (x : ι → Bool) v => y (x v.1) v.2)
      (.pi le_rfl fun v => ((Decides.var v.1).unary (y · v.2)).computes_bool)
    refine ofPartial_le_iff.2 ⟨_, this.mono (by rw [cost, add_zero]), fun x b hb => ?_⟩
    rw [agrees _ b (PartialFn.mem_comp.2 ⟨x, fun i => hy (x i), hb⟩)]
  · obtain ⟨F, hF, costF⟩ := M.exists_extension f
    obtain ⟨G, hG, costG⟩ := M.exists_extension g
    exact costF ▸ costG ▸ (ofPartial_le_of (hF.comp hG)).trans (of_comp_le F G)

theorem BoolFn.NonConstant.pos {m : ℕ} {f : BoolFn (Fin m)} (hf : f.NonConstant) : 0 < m := m.pos_of_ne_zero (by
  rintro rfl
  obtain ⟨x, y, ne⟩ := hf
  exact ne (congrArg f (Subsingleton.elim x y)))

theorem PartialFn.NonConstant.pos {n : ℕ} {g : PartialFn (Fin n)} (hg : g.NonConstant) : 0 < n := n.pos_of_ne_zero (by
  rintro rfl
  choose x hx using hg
  exact Bool.false_ne_true (Part.mem_unique (hx false) (Subsingleton.elim (x true) (x false) ▸ hx true)))

/-- The conjecture holds with a loss of about `mn`. -/
theorem conjecture_with_linear_loss (M : Measure) (V : Version) : Conjecture M (fun mn => mn + lg mn + 2) V := by
  intro m n f g hf hg
  have le := Nat.le_mul_of_pos_right m hg.1.pos
  linarith [le_of_max_le_right (between_max_and_sum (M := M) hf hg.1).1, M.of_le_truthTable f, lg_mono le,
    Nat.cast_le (α := ℝ).2 le]

/-! ## Short or shallow functions are no counterexample -/

/-- A composition loses at most the measure of the easier function, so a counterexample needs two functions that are deeper than
the loss. -/
theorem loss_le_min {f : BoolFn ι} {g : PartialFn κ} (hf : f.NonConstant) (hg : g.NonConstant) :
    M.of f + M.ofPartial g - min (M.of f) (M.ofPartial g) ≤ M.ofPartial (f.toPartial ⋄ₚ g) := by
  linarith [(between_max_and_sum (M := M) hf hg).1, max_add_min (M.of f) (M.ofPartial g)]

/-- A function of one bit is a literal or a constant. -/
theorem Measure.of_one_bit (f : BoolFn (Fin 1)) : M.of f = 0 :=
  le_antisymm (of_le_iff.2 (((Decides.var (0 : Fin 1)).unary fun b => f fun _ => b).congr fun x => by
    rw [show (fun _ => x 0) = x from funext fun i => congrArg x (Subsingleton.elim _ _)])) (of_nonneg f)

/-- Suppose that the conjecture holds with a loss of `c log(mn) + C` once `m` and `n` are large. Then it holds for all `m` and `n`,
with a larger constant term, or with none and a larger `c`. So the refutations apply to this reading as well. -/
theorem conjecture_of_large {V : Version} {c C : ℝ} {k : ℕ} (hc : 0 ≤ c)
    (h : ∀ m ≥ k, ∀ n ≥ k, ∀ (f : BoolFn (Fin m)) (g : PartialFn (Fin n)), f.NonConstant → V.Allows g →
      M.of f + M.ofPartial g - (c * lg (m * n) + C) ≤ M.ofPartial (f.toPartial ⋄ₚ g)) :
    ∃ C', Conjecture M (fun mn => c * lg mn + C') V ∧ Conjecture M (fun mn => (c + C') * lg mn) V := by
  have short {j : ℕ} (hj : j < k) (f : BoolFn (Fin j)) : M.of f ≤ max C (k + lg k + 2) := by
    linarith [M.of_le_truthTable f, lg_mono hj.le, Nat.cast_le (α := ℝ).2 hj.le, le_max_right C (k + lg k + 2)]
  have all : Conjecture M (fun mn => c * lg mn + max C (k + lg k + 2)) V := by
    intro m n f g hf hg
    have lower := max_le_iff.1 (between_max_and_sum (M := M) hf hg.1).1
    have loss := mul_nonneg hc (lg_nonneg (m * n))
    rcases lt_or_ge m k with hm | hm
    · linarith [short hm f, lower.2]
    rcases lt_or_ge n k with hn | hn
    · obtain ⟨G, -, e⟩ := M.exists_extension g
      linarith [short hn G, lower.1]
    · linarith [h m hm n hn f g hf hg, le_max_left C (k + lg k + 2)]
  refine ⟨_, all, fun m n f g hf hg => ?_⟩
  rcases lt_or_ge (m * n) 2 with small | large
  · have lower := max_le_iff.1 (between_max_and_sum (M := M) hf hg.1).1
    obtain rfl : m = 1 := by
      have := hf.pos
      have := hg.1.pos
      nlinarith
    have zero : lg (1 * n) = 0 := by interval_cases 1 * n <;> simp
    simpa only [M.of_one_bit f, zero, mul_zero, sub_zero, zero_add] using lower.2
  · have : 0 ≤ max C (k + lg k + 2) := le_max_of_le_right (by positivity)
    linarith [all m n f g hf hg, le_mul_of_one_le_right this (one_le_lg large)]

/-- Some function on `n` bits has measure `n - O(log n)`. -/
theorem exists_nearly_hardest (M : Measure) {n : ℕ} (hn : 2 ≤ n) (long : 7 * lg n ≤ n) :
    ∃ g : BoolFn (Fin n), g.NonConstant ∧ n - 7 * lg n ≤ M.of g := by
  have one := one_le_lg hn
  obtain ⟨g, deep⟩ : ∃ g : BoolFn (Fin n), (⌈n - 7 * lg n⌉₊ : ℝ) < M.of g := by
    by_contra! cheap
    have := card_cheap_le M (m := n) (A := .univ) (by omega)
      (by linarith [Nat.ceil_lt_add_one (sub_nonneg.2 long)]) fun f _ => cheap f
    rw [Finset.card_univ, show Fintype.card (BoolFn (Fin n)) = 2 ^ 2 ^ n by simp] at this
    exact this.not_gt (lt_mul_of_one_lt_right (by positivity) (Nat.one_lt_two_pow (by omega)))
  exact ⟨g, nonConstant_of_pos ((Nat.cast_nonneg _).trans_lt deep), (Nat.le_ceil _).trans deep.le⟩

/-- The weak conjecture holds for outer functions of logarithmic depth. -/
theorem weak_conjecture_for_shallow_outer {K : ℝ} {m n : ℕ} {f : BoolFn (Fin m)} (hf : f.NonConstant) (hn : 2 ≤ n)
    (shallow : D f ≤ K * lg (m * n)) : ∃ g : BoolFn (Fin n), (D f : ℝ) + n - (K + 7) * lg (m * n) ≤ D (f ⋄ g) := by
  have le : lg n ≤ lg (m * n) := lg_mono (Nat.le_mul_of_pos_left n hf.pos)
  rcases le_total (7 * lg n) n with long | short
  · obtain ⟨g, hg, deep⟩ := exists_nearly_hardest .depth hn long
    have lower := le_of_max_le_right (between_max_and_sum (M := .depth) hf (hg.allowed .total).1).1
    simp only [toPartial_comp, ofPartial_toPartial, Measure.of] at lower deep
    exact ⟨g, by linarith⟩
  · exact ⟨fun _ => false, by linarith [Nat.cast_nonneg (α := ℝ) (D (f ⋄ fun _ : Fin n → Bool => false))]⟩

/-- The weaker hypotheses do follow from the conjecture with a logarithmic loss. -/
theorem weaker_hypotheses_follow {V : Version} {c : ℝ} (h : Conjecture M (fun mn => c * lg mn) V) :
    Fractions M V ∧ Minimum M V ∧ RandomOuter M V ∧ EveryInner M V ∧ SelfComposition M .total := by
  have random : RandomOuter M V := by
    refine ⟨1, one_pos, c, ?_⟩
    filter_upwards [forRandom_le_of M one_half_pos, eventually_ge_atTop 1] with m deep hm n g hg
    have rare : (1 : ℝ) / 2 ^ m ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ one_le_two hm)
    refine le_trans (by linarith) (le_trans deep (Law.pr_mono _ fun f deep => ?_))
    simpa using h m n f g (nonConstant_of_pos (M := M) (by linarith [Nat.one_le_cast (α := ℝ).2 hm])) hg
  exact ⟨h.fractions, h.fractions.minimum, random, random.everyInner, h.fractions.minimum.selfComposition⟩

/-! ## Values on known functions -/

/-- The parity of `2ᵏ` bits has depth `2k` and size `4ᵏ`. -/
theorem of_parity (M : Measure) (k : ℕ) : M.of (fun x : Fin (2 ^ k) → Bool => decide (∑ i, toF2 (x i) = 1)) = 2 * k := by
  refine le_antisymm (of_le_iff.2 ?_) (le_trans ?_ (M.logSize_le_of _))
  · simpa using (Computes.sum_of_card_le (M := M) (s := .univ) (k := k) le_rfl (by simp)
      fun i _ => .proj (φ := fun x : Fin (2 ^ k) → Bool => toF2 (x i)) (isProj_toF2 (.apply i))).eq_one
  · simpa [lg_pow, Measure.of] using lg_mono (khrapchenko (2 ^ k))

/-- Formulas over the full binary basis exist for every function, and are no larger than De Morgan formulas. -/
theorem exists_binaryFormula (M : Measure) (g : BoolFn ι) : ∃ B : BinaryFormula ι, B.eval = g ∧ lg B.size ≤ M.of g := by
  obtain ⟨F, eval, cost⟩ := M.exists_cost_eq g
  obtain ⟨B, eval', size⟩ := BinaryFormula.exists_of_deMorgan F
  exact ⟨B, eval'.trans eval, size ▸ (lg_size_le_cost F).trans cost.le⟩

/-- With XOR gates, parity needs each variable only once. -/
theorem binaryFormula_parity {ι : Type} (s : Finset ι) :
    ∃ B : BinaryFormula ι, B.size = s.card ∧ ∀ x, toF2 (B.eval x) = ∑ i ∈ s, toF2 (x i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.const false, rfl, fun _ => rfl⟩
  | cons i s hi ih =>
    obtain ⟨B, size, eval⟩ := ih
    refine ⟨.gate xor (.lit i true) B, by simp [BinaryFormula.size, size, add_comm], fun x => ?_⟩
    rw [Finset.sum_cons, ← eval, BinaryFormula.eval, BinaryFormula.eval]
    cases x i <;> cases B.eval x <;> rfl

/-- Inversion is at least as hard as parity: take `U = I` and `y = (1, …, 1)`. -/
theorem two_mul_le_Δ (M : Measure) (u : ℕ) : 2 * u ≤ Δ M u := by
  refine (of_parity M u).ge.trans (of_le_iff.2 ?_)
  refine ((Δ_le_iff.1 le_rfl).comp_proj (fun x : Fin (2 ^ u) → Bool => (⟨1, isUnitriangular_one⟩, fun i => toF2 (x i), fun _ => 1))
    ((IsProj.const _).prodMk ((IsProj.pi fun i => isProj_toF2 (.apply i)).prodMk (.const _)))).congr fun x => ?_
  simp [invert, dotProduct]

/-- Puzzles for both bits exist, and for `t ≥ 2` so do strings that are not valid puzzles. -/
theorem recover_is_partial {l t : ℕ} (ht : 2 ≤ t) : (recover l t).NonConstant ∧ (recover l t).Dom ≠ Set.univ := by
  let χ (Z : Matrix (Fin t) (Fin t) F2) : Puzzle l t := ((⟨1, isUnitriangular_one⟩, 0), 0, Z)
  refine ⟨fun b => ⟨(χ (toF2 b • 1)).toBits, Puzzle.Holds.mem_recover (by simp [χ, Puzzle.Holds, Encrypts]) (by omega)⟩, fun all => ?_⟩
  have valid : (recover l t (χ (.of fun _ _ => 1)).toBits).Dom := Set.eq_univ_iff_forall.1 all _
  have holds := (Puzzle.mem_recover (by omega)).1 (Part.get_mem valid)
  rw [Puzzle.ofBits_toBits] at holds
  simpa [χ, Matrix.one_apply, Fin.ext_iff] using congrFun₂ holds ⟨0, by omega⟩ ⟨1, by omega⟩

/-- The strong composition is no easier than the formula: a protocol for it sends at least `D(f ⋄ g)` bits. -/
theorem D_le_of_solves_strong {ι κ : Type} {f : BoolFn ι} {g : BoolFn κ} {π : Protocol _ _ _}
    (h : π.Solves (StrongComposition f g)) : D (f ⋄ g) ≤ π.cost := by
  obtain ⟨F, depth, -, -, one, zero⟩ := formula_of_protocol π False ((f ⋄ g) · = true) ((f ⋄ g) · = false)
    fun x y hx hy => ⟨(h x y hx hy).1, False.elim⟩
  have eval : F.eval = f ⋄ g := funext fun x => by cases e : (f ⋄ g) x; exacts [zero x e, one x e]
  exact le_trans (Nat.sInf_le ⟨F, eval, rfl⟩) depth

end KRW
