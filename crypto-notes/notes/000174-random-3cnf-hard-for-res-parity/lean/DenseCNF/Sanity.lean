import DenseCNF.Main
import Shared.ProofSystems.Resolution.WidthFromExpansion
/-!
# Checks on the definitions

Nothing depends on this file. It shows that unsatisfiable formulas meet the hypotheses of the theorems, that broken
objects fail them, and that the formulas say what the paper says.
-/
namespace DenseCNF
open ProofSystems Finset Filter Blocks

/-! ## Size -/

/-- The clauses `x` and `¬x` have a tree-like refutation with three lines. -/
theorem treeLike_example : HasTreeLikeRefutation [[((), true)], [((), false)]] 3 := by
  have tree : TreeLike [[((), true)], [((), false)]] [[], [((), true)], [((), false)]] :=
    .node (left := []) (right := []) (.resolve () (.refl _) (.refl _))
      (.leaf (.clause (.head _) (.refl _))) (.leaf (.clause (.tail _ (.head _)) (.refl _)))
  exact ⟨_, ⟨tree.derivation, .head _⟩, tree, by norm_num⟩

/-- A tree has one more leaf than it has inner nodes, so its size is odd. -/
theorem TreeLike.odd_length {V : Type} {Φ lines : CNF V} (h : TreeLike Φ lines) : Odd lines.length := by
  induction h with
  | leaf => simp
  | node _ _ _ left right => rw [List.length_cons, List.length_append]; exact (left.add_odd right).add_one

/-- A lower bound for an unsatisfiable formula has content: it cannot exceed `2 ^ (n + 1)`. -/
theorem NeedsSize.le_two_pow {n : ℕ} {Φ : CNF (Fin n)} {S : ℝ} (h : NeedsSize Φ.toLinear S) (hΦ : ¬Φ.Satisfiable) :
    S ≤ 2 ^ (n + 1) :=
  have ⟨_, contains, complete⟩ := sound_and_complete n Φ
  have ⟨lines, refutes, size⟩ := contains _ (complete hΦ)
  (h lines refutes).trans size

/-! ## Random formulas and expansion -/

theorem sparsity_three (n m : ℕ) : sparsity 3 n m = n ^ 2 / m := by simpa using sparsity_pow le_rfl n m

/-- What holds for almost all formulas holds for some. -/
theorem AlmostAll.exists {k : ℕ} {m : ℕ → ℕ} {P : ∀ n, CNF (Fin n) → Prop} (h : AlmostAll k m P) :
    ∀ᶠ n in atTop, ∃ Φ : CNF (Fin n), Φ.length = m n ∧ Φ.WidthAtMost k ∧ P n Φ := by
  filter_upwards [h.eventually_ne one_ne_zero] with n possible
  obtain ⟨ω, hω⟩ := not_forall_not.1 (mt RandomCNF.prob_eq_zero possible)
  exact ⟨_, ω.length_toCNF, ω.widthAtMost, hω⟩

/-- Unsatisfiable formulas meet the hypotheses of Theorems 12.3 and 9.1, with `θ = α n` and `γ = 3 / 4`, and of
Theorem 5.1, with `L = α n / 4`. -/
theorem exists_expanding : ∃ α > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ Φ : CNF (Fin n), ¬Φ.Satisfiable ∧ Φ.WidthAtMost 3 ∧
    Φ.Expands (α * n) (7 / 4) ∧ ¬∃ lines, Resolution.Refutation Φ lines ∧ lines.WidthAtMost ⌊α * n / 4⌋₊ := by
  obtain ⟨α, hα, expands⟩ := RandomCNF.exists_tendsto_expands (k := 3) (c := 7 / 4) (Δ := 6) (by norm_num) (by norm_num)
    (by norm_num)
  have both : AlmostAll 3 (fun n => 6 * n) fun n Φ => ¬Φ.Satisfiable ∧ Φ.Expands (α * n) (7 / 4) :=
    RandomCNF.tendsto_one_and (k := fun _ => 3)
      (unsatisfiable _ (.of_forall fun n => by push_cast; linarith [n.cast_nonneg (α := ℝ)]))
      (expands _ (.of_forall fun n => by simp))
  refine ⟨α, hα, ?_⟩
  filter_upwards [both.exists, (tendsto_natCast_atTop_atTop.const_mul_atTop hα).eventually_ge_atTop 1]
    with n ⟨Φ, _, width, no_solution, expanding⟩ large
  refine ⟨Φ, no_solution, width, expanding, fun ⟨lines, refutes, narrow⟩ => ?_⟩
  obtain ⟨C, hC, wide⟩ := Resolution.exists_wide_line large (by norm_num) (expanding.boundaryExpands width) refutes
  have := (Nat.cast_le.2 (narrow C hC)).trans (Nat.floor_le (by positivity : 0 ≤ α * n / 4))
  push_cast at wide
  linarith

/-- For ordinary clauses the rank is the number of variables. -/
theorem rank_toLinear {n : ℕ} (R : CNF (Fin n)) : rank R.toLinear = #R.vars := by
  refine le_antisymm ?_ (card_vars_le_rank R)
  let single (v : Fin n) : Form (Fin n) := Pi.single v 1
  refine (dim_mono (span_le_iff.2 fun e he => ?_)).trans (dim_spanOf_le single R.vars)
  obtain ⟨_, hC, he⟩ := List.mem_flatten.1 he
  obtain ⟨C, hR, rfl⟩ := List.mem_map.1 hC
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  simpa using mem_spanOf single (CNF.mem_vars.2 ⟨C, hR, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)

/-- The forms `x + y`, `y + z` and `x + z` are dependent: three forms in three variables have rank 2. -/
theorem rank_triangle (a b c : Bool) : rank [[([0, 1], a)], [([1, 2], b)], [([0, 2], c)]] (V := Fin 3) = 2 := by
  let v (i : Fin 2) : Form (Fin 3) := form [i.castSucc, i.succ]
  have same : span [(([0, 1] : List (Fin 3)), a), ([1, 2], b), ([0, 2], c)] = spanOf v univ := by
    have two (i) := mem_spanOf v (mem_univ i)
    have sum : form [(0 : Fin 3), 2] = v 0 + v 1 := by decide
    refine le_antisymm (span_le_iff.2 ?_) (spanOf_le.2 fun i _ => ?_)
    · simp only [List.forall_mem_cons]
      exact ⟨two 0, two 1, sum ▸ add_mem (two 0) (two 1), nofun⟩
    · fin_cases i
      exacts [form_mem_span (e := ([0, 1], a)) (by simp), form_mem_span (e := ([1, 2], b)) (by simp)]
  have independent : LinearIndependent 𝔽₂ v := Fintype.linearIndependent_iff.2 (by decide)
  exact (congrArg dim same).trans
    (by rw [spanOf, coe_univ, Set.image_univ]; exact finrank_span_eq_card independent)

/-! ## Adversaries -/

/-- The pigeonhole principle is unsatisfiable and has an adversary. -/
theorem adversary_example {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (more : 2 ^ ℓ < m) : ¬(binaryPigeonhole m ℓ).Satisfiable ∧
    Nonempty (Adversary ⊤ (binaryPigeonhole m ℓ).toLinear (2 ^ ℓ / 16 + 1 : ℕ) ℓ (1 / 3 / ℓ)) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  refine ⟨not_satisfiable_binaryPigeonhole more, ?_⟩
  simpa using Nonempty.intro ((strategy_binaryPigeonhole (m := m) hℓ).adversary (by norm_num) (by norm_num))

/-- So do the unsatisfiable formulas that expand, on sets of variables. -/
theorem resolution_adversary_example : ∃ α > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ Φ : CNF (Fin n), ¬Φ.Satisfiable ∧
    Nonempty (Adversary (variableSpaces _) Φ.toLinear (3 / 4 * (α * n) / 4) (4 / (3 / 4)) (3 / 4 / 6)) := by
  obtain ⟨α, hα, h⟩ := exists_expanding
  refine ⟨α, hα, ?_⟩
  filter_upwards [h, (tendsto_natCast_atTop_atTop.const_mul_atTop hα).eventually_ge_atTop 2]
    with n ⟨Φ, no_solution, _, expands, _⟩ large
  refine ⟨Φ, no_solution, ?_⟩
  obtain ⟨m, C, rfl⟩ : ∃ (m : ℕ) (C : Fin m → Clause (Fin n)), List.ofFn C = Φ := ⟨_, Φ.get, List.ofFn_get Φ⟩
  rw [CNF.toLinear, List.map_ofFn]
  refine exists_resolution_adversary large (by norm_num) (by norm_num) fun T small => ?_
  let R : CNF (Fin n) := ((List.finRange m).filter (· ∈ T)).map C
  have length : R.length = #T := by
    rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    exact congrArg _ (by ext; simp)
  have vars : R.vars = T.biUnion fun i => (C i).vars := by ext; simp [R, CNF.mem_vars]
  rw [← length, ← vars, show (1 + 3 / 4 : ℝ) = 7 / 4 by norm_num]
  exact expands R (List.ofFn_eq_map ▸ List.filter_sublist.map C) (length ▸ small)

/-- Answers that are forced have no entropy. The clauses `x₁, …, xₙ` have a solution, but no adversary for `n` forms,
even on sets of variables. -/
theorem no_adversary_without_entropy {n : ℕ} {β μ : ℝ} (large : 2 < μ * n) :
    IsEmpty (Adversary (variableSpaces _) (CNF.toLinear ((List.finRange n).map fun v => [(v, true)])) n β μ) := by
  refine ⟨fun adv => ?_⟩
  have all : dim (⊤ : Space (Form (Fin n))) = n := by simp [dim]
  have fits : Fits (variableSpaces (Fin n)) n ⊤ := ⟨⟨univ, top_unique fun _ _ => by simp⟩, by simp [all]⟩
  have fits₀ : Fits (variableSpaces (Fin n)) n ⊥ := ⟨⟨∅, formsOn_empty⟩, by simp⟩
  have top : adv.cl ⊤ = ⊤ := top_unique (adv.le_cl ⊤ fits)
  have bot := adv.cl_bot fits₀
  obtain ⟨answers, good, spread⟩ := adv.extension ⊥ ⊤ 0 fits₀ fits (by simp [top]) (bot.symm ▸ adv.empty 0)
  have forced (y) (hy : y ∈ answers.support) (v : Fin n) : y (Pi.single v 1) = 1 := by
    have := adv.consistency ⊤ y fits (good y hy).2 [([v], true)]
      (List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_finRange v), rfl⟩) (by simp [top])
    simpa [trueAt_iff, bit] using this
  obtain ⟨x, hx⟩ := answers.support_nonempty
  have certain := spread ⊤ fits.mem top.ge x
  have same (y) (hy : y ∈ answers.support) : x = y :=
    (Pi.basisFun 𝔽₂ (Fin n)).ext fun v => by simp [forced x hx, forced y hy]
  rw [Law.pr_eq_one_iff.2 fun y hy => same y hy ▸ fun _ _ => rfl, bot, dimOver_bot, all] at certain
  have : (2 : ℝ) ^ (-μ * n) < 2 ^ (-2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  norm_num at this certain
  linarith

/-! ## Formulas that are not random -/

/-- The clauses say that the pigeons are in distinct holes. -/
theorem holds_binaryPigeonhole {m ℓ : ℕ} {x : Fin m × Fin ℓ → Bool} :
    (binaryPigeonhole m ℓ).Holds x ↔ Function.Injective (Function.curry x) := by
  simp only [CNF.Holds, forall_mem_binaryPigeonhole, notIn_eq, holds_differs_append, holds_differs]
  refine ⟨fun h i j same => ?_, fun h i j lt hole _ hi hj => lt.ne (h (hi.trans hj.symm))⟩
  obtain ⟨hole, e⟩ := exists_digits_eq (Function.curry x j)
  obtain lt | eq | gt := lt_trichotomy i j
  exacts [(h i j lt hole hole.2 (same.trans e.symm) e.symm).elim, eq,
    (h j i gt hole hole.2 e.symm (same.trans e.symm)).elim]

/-- So there is a solution exactly when there are enough holes. -/
theorem satisfiable_binaryPigeonhole {m ℓ : ℕ} : (binaryPigeonhole m ℓ).Satisfiable ↔ m ≤ 2 ^ ℓ := by
  refine ⟨fun h => not_lt.1 fun more => not_satisfiable_binaryPigeonhole more h, fun few => ?_⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin ℓ → Bool) (by simpa)
  exact ⟨Function.uncurry f, holds_binaryPigeonhole.2 f.injective⟩

/-- A lift has a solution exactly when the formula has one. -/
theorem IsLift.satisfiable_iff {V : Type} {F : CNF V} {Φ : CNF (V × Fin 5)} (h : IsLift F Φ) :
    Φ.Satisfiable ↔ F.Satisfiable := by
  obtain ⟨write, rfl, correct⟩ := h
  have holds (x) : CNF.Holds (F.flatMap write) x ↔ F.Holds fun v => majority fun i => x (v, i) :=
    List.forall_mem_flatMap.trans (forall₂_congr fun C hC => correct C hC x)
  have unanimous : ∀ b, majority (fun _ => b) = b := by decide
  exact ⟨fun ⟨x, hx⟩ => ⟨_, (holds x).1 hx⟩,
    fun ⟨z, hz⟩ => ⟨fun v => z v.1, (holds _).2 (by simpa [unanimous] using hz)⟩⟩

/-- The majority of three bits leaves no random choice. -/
theorem not_stifling_three {κ : ℝ} (hκ : 0 < κ) : ¬Stifling κ fun x : Fin 3 → Bool => 2 ≤ (List.ofFn x).count true := by
  intro h
  obtain ⟨ν, balanced, forces⟩ := h True 0
  have settled : ∀ x : Fin 3 → Bool, 2 ≤ (List.ofFn (Function.update x 0 false)).count true → bit (x 1) = 1 := by decide
  have := balanced {1} (singleton_nonempty 1) (by decide) 1
  rw [Law.pr_eq_one_iff.2 fun x hx => by simpa using settled x (of_eq_true (forces x hx false))] at this
  linarith

/-! ## Parities help on CNFs -/

/-- A linear clause that follows from clauses on `d` variables is derived from them by trying all values of these. -/
private theorem derive_locally {V : Type} {Φ : CNF V} (nonempty : Φ ≠ []) {G : LinearClause V} (vs : List V)
    (A : Clause V) (follows : ∀ x, ¬A.Holds x → ¬G.Holds x → ∃ C ∈ Φ, (∀ l ∈ C, l.1 ∈ vs ∨ l ∈ A) ∧ ¬C.Holds x) :
    ∃ lines, Derivation (ParityResolution.Infers Φ.toLinear) ((A.toLinear ++ G) :: lines) ∧
      lines.length + 2 ≤ 3 * 2 ^ vs.length := by
  have holds (A : Clause V) (x) : LinearClause.Holds (A.toLinear ++ G) x ↔ A.Holds x ∨ G.Holds x := by
    simp only [← Clause.holds_toLinear, LinearClause.Holds, List.mem_append, or_and_right, exists_or]
  induction vs generalizing A with
  | nil =>
    obtain ⟨C, hC, implies⟩ : ∃ C ∈ Φ, ∀ x, C.Holds x → A.Holds x ∨ G.Holds x := by
      by_cases! always : ∀ x, A.Holds x ∨ G.Holds x
      · exact (List.exists_mem_of_ne_nil _ nonempty).imp fun _ h => ⟨h, fun x _ => always x⟩
      obtain ⟨x, hA, hG⟩ := always
      obtain ⟨C, hC, within, -⟩ := follows x hA hG
      exact ⟨C, hC, fun _ h => .inl (h.mono fun l hl => by simpa using within l hl)⟩
    exact ⟨[C.toLinear], (Derivation.nil.cons (.clause (List.mem_map_of_mem hC)) (by simp)).cons
      (.implied (A := C.toLinear) (B := C.toLinear) fun x h _ => (holds A x).2 (implies x (by simpa using h)))
      (by simp), by simp⟩
  | cons v vs ih =>
    have branch (b : Bool) := ih ((v, b) :: A) fun x hA hG => by
      rw [Clause.holds_cons, not_or] at hA
      obtain ⟨C, hC, within, fails⟩ := follows x hA.2 hG
      refine ⟨C, hC, fun l hl => ?_, fails⟩
      have : x l.1 ≠ l.2 := fun h => fails ⟨l, hl, h⟩
      cases b <;> cases hl : l.2 <;> grind
    obtain ⟨left, hleft, short⟩ := branch true
    obtain ⟨right, hright, short'⟩ := branch false
    refine ⟨_, (hleft.append hright).cons (.implied (A := Clause.toLinear ((v, true) :: A) ++ G)
      (B := Clause.toLinear ((v, false) :: A) ++ G) fun x => ?_) (by simp), by simp [pow_succ]; omega⟩
    simp only [holds, Clause.holds_cons]
    grind

/-- Tseitin formulas of bounded degree have refutations of linear size. -/
theorem hasRefutation_tseitin {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}
    {charge : V → 𝔽₂} {d : ℕ} (degree : ∀ u, G.degree u ≤ d) (odd : ∑ u, charge u = 1) :
    HasRefutation (Tseitin.formula G charge).toLinear (3 * 2 ^ d * (2 * Fintype.card V + 1)) := by
  let equation (u : V) : LinearEquation E := ((G.cut {u}).toList, charge u = 1)
  have meaning (u x) : parity x (equation u).1 = (equation u).2 ↔ Tseitin.HoldsAt G charge u x := by
    have sum (vs : List E) : bit (parity x vs) = (vs.map fun e => if x e then 1 else 0).sum := by
      induction vs with
      | nil => rfl
      | cons e vs ih => rw [List.map_cons, List.sum_cons, ← ih, parity]; cases x e <;> cases parity x vs <;> decide
    rw [← bit_injective.eq_iff, sum, sum_map_toList, sum_boole, (by decide : ∀ a : 𝔽₂, bit (decide (a = 1)) = a)]
    rfl
  have no_solution := Tseitin.not_satisfiable (G := G) odd
  obtain ⟨lines, ⟨derives, last⟩, size⟩ := gaussian_elimination E (univ.toList.map equation) fun ⟨x, hx⟩ =>
    no_solution ⟨x, Tseitin.holds_formula.2 fun u => (meaning u x).1 (hx _ (List.mem_map_of_mem (by simp)))⟩
  obtain ⟨new, derives, has, short⟩ := derives.simulate
    (S := ParityResolution.Infers (Tseitin.formula G charge).toLinear) id (3 * 2 ^ d) fun _ _ step old hold premises => by
      cases step with
      | implied h =>
        exact ⟨_, hold.cons (.implied h) premises, by simp, by simp, by have := Nat.two_pow_pos d; simp; omega⟩
      | clause h =>
        obtain ⟨_, he, rfl⟩ := List.mem_map.1 h
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
        obtain ⟨extra, derives, short⟩ := derive_locally (Φ := Tseitin.formula G charge) (G := [equation u])
          (fun empty => no_solution ⟨default, by simp [empty, CNF.Holds]⟩) (G.cut {u}).toList [] fun x _ fails => by
            have := mt Tseitin.holds_clausesAt.1 (by simpa [meaning] using fails : ¬Tseitin.HoldsAt G charge u x)
            simp only [CNF.Holds, not_forall] at this
            obtain ⟨C, hC, fails⟩ := this
            exact ⟨C, Tseitin.mem_formula.2 ⟨u, hC⟩,
              fun l hl => .inl (Tseitin.map_fst_of_mem_clausesAt hC ▸ List.mem_map_of_mem hl), fails⟩
        have := Nat.pow_le_pow_right two_pos ((Tseitin.card_cut_singleton_le u).trans (degree u))
        exact ⟨_, derives.append hold, by simp, by simp [Clause.toLinear], by simp at short ⊢; omega⟩
  refine ⟨new, ⟨derives, has _ last⟩, (Nat.cast_le.2 short).trans ?_⟩
  push_cast; gcongr; simpa using size

/-- Theorem 5.1 fails without the gadget: some 3-CNFs need width `n` and have refutations of size `O(n)`. -/
theorem lifting_needs_gadget : ∃ C : ℝ, ∀ n ≥ 1, ∃ (N : ℕ) (F : CNF (Fin N)), F.WidthAtMost 3 ∧
    (¬∃ lines, Resolution.Refutation F lines ∧ lines.WidthAtMost n) ∧ HasRefutation F.toLinear (C * n) := by
  obtain ⟨k, k_pos, formulas⟩ := exists_wide_tseitin
  refine ⟨120 * k, fun n n_pos => ?_⟩
  obtain ⟨G, charge, degree, odd, wide⟩ := formulas n n_pos
  obtain ⟨lines, refutes, size⟩ := hasRefutation_tseitin degree odd
  refine ⟨_, _, Tseitin.widthAtMost_formula degree, wide, lines, refutes, size.trans ?_⟩
  have : (1 : ℝ) ≤ k * n := mod_cast Nat.mul_pos k_pos n_pos
  rw [Fintype.card_fin]; push_cast; linarith

end DenseCNF
