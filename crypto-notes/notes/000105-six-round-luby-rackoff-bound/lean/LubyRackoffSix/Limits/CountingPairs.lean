import LubyRackoffSix.Statements
import LubyRackoffSix.Outer.FirstRound
import Shared.Cryptography.Ideal.Permutations

/-!
# Counting pairs (Section 4)

The plaintexts share `x₁`. For five rounds, the distinguisher looks for two answers that agree in `x₅` and in `x₀⁻¹ x₆`. A given
pair does so with probability about `2/N²`, against `1/N²` in the ideal world, and two pairs rarely do so together.
-/

namespace LubyRackoffSix
open Cryptography Finset Function

variable {G Ω κ : Type}

/-- Bonferroni's inequality, with every pair of events counted twice. -/
private theorem sum_pr_sub_le [Fintype κ] (μ : Law Ω) (E : κ → Ω → Prop) :
    (∑ p, μ.pr (E p)) - ∑ p, ∑ p', μ.pr (fun ω => p ≠ p' ∧ E p ω ∧ E p' ω) ≤ μ.pr fun ω => ∃ p, E p ω := by
  simp only [← ex_ind, ← Law.ex_sum, ← Law.ex_sub]
  refine μ.ex_mono fun ω => ?_
  by_cases some : ∃ p, E p ω
  · have square : (∑ p, 𝟙[E p ω]) ^ 2 = (∑ p, ∑ p', 𝟙[p ≠ p' ∧ E p ω ∧ E p' ω]) + ∑ p, 𝟙[E p ω] := by
      rw [sq, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_ind_eq_mul' p fun _ => 𝟙[E p ω], ← sum_add_distrib]
      refine sum_congr rfl fun p' _ => ?_
      by_cases e : p = p'
      · subst e
        by_cases h : E p ω <;> simp [h]
      · simp [e, ind_and]
    rw [ind_pos some]
    nlinarith only [square, sq_nonneg ((∑ p, 𝟙[E p ω]) - 1)]
  · simp [not_exists.1 some]

variable [Group G] [Fintype G] {a b c d : G}

private theorem pr_one (ne : a ≠ b) (s t : G) : ((unif (G → G)).pr fun f => s * f a = t * f b) = 1 / Fintype.card G := by
  have := pr_nextWords_eq_mul (u := fun _ : G => (1 : G)) (a := id) ne.symm (s⁻¹ * t)
  simpa only [nextWords, pr_law, one_mul, id, mul_assoc, eq_inv_mul_iff_mul_eq] using this

private theorem pr_two (ab : a ≠ b) (cd : c ≠ d) (differ : s(a, b) ≠ s(c, d)) (s t s' t' : G) :
    ((unif (G → G)).pr fun f => s * f a = t * f b ∧ s' * f c = t' * f d) ≤ 1 / Fintype.card G ^ 2 :=
  pr_two_collisions_le (u := Prod.fst) (a := Prod.snd) (i := (s, a)) (i' := (t, b)) (j := (s', c)) (j' := (t', d))
    (fun _ _ e => e) (Nat.cast_pos.2 Fintype.card_pos) le_rfl (fun e => ab (congrArg Prod.snd e))
    (fun e => cd (congrArg Prod.snd e)) differ

private theorem pr_same (ne : a ≠ b) : ((unif (G → G)).pr fun f => f a = f b) = 1 / Fintype.card G := by
  simpa using pr_one ne 1 1

/-- Two collisions of a random function, at any four points. -/
private theorem pr_two_same (a b c d : G) : ((unif (G → G)).pr fun f => f a = f b ∧ f c = f d) ≤
    𝟙[a = b ∧ c = d] + (𝟙[a = b] + 𝟙[c = d] + 𝟙[s(a, b) = s(c, d)]) / Fintype.card G + 1 / Fintype.card G ^ 2 := by
  have one {a b : G} (ne : a ≠ b) {E : (G → G) → Prop} (h : ∀ f, E f → f a = f b) {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
      (unif (G → G)).pr E ≤ x + y / Fintype.card G + 1 / Fintype.card G ^ 2 :=
    ((Law.pr_mono _ h).trans_eq (pr_same ne)).trans <| le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le hx (div_le_div_of_nonneg_right hy (Nat.cast_nonneg _))) (by positivity)
  have := ind_nonneg (a = b); have := ind_nonneg (c = d); have := ind_nonneg (s(a, b) = s(c, d))
  by_cases ab : a = b <;> by_cases cd : c = d
  · exact (Law.pr_le_one _ _).trans (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (ind_pos ⟨ab, cd⟩).ge (by positivity)) (by positivity))
  · exact one cd (fun _ => And.right) (ind_nonneg _) (by linarith [ind_pos ab])
  · exact one ab (fun _ => And.left) (ind_nonneg _) (by linarith [ind_pos cd])
  · by_cases same : s(a, b) = s(c, d)
    · exact one ab (fun _ => And.left) (ind_nonneg _) (by linarith [ind_pos same])
    · exact le_add_of_nonneg_of_le (by positivity) (by simpa using pr_two ab cd same 1 1 1 1)

/-- Two collisions of the composition of two random functions. -/
private theorem ex_pr_two_same (ab : a ≠ b) (cd : c ≠ d) (differ : s(a, b) ≠ s(c, d)) :
    ((unif (G → G)).ex fun f₂ => (unif (G → G)).pr fun f₃ => f₃ (f₂ a) = f₃ (f₂ b) ∧ f₃ (f₂ c) = f₃ (f₂ d)) ≤
      6 / Fintype.card G ^ 2 := by
  have both : ((unif (G → G)).pr fun f => f a = f b ∧ f c = f d) ≤ 1 / Fintype.card G ^ 2 := by
    simpa using pr_two ab cd differ 1 1 1 1
  have swap : ((unif (G → G)).pr fun f => s(f a, f b) = s(f c, f d)) ≤ 1 / Fintype.card G + 1 / Fintype.card G := by
    obtain ⟨x, hx, xa, xb⟩ : ∃ x, (x = c ∨ x = d) ∧ x ≠ a ∧ x ≠ b := by
      by_cases new : c ≠ a ∧ c ≠ b
      exacts [⟨c, .inl rfl, new⟩, ⟨d, .inr rfl, by grind [Sym2.eq_iff]⟩]
    exact (Law.pr_le_add _ fun f e => by grind [Sym2.eq_iff]).trans_eq (congrArg₂ _ (pr_same xa) (pr_same xb))
  refine (Law.ex_mono _ fun f => pr_two_same _ _ _ _).trans ?_
  simp only [Law.ex_add, Law.ex_div_const, Law.ex_const, ex_ind, pr_same ab, pr_same cd]
  refine (add_le_add (add_le_add both (div_le_div_of_nonneg_right (add_le_add le_rfl swap) (Nat.cast_nonneg _))) le_rfl).trans_eq ?_
  ring

/-- Two queries with `x₁ = 1` and with the words `a` and `b` at `x₂` agree in the value of `f₃` and in `x₅`. -/
private def Meet (f₂ f₃ f₄ : G → G) (a b : G) : Prop :=
  f₃ (f₂ a) = f₃ (f₂ b) ∧ f₂ a * f₄ (a * f₃ (f₂ a)) = f₂ b * f₄ (b * f₃ (f₂ b))

private theorem meet_once (ab : a ≠ b) :
    ((unif (G → G)).ex fun f₂ => (unif (G → G)).ex fun f₃ => (unif (G → G)).pr fun f₄ => Meet f₂ f₃ f₄ a b) =
      (2 - 1 / Fintype.card G) / Fintype.card G ^ 2 := by
  have fourth (f₂ f₃ : G → G) : ((unif (G → G)).pr fun f₄ => Meet f₂ f₃ f₄ a b) =
      𝟙[f₃ (f₂ a) = f₃ (f₂ b)] / Fintype.card G := by
    rw [show (fun f₄ => Meet f₂ f₃ f₄ a b) = fun f₄ => _ ∧ _ from rfl, pr_const_and]
    by_cases e : f₃ (f₂ a) = f₃ (f₂ b)
    · rw [pr_one (by simpa [e] using ab), mul_one_div]
    · simp [e]
  have third (x y : G) : ((unif (G → G)).pr fun f => f x = f y) =
      1 / Fintype.card G + (1 - 1 / Fintype.card G) * 𝟙[x = y] := by
    by_cases e : x = y
    · simp [e]
    · simp [e, pr_same e]
  simp only [fourth, Law.ex_div_const, ex_ind, third, Law.ex_add, Law.ex_const_mul, Law.ex_const, ind_neg ab]
  ring

omit [Fintype G] in
private theorem determined {x y : G} (e : a * x = c * y) (e' : b * x = d * y) : d = b * a⁻¹ * c := by
  rw [eq_mul_inv_of_mul_eq e'.symm, eq_mul_inv_of_mul_eq e.symm]
  group

private theorem meet_twice (ab : a ≠ b) (cd : c ≠ d) (differ : s(a, b) ≠ s(c, d)) :
    ((unif (G → G)).ex fun f₂ => (unif (G → G)).ex fun f₃ => (unif (G → G)).pr fun f₄ =>
        Meet f₂ f₃ f₄ a b ∧ Meet f₂ f₃ f₄ c d) ≤
      6 / Fintype.card G ^ 2 *
        (1 / Fintype.card G ^ 2 + (𝟙[d = b * a⁻¹ * c] + 𝟙[d = a * b⁻¹ * c]) / Fintype.card G) := by
  have := ind_nonneg (d = b * a⁻¹ * c); have := ind_nonneg (d = a * b⁻¹ * c)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ex_pr_two_same ab cd differ) (by positivity))
  simp only [← ex_ind (unif (G → G)) fun f₃ => f₃ _ = f₃ _ ∧ f₃ _ = f₃ _, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun f₂ => Law.ex_mono _ fun f₃ => ?_
  simp only [Meet, and_and_and_comm (b := f₂ a * _ = _), pr_const_and]
  refine ind_mul_le_ind_mul fun ⟨u, v⟩ => ?_
  have ab' : a * f₃ (f₂ a) ≠ b * f₃ (f₂ b) := by simpa [u] using ab
  by_cases same : s(a * f₃ (f₂ a), b * f₃ (f₂ b)) = s(c * f₃ (f₂ c), d * f₃ (f₂ d))
  · refine ((Law.pr_mono _ fun _ => And.left).trans_eq (pr_one ab' _ _)).trans
      (le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))
    rw [← u, ← v, Sym2.eq_iff] at same
    obtain ⟨e, e'⟩ | ⟨e, e'⟩ := same
    · linarith [ind_pos (determined e e')]
    · linarith [ind_pos (determined e' e)]
  · exact le_add_of_le_of_nonneg (pr_two ab' (by simpa [v] using cd) same _ _ _ _) (by positivity)

/-- The answers to the plaintexts `(a, 1)` and `(b, 1)` agree in `x₅` and in `x₀⁻¹ x₆`. -/
private def Alike (a b : G) (O : G × G → G × G) : Prop := O (b, 1) = (1, b * a⁻¹) * O (a, 1)

private theorem pr_five_rounds (E : (G → G → Prop) → Prop) : ((forwardOracle (Ψ₅ G G)).pr fun O => E fun a b => Alike a b O) =
    (unif (G → G)).ex fun f₁ => (unif (G → G)).ex fun f₂ => (unif (G → G)).ex fun f₃ => (unif (G → G)).pr fun f₄ =>
      E fun a b => Meet f₂ f₃ f₄ (a * f₁ 1) (b * f₁ 1) := by
  change ((unif (G → G)).ex fun f₁ => (unif (G → G)).ex fun f₂ => (unif (G → G)).ex fun f₃ => (unif (G → G)).ex fun f₄ =>
    (unif (G → G)).ex fun f₅ => 𝟙[E fun a b => Alike a b
      (((((oneRound f₁).trans (oneRound f₂)).trans (oneRound f₃)).trans (oneRound f₄)).trans (oneRound f₅))]) = _
  refine Law.ex_congr _ fun f₁ => Law.ex_congr _ fun f₂ => Law.ex_congr _ fun f₃ => Law.ex_congr _ fun f₄ => ?_
  refine (Law.ex_congr _ fun f₅ => ind_congr (iff_of_eq (congrArg E ?_))).trans (Law.ex_const _ _)
  funext a b
  simp only [Alike, Meet, oneRound, Equiv.trans_apply, Equiv.coe_fn_mk, one_mul, Prod.mk_mul_mk, Prod.mk.injEq, eq_iff_iff]
  rw [and_comm, eq_comm, eq_comm (a := f₂ (b * _) * _)]
  refine and_congr_left fun e => ?_
  rw [← e]
  simp only [mul_assoc, inv_mul_cancel_left, mul_left_inj, mul_right_inj]

private theorem pr_function (ab : a ≠ b) : (randomOracle (G × G) (G × G)).pr (Alike a b) ≤ 1 / (Fintype.card G ^ 2 - 1) := by
  have two : (1 : ℝ) < Fintype.card G := Nat.one_lt_cast.2 (Fintype.one_lt_card_iff.2 ⟨a, b, ab⟩)
  have := pr_one (G := G × G) (a := (b, 1)) (b := (a, 1)) (by simpa using ab.symm) 1 (1, b * a⁻¹)
  simp only [one_mul, Fintype.card_prod, ← sq, Nat.cast_pow] at this
  exact this.trans_le (one_div_le_one_div_of_le (by nlinarith) (sub_le_self _ zero_le_one))

private theorem pr_bijection (ab : a ≠ b) :
    (forwardOracle (uniformBijection G G)).pr (Alike a b) ≤ 1 / (Fintype.card G ^ 2 - 1) := by
  have two : 1 < Fintype.card G := Fintype.one_lt_card_iff.2 ⟨a, b, ab⟩
  have each (y : G × G) : ((unif (Equiv.Perm (G × G))).pr fun π =>
      ∀ i, π (![(a, 1), (b, 1)] i) = ![y, (1, b * a⁻¹) * y] i) = 1 / (Fintype.card (G × G)).descFactorial 2 := by
    rw [pr_perm_forall_eq (injective_pair_iff_ne.2 (by simpa using ab))
      (injective_pair_iff_ne.2 (by simpa [Prod.ext_iff, mul_inv_eq_one] using ab.symm)), Fintype.card_fin]
  refine ((Law.pr_mono _ fun π e => ⟨π (a, 1), Fin.forall_fin_two.2 ⟨rfl, e⟩⟩).trans
    (Law.pr_exists_le_card_mul_const _ fun y => (each y).le)).trans_eq ?_
  have : (1 : ℝ) < Fintype.card G := Nat.one_lt_cast.2 two
  rw [Nat.cast_descFactorial_two, Fintype.card_prod, Nat.cast_mul, ← sq]
  field_simp

/-- **The bound for five rounds is tight.** Ask `q` plaintexts with the same `x₁`, and accept if two answers are alike. -/
theorem five_rounds_are_tight : FiveRoundsAreTight := by
  classical
  intro G _ _ q few
  obtain ⟨g⟩ : Nonempty (Fin q ↪ G) := Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let E (p : Fin q × Fin q) (O : G × G → G × G) : Prop := p.1 < p.2 ∧ Alike (g p.1) (g p.2) O
  obtain ⟨D, short, run⟩ := (HasQueries.pi fun i => HasQueries.query (R := G × G) (g i, (1 : G))).map
    fun y => decide (∃ p : Fin q × Fin q, p.1 < p.2 ∧ y p.2 = (1, g p.2 * (g p.1)⁻¹) * y p.1)
  have accepts (μ : Law (G × G → G × G)) : μ.pr (D.run · = true) = μ.pr fun O => ∃ p, E p O :=
    μ.pr_congr fun O => by rw [run, decide_eq_true_eq]; rfl
  have apart {p : Fin q × Fin q} (h : p.1 < p.2) : g p.1 ≠ g p.2 := g.injective.ne h.ne
  have pairs : ∑ p : Fin q × Fin q, 𝟙[p.1 < p.2] = q * (q - 1) / 2 := by
    rw [sum_ind_eq_card, ← univ_product_univ, card_product_filter_lt, card_fin, Nat.cast_choose_two]
  generalize size : (Fintype.card G : ℝ) = N
  have pos : 0 < N := size ▸ Nat.cast_pos.2 Fintype.card_pos
  have room : 24 * q ≤ N := by rw [← size]; exact_mod_cast few
  have once p : (forwardOracle (Ψ₅ G G)).pr (E p) = 𝟙[p.1 < p.2] * ((2 - 1 / N) / N ^ 2) := by
    rw [pr_const_and]
    by_cases h : p.1 < p.2
    · rw [pr_five_rounds fun R => R (g p.1) (g p.2)]
      simp only [meet_once ((mul_ne_mul_left _).2 (apart h)), Law.ex_const, size]
    · simp [h]
  have twice p p' : ((forwardOracle (Ψ₅ G G)).pr fun O => p ≠ p' ∧ E p O ∧ E p' O) ≤ 𝟙[p.1 < p.2] * (6 / N ^ 2 * (1 / N ^ 2 +
      (𝟙[g p'.2 = g p.2 * (g p.1)⁻¹ * g p'.1] + 𝟙[g p'.2 = g p.1 * (g p.2)⁻¹ * g p'.1]) / N)) := by
    by_cases h : p ≠ p' ∧ p.1 < p.2 ∧ p'.1 < p'.2
    · obtain ⟨ne, h, h'⟩ := h
      refine (Law.pr_mono _ fun O e => And.intro e.2.1.2 e.2.2.2).trans ?_
      rw [pr_five_rounds fun R => R (g p.1) (g p.2) ∧ R (g p'.1) (g p'.2), ind_pos h, one_mul, ← size]
      refine Law.ex_le_const _ fun f₁ => (meet_twice ((mul_ne_mul_left _).2 (apart h)) ((mul_ne_mul_left _).2 (apart h'))
        ?_).trans_eq (by simp only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, mul_left_inj])
      simp only [ne_eq, Sym2.eq_iff, mul_left_inj, g.injective.eq_iff, Prod.ext_iff] at ne ⊢
      omega
    · exact (Law.pr_eq_zero _ fun O e => h ⟨e.1, e.2.1.1, e.2.2.1⟩).trans_le (by positivity)
  have determines (c : G) : ∑ p' : Fin q × Fin q, 𝟙[g p'.2 = c * g p'.1] ≤ q := by
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum fun k _ => sum_ind_le_one fun l l' e e' => g.injective (e.trans e'.symm)).trans_eq (by simp)
  have real : q * (q - 1) / 2 * ((2 - 1 / N) / N ^ 2 - 6 / N ^ 2 * (q ^ 2 / N ^ 2 + 2 * q / N)) ≤
      (forwardOracle (Ψ₅ G G)).pr fun O => ∃ p, E p O := by
    refine le_trans ?_ (sum_pr_sub_le _ E)
    rw [← pairs, mul_sub, sum_mul, sum_mul]
    refine sub_le_sub (sum_congr rfl fun p _ => once p).ge (sum_le_sum fun p _ => (sum_le_sum fun p' _ => twice p p').trans ?_)
    rw [← mul_sum, ← mul_sum, sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib]
    gcongr
    · simp [sq]
    · linarith [determines (g p.2 * (g p.1)⁻¹), determines (g p.1 * (g p.2)⁻¹)]
  have wins {ν : Law (G × G → G × G)} (h : ∀ {a b}, a ≠ b → ν.pr (Alike a b) ≤ 1 / (Fintype.card G ^ 2 - 1)) :
      q * (q - 1) / (5 * N ^ 2) ≤ D.advantage (forwardOracle (Ψ₅ G G)) ν := by
    have ideal : (ν.pr fun O => ∃ p, E p O) ≤ q * (q - 1) / 2 * (1 / (N ^ 2 - 1)) := by
      rw [← pairs, sum_mul, ← size]
      exact (Law.pr_exists_le _ E).trans (sum_le_sum fun p _ => (pr_const_and _ _ _).trans_le
        (ind_mul_le_ind_mul fun lt => h (apart lt)))
    refine le_trans ?_ (le_abs_self _)
    rw [accepts, accepts]
    refine le_trans ?_ (sub_le_sub real ideal)
    obtain rfl | one := q.eq_zero_or_pos
    · simp
    have one : (1 : ℝ) ≤ q := Nat.one_le_cast.2 one
    have ρ : q / N ≤ 1 / 24 := by rw [div_le_div_iff₀ pos (by norm_num)]; linarith
    have inv : 1 / N ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have close : 1 / (N ^ 2 - 1) ≤ 576 / 575 / N ^ 2 := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
    rw [← mul_sub, show q * (q - 1) / (5 * N ^ 2) = q * (q - 1) / 2 * (2 / 5 / N ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (sub_le_sub_left close _)) (by positivity)
    rw [div_mul_eq_mul_div, ← sub_div, ← sub_div, ← div_pow, mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [div_nonneg (Nat.cast_nonneg q) pos.le]
  exact ⟨D, by simpa using short, wins pr_function, wins pr_bijection⟩

/-- For two queries the bound of Theorem 1.1 has the right order: plaintexts with the same `x₁` agree in `x₀⁻¹ x₆` a little more
often for six rounds than for a uniform permutation. -/
theorem six_rounds_two_queries (large : 8 ≤ Fintype.card G) : ∃ D : QueryAlg (Bool × G × G) (G × G) Bool, D.AtMost 2 ∧
    1 / (2 * Fintype.card G ^ 2) ≤ D.advantage (twoWayOracle (Ψ₆ G G)) (idealPermutation (G × G)) := by
  classical
  obtain ⟨a, b, ab⟩ := Fintype.one_lt_card_iff.1 (show 1 < Fintype.card G by omega)
  refine ⟨.ask (true, a, 1) fun y => .ask (true, b, 1) fun y' => .ret (a⁻¹ * y.1 = b⁻¹ * y'.1), fun _ _ => trivial,
    le_trans ?_ (le_abs_self _)⟩
  have fifth (x x' u u' : G) : ((unif (G → G)).pr fun f => u * f x = u' * f x') =
      𝟙[u = u' ∧ x = x'] + (1 - 𝟙[x = x']) / Fintype.card G := by
    by_cases e : x = x'
    · simp [e, ← ex_ind]
    · simp [e, pr_one e]
  have fourth {a b : G} (ab : a ≠ b) (f₂ f₃ : G → G) : ((unif (G → G)).pr fun f₄ =>
      f₂ a * f₄ (a * f₃ (f₂ a)) = f₂ b * f₄ (b * f₃ (f₂ b))) ≤ 1 / Fintype.card G := by
    by_cases e : a * f₃ (f₂ a) = b * f₃ (f₂ b)
    · refine (Law.pr_eq_zero _ fun f₄ e' => ab ?_).trans_le (by positivity)
      rw [e, mul_left_inj] at e'
      simpa [e'] using e
    · exact (pr_one e _ _).le
  have real : (2 - 1 / Fintype.card G) / Fintype.card G ^ 2 + (1 - 1 / Fintype.card G) / Fintype.card G ≤
      (twoWayOracle (Ψ₆ G G)).pr fun O => a⁻¹ * (O (true, a, 1)).1 = b⁻¹ * (O (true, b, 1)).1 := by
    change _ ≤ (unif (G → G)).ex fun f₁ => (unif (G → G)).ex fun f₂ => (unif (G → G)).ex fun f₃ => (unif (G → G)).ex fun f₄ =>
      (unif (G → G)).ex fun f₅ => (unif (G → G)).ex fun _ =>
        let word (x : G) := x * f₁ 1 * f₃ (1 * f₂ (x * f₁ 1))
        𝟙[a⁻¹ * (word a * f₅ (1 * f₂ (a * f₁ 1) * f₄ (word a))) = b⁻¹ * (word b * f₅ (1 * f₂ (b * f₁ 1) * f₄ (word b)))]
    refine Law.const_le_ex _ fun f₁ => ?_
    have ab' := (mul_ne_mul_left (f₁ 1)).2 ab
    have cancel (x u v : G) : x⁻¹ * (x * f₁ 1 * u * v) = f₁ 1 * (u * v) := by group
    simp only [Law.ex_const, one_mul, cancel, mul_right_inj, ex_ind]
    simp only [fifth]
    simp only [Law.ex_add, Law.ex_div_const, Law.ex_sub, Law.ex_const, ex_ind]
    refine add_le_add (meet_once ab').ge (div_le_div_of_nonneg_right (sub_le_sub_left ?_ 1) (Nat.cast_nonneg _))
    exact Law.ex_le_const _ fun f₂ => Law.ex_le_const _ fun f₃ => fourth ab' f₂ f₃
  have ideal : ((idealPermutation (G × G)).pr fun O => a⁻¹ * (O (true, a, 1)).1 = b⁻¹ * (O (true, b, 1)).1) ≤
      Fintype.card ((G × G) × G) * (1 / (Fintype.card (G × G)).descFactorial 2 : ℝ) := by
    have each (y : (G × G) × G) : ((unif (Equiv.Perm (G × G))).pr fun π =>
        ∀ i, π (![(a, 1), (b, 1)] i) = ![y.1, (b * (a⁻¹ * y.1.1), y.2)] i) = 1 / (Fintype.card (G × G)).descFactorial 2 := by
      rw [pr_perm_forall_eq (injective_pair_iff_ne.2 (by simpa using ab)) (injective_pair_iff_ne.2 fun e => ab <| by
        simpa [← mul_assoc, eq_comm, mul_inv_eq_one] using congrArg Prod.fst e), Fintype.card_fin]
    exact (Law.pr_mono (unif (Equiv.Perm (G × G))) fun π e => ⟨(π (a, 1), (π (b, 1)).2), Fin.forall_fin_two.2
      ⟨rfl, Prod.ext (eq_inv_mul_iff_mul_eq.1 e).symm rfl⟩⟩).trans (Law.pr_exists_le_card_mul_const _ fun y => (each y).le)
  simp only [QueryAlg.run, decide_eq_true_eq]
  refine le_trans ?_ (sub_le_sub real ideal)
  simp only [Nat.cast_descFactorial_two, Fintype.card_prod, Nat.cast_mul]
  have large : (8 : ℝ) ≤ Fintype.card G := by exact_mod_cast large
  generalize (Fintype.card G : ℝ) = N at large ⊢
  have : 0 < N * N - 1 := by nlinarith
  have inv : 1 / N ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) large
  have close : N * N * N * (1 / (N * N * (N * N - 1))) ≤ 1 / N + 1 / 4 / N ^ 2 := by
    field_simp
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  rw [le_sub_iff_add_le, show (2 - 1 / N) / N ^ 2 + (1 - 1 / N) / N = 1 / N + (1 - 1 / N) / N ^ 2 by ring,
    show 1 / (2 * N ^ 2) = 1 / 2 / N ^ 2 by ring]
  linarith [div_le_div_of_nonneg_right (show 1 / 2 + 1 / 4 ≤ 1 - 1 / N by linarith) (sq_nonneg N), add_div (1 / 2) (1 / 4) (N ^ 2)]

end LubyRackoffSix
