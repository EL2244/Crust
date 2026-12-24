import Shared.Cryptography.Ideal.Feistel
import Shared.Probability.PMF
import Shared.Probability.Part
import Shared.Quantum.Definitions.Queries

/-!
# Ideal oracles and Feistel networks

This file tests `randomOracle`, `bothWays`, `idealPermutation`, `idealCipher` and `feistel`. The ideal objects have the uniform
laws that Mathlib gives them. The switching lemma is exact for two queries. A Feistel network is the usual recursion, and the
textbook non-examples fail: two rounds, and three rounds with inverse queries.
-/

noncomputable section
namespace Cryptography.Sanity.IdealOracles
open QueryAlg

variable {Q R X Y K G : Type} {ε : ℝ}

/-! ## Random oracles -/

/-- A random oracle is Mathlib's uniform distribution on functions. -/
theorem toPMF_randomOracle [Fintype Q] [DecidableEq Q] [Fintype R] [Nonempty R] :
    (randomOracle Q R).toPMF = PMF.uniformOfFintype (Q → R) := Law.toPMF_unif

/-- The values of a random oracle are independent and uniform. -/
theorem randomOracle_eq_iid [Finite Q] [Finite R] [Nonempty R] : randomOracle Q R = (unif R).iid Q := unif_fun Q R

/-- The value of a random function at one point can be drawn last. -/
theorem pr_update [Finite X] [DecidableEq X] [Finite Y] [Nonempty Y] (x : X) (E : (X → Y) → Prop) :
    (randomOracle X Y).pr E = (randomOracle X Y).ex fun f => (unif Y).pr fun c => E (Function.update f x c) :=
  congrArg (·.pr E) ((isPart_update (K := fun _ => Y) x).law_eq fun f => f)

/-- Two queries tell a random function from a random permutation with advantage exactly `1 / N`, so the bound of
`queryIndist_switching` is attained. -/
theorem switching_two_iff [Fintype X] [Nontrivial X] :
    QueryIndist 2 ε (randomOracle X X) (law fun π : Equiv.Perm X => ⇑π) ↔ 1 / Fintype.card X ≤ ε := by
  classical
  refine ⟨fun h => ?_, fun h => (queryIndist_switching 2).mono le_rfl (by simpa using h)⟩
  obtain ⟨x, y, ne⟩ := exists_pair_ne X
  have := h (ask x fun a => ask y fun b => ret (decide (b = a))) (by simp)
  simp only [advantage, run_ask, run_ret, decide_eq_true_eq, pr_law, EmbeddingLike.apply_eq_iff_eq, ne.symm,
    Law.pr_false, sub_zero] at this
  rw [pr_update y] at this
  simp only [Function.update_self, Function.update_of_ne ne, pr_unif_eq, Law.ex_const] at this
  exact (le_abs_self _).trans this

/-! ## Ideal permutations and ciphers -/

/-- The oracle for both directions determines the permutation. -/
theorem bothWays_injective : Function.Injective (bothWays (X := X)) :=
  fun _ _ h => Equiv.ext fun x => congrFun h (true, x)

/-- The ideal permutation is Mathlib's uniform distribution on permutations, seen through `bothWays`. -/
theorem idealPermutation_toPMF [Fintype X] [DecidableEq X] :
    (idealPermutation X).toPMF = (PMF.uniformOfFintype (Equiv.Perm X)).map bothWays := by
  rw [idealPermutation, law, Law.toPMF_map, Law.toPMF_unif]

/-- The oracles that can occur are exactly those whose two directions undo each other. -/
theorem mem_support_idealPermutation [Finite X] {O : Bool × X → X} : O ∈ (idealPermutation X).support ↔
    (∀ x, O (false, O (true, x)) = x) ∧ ∀ y, O (true, O (false, y)) = y := by
  refine mem_support_law.trans ⟨?_, fun h => ⟨⟨fun x => O (true, x), fun y => O (false, y), h.1, h.2⟩, ?_⟩⟩
  · rintro ⟨π, rfl⟩
    simp
  · funext ⟨b, x⟩
    cases b <;> rfl

/-- Each such oracle has probability `1 / N!`. -/
theorem mass_idealPermutation [Fintype X] (π : Equiv.Perm X) :
    (idealPermutation X).mass (bothWays π) = 1 / (Fintype.card X).factorial := by
  classical
  have inj : Function.Injective (bothWays (X := X)) := fun π σ e => Equiv.ext fun x => congrFun e (true, x)
  rw [idealPermutation, law, Law.mass_map_of_injective _ inj, mass_unif, Fintype.card_perm]

/-- The ideal cipher has an independent ideal permutation for each key. -/
theorem idealCipher_eq_iid [Finite K] [Finite X] :
    idealCipher K X = ((idealPermutation X).iid K).map fun E q => E q.1 q.2 :=
  congrArg (·.map fun E (q : K × Bool × X) => E q.1 q.2) (law_pi_eq_pi fun _ : K => bothWays (X := X))

/-- The quantum library names the two directions the other way round. Its oracle is that of the inverse permutation,
so the law is the same. -/
theorem bothWays_quantum [Finite X] : (∀ π : Equiv.Perm X, Shared.Quantum.bothWays π = bothWays π⁻¹) ∧
    law (Shared.Quantum.bothWays (Y := X)) = idealPermutation X :=
  ⟨fun _ => rfl, law_comp law_inv bothWays⟩

/-! ## Feistel networks -/

section
variable [AddCommGroup G]

/-- The network is the recursion `(L, R) ↦ (R, L + fᵢ R)`, for the rounds in order. -/
theorem feistel_eq_foldl {r : ℕ} (f : Fin r → G → G) (x : G × G) :
    feistel f x = (List.ofFn f).foldl (fun y g => (y.2, y.1 + g y.2)) x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => rw [List.ofFn_succ, List.foldl_cons, ← ih]; rfl

/-- Three rounds modulo 7 with the functions `x²`, `x + 3` and `2 x`: the words are 1, 2, 5, 3, 4. -/
theorem feistel_values : feistel (G := ZMod 7) ![(· ^ 2), (· + 3), (2 * ·)] (1, 2) = (3, 4) ∧
    (feistel (G := ZMod 7) ![(· ^ 2), (· + 3), (2 * ·)]).symm (3, 4) = (1, 2) := by
  decide

/-- For bit strings, decryption is encryption with the rounds in reverse order and the halves exchanged. -/
theorem feistel_symm_xor {r m : ℕ} (f : Fin r → (Fin m → ZMod 2) → Fin m → ZMod 2) (y) :
    (feistel f).symm y = (feistel (fun i => f i.rev) y.swap).swap := by
  obtain ⟨x, rfl⟩ := (feistel f).surjective y
  have reverse : List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse :=
    List.ext_getElem (by simp) fun i _ _ => by simp [Fin.rev, Nat.sub_sub, add_comm]
  rw [Equiv.symm_apply_apply, feistel_eq_foldl, feistel_eq_foldl, reverse]
  induction List.ofFn f generalizing x with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons (l := l), ← Prod.swap_swap (List.foldl _ _ l.reverse), ← ih]
    simp [add_assoc, show g x.2 + g x.2 = 0 from funext fun _ => CharTwo.add_self_eq_zero _]

variable [Fintype G] [Nontrivial G]

/-- Two queries tell two rounds from a random function (Luby and Rackoff). -/
theorem feistel_two_fails
    (h : QueryIndist 2 ε (law fun f : Fin 2 → G → G => ⇑(feistel f)) (randomOracle (G × G) (G × G))) :
    1 - 1 / Fintype.card G ≤ ε := by
  classical
  obtain ⟨δ, ne⟩ := exists_ne (0 : G)
  have := h (ask (0, 0) fun a => ask (δ, 0) fun b => ret (decide (b.1 = δ + a.1))) (by simp)
  simp only [advantage, run_ask, run_ret, decide_eq_true_eq, pr_law] at this
  rw [Law.pr_eq_one _ fun f => by simp [feistel], pr_update (δ, 0)] at this
  have ne' : ((0, 0) : G × G) ≠ (δ, 0) := by simp [ne.symm]
  have first (c : G) : ((unif (G × G)).pr fun y => y.1 = c) = 1 / Fintype.card G :=
    (pr_unif_fst (· = c)).trans (pr_unif_eq c)
  simp only [Function.update_self, Function.update_of_ne ne', first, Law.ex_const] at this
  exact (le_abs_self _).trans this

/-- Two forward queries and one inverse query tell three rounds from an ideal permutation (Luby and Rackoff). Three rounds pass
with forward queries alone (`queryIndist_feistel_three`), and four rounds pass with both (`queryIndist_feistel_four`). -/
theorem feistel_three_fails
    (h : QueryIndist 3 ε (law fun f : Fin 3 → G → G => bothWays (feistel f)) (idealPermutation (G × G))) :
    1 - 4 / Fintype.card G ≤ ε := by
  classical
  obtain ⟨δ, ne⟩ := exists_ne (0 : G)
  have := h (ask (true, 0, 0) fun a => ask (true, δ, 0) fun b => ask (false, b.1, b.2 - δ) fun c =>
    ret (decide (c.2 = b.1 - a.1))) (by simp)
  simp only [advantage, idealPermutation, run_ask, run_ret, decide_eq_true_eq, pr_law, bothWays_true,
    bothWays_false] at this
  rw [Law.pr_eq_one _ fun f => by simp [feistel, sub_right_comm _ δ]] at this
  refine le_trans (sub_le_sub_left ?_ 1) ((le_abs_self _).trans this)
  have ne' : ((0, 0) : G × G) ≠ (δ, 0) := by simp [ne.symm]
  have moved (b : G × G) : b ≠ (b.1, b.2 - δ) := fun e => ne (sub_eq_self.1 (congrArg Prod.snd e).symm)
  have bound (T : Finset ((G × G) × G × G)) : ((unif (Equiv.Perm (G × G))).pr fun π => ∀ p ∈ T, π p.1 = p.2) ≤
      1 / (Fintype.card (G × G)).descFactorial T.card := by
    by_cases hT : ∃ σ : Equiv.Perm (G × G), ∀ p ∈ T, σ p.1 = p.2
    · exact (pr_perm_extends hT.choose_spec).le
    · exact (Law.pr_eq_zero _ (not_exists.1 hT)).trans_le (by positivity)
  refine (Law.pr_le_add _
    (F := fun π => ∃ b : G × G, ∀ p ∈ ({((0, 0), b.1, b.2 - δ), ((δ, 0), b)} : Finset _), π p.1 = p.2)
    (G := fun π => ∃ t : (G × G) × (G × G) × G, t.1 ≠ (t.2.1.1, t.2.1.2 - δ) ∧ ∀ p ∈ ({((0, 0), t.1), ((δ, 0), t.2.1),
      ((t.2.2, t.2.1.1 - t.1.1), t.2.1.1, t.2.1.2 - δ)} : Finset _), π p.1 = p.2) fun π hπ => ?_).trans ?_
  · by_cases same : π (0, 0) = ((π (δ, 0)).1, (π (δ, 0)).2 - δ)
    · exact .inl ⟨π (δ, 0), by simpa using same⟩
    · exact .inr ⟨(π (0, 0), π (δ, 0), (π.symm ((π (δ, 0)).1, (π (δ, 0)).2 - δ)).1), same, by simp [← hπ]⟩
  refine (add_le_add (Law.pr_exists_le_card_mul_const _ (p := 1 / (Fintype.card (G × G)).descFactorial 2) fun b => ?_)
    (Law.pr_exists_le_card_mul_const _ (p := 1 / (Fintype.card (G × G)).descFactorial 3) fun t => ?_)).trans ?_
  · exact (bound _).trans_eq (by rw [Finset.card_pair fun e => ne' (congrArg Prod.fst e)])
  · by_cases new : t.1 ≠ (t.2.1.1, t.2.1.2 - δ)
    · refine ((Law.pr_mono _ fun _ => And.right).trans (bound _)).trans_eq ?_
      rw [Finset.card_eq_three.2 ⟨_, _, _, fun e => ne' (congrArg Prod.fst e), fun e => new (congrArg Prod.snd e),
        fun e => moved _ (congrArg Prod.snd e), rfl⟩]
    · exact (Law.pr_eq_zero _ fun _ e => new e.1).trans_le (by positivity)
  have two : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.one_lt_card
  have four : 4 ≤ Fintype.card G * Fintype.card G := Nat.mul_le_mul Fintype.one_lt_card Fintype.one_lt_card
  simp only [Fintype.card_prod, Nat.descFactorial, Nat.sub_zero, mul_one, Nat.cast_mul,
    Nat.cast_sub (le_trans (by norm_num : 1 ≤ 4) four), Nat.cast_sub (le_trans (by norm_num : 2 ≤ 4) four), Nat.cast_one,
    Nat.cast_ofNat, zero_add, Nat.reduceAdd]
  generalize (Fintype.card G : ℝ) = N at two
  have one : 0 < N * N - 1 := by nlinarith
  have two' : 0 < N * N - 2 := by nlinarith
  have first : N * N * (1 / ((N * N - 1) * (N * N))) ≤ 1 / N := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by positivity : 0 < N * N) (by nlinarith : 0 < N * N - 1 - N)]
  have second : N * N * (N * N * N) * (1 / ((N * N - 2) * ((N * N - 1) * (N * N)))) ≤ 3 / N := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 4 ≤ N * N := by nlinarith
    nlinarith [mul_pos (by positivity : 0 < N * N) (by nlinarith : 0 < 2 * (N * N) ^ 2 - 9 * (N * N) + 6)]
  exact (add_le_add first second).trans_eq (by rw [← add_div]; norm_num)

end

end Cryptography.Sanity.IdealOracles
