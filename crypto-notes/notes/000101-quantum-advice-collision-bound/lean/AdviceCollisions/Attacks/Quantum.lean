import AdviceCollisions.Attacks.Advice
import AdviceCollisions.Attacks.Search
import AdviceCollisions.Attacks.Sizes
import AdviceCollisions.Attacks.StoredPairs

/-!
# The quantum attack: two ways to fill one table (Section 2)

The adversary holds a table of `s` targets, which are vertices from which it knows how to finish a collision. With `u` rounds of
Grover's search it finds an edge from the salt to a target with probability about `s u² / N`. The table can be filled with `T`
targets by queries, or with `S / lg N` targets by the advice. We use whichever is larger, which is at least half of their sum.
-/

noncomputable section
namespace AdviceCollisions
open Finset Shared.Quantum

namespace Attacks
variable {V Block : Type} [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] {S T s u : ℕ}

/-- Random values are mostly different. -/
theorem le_ex_card_image (hs : s ≤ Fintype.card V) : s / 2 ≤ (unif (Fin s → V)).ex fun values => (univ.image values).card := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have each (v : V) : s * (1 / Fintype.card V : ℝ) / 2 ≤ (unif (Fin s → V)).pr fun values => ¬∀ i, ¬values i = v := by
    rw [unif_fun, Law.pr_not, Law.pr_iid_forall (unif V) (¬· = v), Law.pr_not, pr_unif_eq, Fintype.card_fin]
    linarith [Real.one_sub_pow_le_one_sub_half (n := s) (one_div_pos.2 pos).le
      (by rw [mul_one_div, div_le_one pos]; exact Nat.cast_le.2 hs)]
  refine le_of_eq_of_le ?_ ((sum_le_sum (s := univ) fun v _ => each v).trans_eq ?_)
  · rw [sum_const, card_univ, nsmul_eq_mul]
    generalize (Fintype.card V : ℝ) = N at pos
    field_simp
  · rw [← Law.ex_card_filter]
    exact Law.ex_congr _ fun values => congrArg (fun set : Finset V => (set.card : ℝ)) (by ext v; simp)

/-- **Brassard, Høyer and Tapp** query `s` edges out of the salt. Any other edge from the salt to one of their ends completes a
collision. -/
theorem table_from_queries (hM : Fintype.card V ≤ Fintype.card Block) (modest : Modest (Fintype.card V) s u)
    (queries : s + 2 * u ≤ T + 1) : QuantumSucceeds V Block S T (s * u ^ 2 / (32 * Fintype.card V)) := by
  have hu := modest.one_le_u
  have : Nonempty (Fin s) := ⟨⟨0, modest.one_le_s⟩⟩
  have : Nonempty (Fin (8 * u ^ 2)) := ⟨⟨0, Nat.mul_pos (by decide) (Nat.pow_pos hu)⟩⟩
  obtain ⟨block⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s ⊕ Fin (8 * u ^ 2)) (β := Block)
    (by simpa using modest.add_le.trans hM)
  have : Nonempty Block := ⟨block (.inl ⟨0, modest.one_le_s⟩)⟩
  have read (salt : V) :
      HasQueryAlgorithm standardOracle (fun H : V × Block → V => Law.pure fun i => H (salt, block (.inl i))) (s * 1) :=
    (HasQueryAlgorithm.pi isUnitary_standardOracle fun i => .read (fun H : V × Block → V => H) (salt, block (.inl i))).congr
      fun _ => Law.pi_pure _
  refine .of_algorithm no_advice_fits (fun _ => ()) (fun _ salt => ((read salt).bind isUnitary_standardOracle fun values =>
    hasQueryAlgorithm_search (fun c => (salt, block (.inr c))) u (univ.image values) fun c v =>
      ([block (.inl (Function.invFun values v))], [block (.inr c)])).mono (by omega)) fun salt => ?_
  have large := le_ex_card_image (V := V) (le_trans (Nat.le_add_right _ _) modest.add_le)
  rw [← ex_unif_comp (law_restrict (e := fun i => (salt, block (.inl i))) fun i i' => by simp)] at large
  have reaches := le_ex_pr_search (input := fun c => (salt, block (.inr c))) (fun c c' => by simp) hu (Fintype.card_fin _).ge
    (fun H : V × Block → V => univ.image fun i => H (salt, block (.inl i)))
    (fun H g => congrArg univ.image (funext fun i => Function.extend_apply' _ _ _ (by simp)))
    fun H => le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_image_le.trans_eq (by simp)))) modest.small
  refine le_trans ?_ (reaches.trans (Law.ex_mono _ fun H => ?_))
  · exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right large (by positivity))
  · rw [Law.pure_bind, Law.pr_map]
    exact Law.pr_mono _ fun c hit => isCollision_singleton two_pos (by simp)
      (Function.invFun_eq (f := fun i => H (salt, block (.inl i))) (by simpa using hit))

/-- **Akshima, Cash, Drucker and Wee** record a pair for each of `s` vertices, and Guo, Li, Liu and Zhang reach one of these by
Grover's search. -/
theorem table_from_advice (hM : Fintype.card V ≤ Fintype.card Block) (modest : Modest (Fintype.card V) s u)
    (fits : (Fintype.card V ^ 3) ^ s ≤ 2 ^ S) (queries : 2 * u ≤ T + 1) :
    QuantumSucceeds V Block S T (s * u ^ 2 / (32 * Fintype.card V)) := by
  have hu := modest.one_le_u
  have room := modest.add_le
  obtain ⟨block⟩ := Function.Embedding.nonempty_of_card_le hM
  obtain ⟨target⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s) (β := V) (by rw [Fintype.card_fin]; omega)
  have : Nonempty Block := ⟨block 0⟩
  have size : (univ.image target).card = s := by rw [card_image_of_injective _ target.injective, card_univ, Fintype.card_fin]
  refine .of_algorithm (card_table.trans_le fits) (fun H => storePairs block H target) (fun table salt =>
    (hasQueryAlgorithm_search (Prod.mk salt) u (univ.image target) fun m => finish block table [m]).mono (by omega))
    fun salt => ?_
  have reaches := le_ex_pr_search (Prod.mk_right_injective (β := Block) salt) hu (by omega) (fun _ => univ.image target)
    (fun _ _ => rfl) fun _ => by rw [size]; exact modest.small
  have finds := ex_le_of_hasPairs block modest.sixteen_le (search (Prod.mk salt) u (univ.image target))
    fun H pairs m (hit : H (salt, m) ∈ univ.image target) => isCollision_finish block pairs (B := 2) (salt := salt)
      (message := [m]) (target := target) (v := H (salt, m)) (by simpa using hit) one_lt_two rfl
  rw [Law.ex_const, size, show s * (u ^ 2 / (16 * Fintype.card V) : ℝ) = 2 * (s * u ^ 2 / (32 * Fintype.card V)) by ring]
    at reaches
  simp only [Law.pr_map]
  linarith [modest.one_div_le]

/-- A single query is too few to fill a table and search. Then we just guess. -/
theorem guess (hM : 1 < Fintype.card Block) : QuantumSucceeds V Block S T (1 / Fintype.card V) := by
  obtain ⟨m, m', ne⟩ := Fintype.exists_pair_of_one_lt_card hM
  have : Nonempty Block := ⟨m⟩
  refine .of_algorithm no_advice_fits (fun _ => ()) (fun _ _ => .const (Law.pure ([m], [m']))) fun salt => ?_
  change _ ≤ (unif (V × Block → V)).pr fun H => IsCollision 2 H salt ([m], [m'])
  rw [unif_fun, Law.pr_pi_update _ (salt, m)]
  refine Law.const_le_ex _ fun H => (pr_unif_eq (H (salt, m'))).ge.trans (Law.pr_mono _ fun v eq => ?_)
  exact isCollision_singleton two_pos ne (by simp [eq, ne.symm])

theorem quantum_succeeds (hN : 16 ≤ Fintype.card V) (hM : Fintype.card V ≤ Fintype.card Block) (S T : ℕ) :
    QuantumSucceeds V Block S T (1 / 8192 * min 1 ((T + S / Real.logb 2 (Fintype.card V)) * T ^ 2 / Fintype.card V)) := by
  obtain ⟨s, fits, full⟩ := exists_room (N := Fintype.card V) (by omega) S
  have gain {n : ℕ} (le : (T + 3 * (s + 1)) * T ^ 2 ≤ n) : (T + S / Real.logb 2 (Fintype.card V)) * T ^ 2 ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl full) (sq_nonneg _)) (by exact_mod_cast le)
  by_cases advice : 1 ≤ T ∧ T ≤ s
  · obtain ⟨u, hu, below, above⟩ : ∃ u, 1 ≤ u ∧ 2 * u ≤ T + 1 ∧ T ≤ 2 * u := ⟨(T + 1) / 2, by omega⟩
    obtain ⟨s', s_le, u', u_le, modest, enough⟩ := exists_modest hN (advice.1.trans advice.2) hu
      ((gain (Nat.mul_le_mul (by omega : _ ≤ 64 * s) (Nat.pow_le_pow_left above 2))).trans_eq (by push_cast; ring))
    exact (table_from_advice hM modest (fits s' s_le) (by omega)).mono enough
  by_cases queries : 2 ≤ T
  · obtain ⟨u, hu, below, above⟩ : ∃ u, 1 ≤ u ∧ 3 * u ≤ T + 1 ∧ T ≤ 4 * u := ⟨(T + 1) / 3, by omega⟩
    obtain ⟨s', s_le, u', u_le, modest, enough⟩ := exists_modest hN hu hu
      ((gain (Nat.mul_le_mul (by omega : _ ≤ 16 * u) (Nat.pow_le_pow_left above 2))).trans_eq (by push_cast; ring))
    exact (table_from_queries hM modest (by omega)).mono enough
  · have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    have tiny := gain (n := 4) (by obtain rfl | rfl : T = 0 ∨ T = 1 := (by omega) <;> omega)
    refine (guess (by omega)).mono ((le_div_iff₀ pos).2 ?_)
    push_cast at tiny
    linarith [((le_div_iff₀ pos).1 (min_le_right 1 _)).trans tiny]

end Attacks

theorem quantum_attack : QuantumAttack := by
  refine ⟨1 / 8192, by norm_num, fun N M S T _ hN hM => ?_⟩
  have attack := Attacks.quantum_succeeds (V := ZMod N) (Block := Fin M)
  rw [ZMod.card, Fintype.card_fin] at attack
  exact attack hN hM S T

/-- A quantum adversary can read its advice as bits and run a decision tree, with one quantum query for each classical one. -/
theorem quantum_covers_classical : QuantumCoversClassical := by
  intro N M S T _ hM A
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨A', bits, success⟩ := Attacks.exists_adversary (S := S) (by simp) A.advice fun advice salt =>
    .of_queryAlg (fun H : ZMod N × Fin M → ZMod N => H) (A.queries_le advice salt)
  exact ⟨A', bits, funext success⟩

end AdviceCollisions
