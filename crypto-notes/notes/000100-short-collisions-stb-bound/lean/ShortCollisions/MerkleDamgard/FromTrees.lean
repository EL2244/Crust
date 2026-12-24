import ShortCollisions.MerkleDamgard.Reduction
import ShortCollisions.MerkleDamgard.CriticalEdges
import ShortCollisions.Selection.Lemma

/-!
# From the shape of the offline graph to the advantage

Each of the three bounds for Merkle–Damgård hashing is one of the two theorems here, together with a proof that the offline graph
typically has trees.
-/

noncomputable section
namespace ShortCollisions.MD
open Real

theorem HasTrees.of_agree {V Block : Type} [Fintype V] {H H' : V × Block → V} {G : V × Block → Prop} {B : ℕ} {concerned : V → Prop}
    {A n : ℝ} (agree : ∀ x, G x → H' x = H x) (h : HasTrees H G B concerned A n) : HasTrees H' G B concerned A n := by
  rwa [HasTrees, treeAt_congr agree, reaches_congr agree]

variable {N M S T B : ℕ} [NeZero N] [NeZero M] {A n : ℝ}

/-- If all but `n` *vertices* are good, then the online run has `T` tries at `n` values, and the birthday attack. -/
theorem advantage_le_of_good_vertices (adm : Admissible N S T B) (hA : 1 ≤ A) (hn : 1 ≤ n)
    (trees : Typically (Fin N) (Fin N × Fin N) S (3 * T) fun H G => HasTrees H G B (fun _ => True) A n) :
    (mdGame N M B).advantage S T ≤ 2 ^ 20 * (T * (S + n) / N + T ^ 2 / N * (1 + S * T * A ^ 2 / N)) := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hT := adm.blocks_pos.trans adm.blocks_le
  have n0 : 0 ≤ n := by linarith
  have birthday : 0 ≤ (T : ℝ) ^ 2 / N * (1 + S * T * A ^ 2 / N) := by positivity
  have advice : 0 ≤ (S : ℝ) * T / N := by positivity
  have one : (N : ℝ)⁻¹ ≤ n / N := by rw [inv_eq_one_div]; gcongr
  have tries : n / N ≤ T * (n / N) := le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 hT)
  rw [show T * (S + n) / N = S * T / N + T * (n / N) by ring]
  -- The bound is trivial unless the offline graph is sparse.
  rcases le_or_gt (S * (3 * T)) N with sparse | dense
  swap
  · have : 1 / 3 ≤ (S : ℝ) * T / N := by
      rw [le_div_iff₀ pos]; linarith [show (N : ℝ) < S * (3 * T) by exact_mod_cast dense]
    linarith [(mdGame N M B).advantage_le_one S T, inv_pos.2 pos]
  -- Trade the advice for offline runs, and bound the chance of the online run.
  refine (advantage_le_online adm sparse le_rfl (b := 7 * (T * (n / N)) + 162 * (T ^ 2 / N * (1 + S * T * A ^ 2 / N)))
    (by linarith [inv_pos.2 pos]) (fun _ _ _ => HasTrees.of_agree) trees fun finder off typical => ?_).trans
    (by linarith [inv_pos.2 pos])
  obtain ⟨g, few⟩ := exists_goodVertices (concerned := fun _ _ => True) (fun _ _ _ => rfl) typical
  refine (g.chance_le (n := n) (by linarith) (by omega) (by simpa only [true_and] using few) finder).trans ?_
  rw [Fintype.card_fin]
  push_cast
  linear_combination tries + 108 * (by positivity : 0 ≤ (T : ℝ) ^ 2 / N)

/-- **By the selection lemma it is enough that all but `n` roots are good.** The online run has `T` tries at those, and only `B` tries
at the `S T` offline answers. -/
theorem advantage_le_of_good_roots (adm : Admissible N S T B) (hA : 1 ≤ A) (hn : 0 ≤ n)
    (trees : Typically (Fin N) (Fin N × Fin N) S (3 * T) fun H G => HasTrees H G B (IsRoot H G) A n) :
    (mdGame N M B).advantage S T ≤ 2 ^ 100 * A ^ 2 * lg N ^ 5 * stb N S T B + 2 ^ 10 * (T * n / N) := by
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast adm.sixteen_le
  have pos : (0 : ℝ) < N := by linarith
  have hT := adm.blocks_pos.trans adm.blocks_le
  have lg1 : 1 ≤ lg N := one_le_logb one_lt_two (by linarith)
  have log_le : log N ≤ lg N := log_le_logb_two (by linarith)
  have roots : 0 ≤ T * n / N := by positivity
  have one : (N : ℝ)⁻¹ ≤ stb N S T B := by
    rw [inv_eq_one_div, stb]; gcongr; exact_mod_cast (Nat.one_le_pow 2 T hT).trans (Nat.le_add_left _ (S * T * B))
  have logs : stb N S T B ≤ A ^ 2 * lg N ^ 5 * stb N S T B :=
    le_mul_of_one_le_left ((inv_pos.2 pos).le.trans one) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ lg1))
  -- There is nothing to prove unless the conjectured bound is small.
  rcases le_or_gt (2 ^ 12 * (S * T * B + T ^ 2)) N with sparse | dense
  swap
  · have : 1 / 2 ^ 12 ≤ stb N S T B := by
      rw [stb, le_div_iff₀ pos]; linarith [show (N : ℝ) < 2 ^ 12 * (S * T * B + T ^ 2) by exact_mod_cast dense]
    linarith [(mdGame N M B).advantage_le_one S T]
  have few : 2 ^ 10 * (S * (3 * T)) ≤ N := by nlinarith [Nat.le_mul_of_pos_right (S * T) adm.blocks_pos]
  have power (k : ℕ) (le : k ≤ 5) : (N : ℝ) ^ k ≤ exp (5 * lg N) := (pow_le_pow_right₀ (by linarith) le).trans <| by
    rw [← exp_log (pow_pos pos 5), exp_le_exp, log_pow]; push_cast; linarith
  -- The selection lemma applies, with `L = 5 lg N`.
  have hard : (randomFunction (Fin N × (Fin N × Fin N)) (Fin N)).HardToSelect S (3 * T) (5 * lg N) :=
    hardToSelect_function ⟨adm.advice_pos, by omega, by simpa using few, by simpa using power 1 (by norm_num),
      le_trans (by simp [pow_three]) (power 3 (by norm_num))⟩
  -- Trade the advice for offline runs whose graph has the trees.
  refine (advantage_le_online adm (by omega) (L := 5 * lg N) (by linarith)
    (b := 2 ^ 97 * (A ^ 2 * lg N ^ 5 * stb N S T B) + 9 * (T * n / N)) (by linarith [inv_pos.2 pos])
    (fun _ _ _ agree h => by rw [isRoot_congr agree]; exact h.of_agree agree) trees fun finder off typical => ?_).trans (by linarith)
  -- The online run then needs a bad root, the birthday attack or a critical edge.
  obtain ⟨g, bad⟩ := exists_goodVertices (fun _ _ same => of_graph isRoot_congr same) typical
  refine (g.chance_le_of_roots hard (by linarith) adm.blocks_pos (by omega) hA hn (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin, mul_pow]; omega) (le_trans ?_ (power 5 le_rfl)) bad finder).trans ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) (by norm_num : 2 ≤ 4), pow_pos pos 4]
  · have lg0 : 0 ≤ lg N := by linarith
    rw [Fintype.card_fin, stb]
    push_cast
    have table : 0 ≤ A ^ 2 * lg N ^ 5 * (S * T * B / N) := by positivity
    have birthday : 0 ≤ A ^ 2 * lg N ^ 5 * (T ^ 2 / N) := by positivity
    simp only [div_eq_mul_inv] at table birthday ⊢
    linarith only [table, birthday]

end ShortCollisions.MD
