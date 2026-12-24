import OneKey.Cipher
import OneKey.Ratio.Composition

/-!
# The ratio in terms of chains

For a fixed key, the cipher is a composition of partly known permutations. A known path between two layers is a chain. A
cipher query with a known path out of its plaintext and another into its ciphertext is a chain too, one that passes through
`E`.
-/

namespace OneKey
open Equiv Finset

variable {K X : Type} {r : ℕ}

theorem sequential_eq_upTo (φ : Fin (r + 1) → Perm X) (P : Fin r → Perm X) :
    sequential φ P = upTo (fun i => φ i.succ * P i) r * φ 0 := by
  induction r with
  | zero => exact (one_mul _).symm
  | succ r ih =>
    rw [sequential, ih, upTo_succ _ r.lt_succ_self, ← mul_assoc,
      upTo_congr (π' := fun i => φ i.succ * P i) le_rfl r.le_succ fun _ _ => rfl]
    rfl

variable [Fintype X] [DecidableEq X]

/-- In a periodic sequence of layers, a path into an edge of layer `r` and a path out of it make one long path. -/
private theorem card_joined_le {A : ℕ → Finset (X × X)} (hA : ∀ t, IsPartialPerm (A t))
    (periodic : ∀ t, A (t + (r + 1)) = A t) (a : ℕ) {b : ℕ} (le : b ≤ r) :
    #{e ∈ A r | e.2 ∈ starts A 0 a ∧ e.1 ∈ ends A b r} ≤ #(starts A b (a + (r + 1))) := by
  rw [← ((hA r).mono (filter_subset _ _)).card_inputs]
  refine card_le_of_paths (i := b) (j := a + (r + 1)) (s := r) (t := b) (fun t _ _ => hA t) ⟨le, by omega⟩
    ⟨le_rfl, by omega⟩ fun y hy => ?_
  obtain ⟨x, hx⟩ := mem_inputs.1 hy
  simp only [mem_filter, mem_starts, mem_ends] at hx
  obtain ⟨edge, ⟨out, hout, rfl⟩, into, hinto, rfl⟩ := hx
  have path : IsPath A b (a + (r + 1)) fun t => if t ≤ r then into t else out (t - (r + 1)) := fun t hb ha => by
    obtain lt | rfl | gt := lt_trichotomy t r
    · simpa only [ite_eq_left lt.le, ite_eq_left (Nat.succ_le_of_lt lt)] using hinto t hb lt
    · simpa using edge
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show r + 1 ≤ t from gt)
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), periodic, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact hout s s.zero_le (by omega)
  exact ⟨_, path, ite_eq_left le_rfl, mem_starts.2 ⟨_, path, rfl⟩⟩

/-- The ratio falls short of 1 by at most the cost of joining each plaintext to its ciphertext. -/
private theorem deficit_le_joinCost (φ : K → Fin (r + 1) → Perm X) (k : K) {h : History (Option (Fin r)) X}
    {ω : World (Option (Fin r)) X} (c : Consistent ω h)
    (half : ∀ i, 2 * (#(table h (none, true)) + #(table h (some i, true))) ≤ Fintype.card X) :
    deficit (sequential (φ k)) h ≤ ∑ e ∈ (cycle φ).edges h k r, joinCost ((cycle φ).edges h k) r e.2 e.1 := by
  let E := (table h (none, true)).image fun e => (φ k 0 e.1, e.2)
  have size : #E = #(table h (none, true)) := card_image_of_injective _ fun e e' eq => by simpa [Prod.ext_iff] using eq
  have containsE (π : Perm X) : Contains π E ↔ Contains (π * φ k 0) (table h (none, true)) := forall_mem_image
  have reversed : (cycle φ).edges h k r = E.image Prod.swap := by
    ext ⟨y, x⟩
    rw [cycle_edges_cipher, mem_linked, image_image, mem_image]
    refine (mem_table_inv (σ := (none, true))).trans ⟨fun mem => ⟨_, mem, by simp⟩, ?_⟩
    rintro ⟨e, he, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    simpa using he
  have bound := pr_composition_contains (r := r) (A := (cycle φ).edges h k) (E := E)
    ((containsE (ω none * (φ k 0)⁻¹)).2 (by rw [inv_mul_cancel_right]; exact c.contains (none, true))).isPartialPerm
    fun t lt => by rw [size, cycle_edges_round φ h k ⟨t, lt⟩, card_linked]; exact half _
  let absorb : (Fin r → Perm X) ≃ (Fin r → Perm X) := Equiv.mulLeft fun i => φ k i.succ
  have known (P : Fin r → Perm X) :
      Extends (absorb P) ((cycle φ).edges h k) ↔ ∀ i, Contains (P i) (table h (some i, true)) :=
    forall_congr' fun i => by rw [cycle_edges_round]; exact contains_linked
  have cipher (P : Fin r → Perm X) : upTo (absorb P) r * φ k 0 = sequential (φ k) P := (sequential_eq_upTo _ _).symm
  rw [← pr_unif_equiv absorb, ← pr_unif_equiv absorb fun π => _ ∧ Contains (upTo π r) E] at bound
  simp only [known, containsE, cipher, size] at bound
  refine max_le (sum_nonneg fun _ _ => joinCost_nonneg ..) (sub_le_comm.1 ?_)
  rw [reversed, sum_image fun _ _ _ _ eq => Prod.swap_injective eq]
  exact (le_div_iff₀ (pr_unif_pos ⟨fun i => ω (some i), fun i => c.contains (some i, true)⟩)).2 bound

/-- **The ratio lemma** (Lemma 7.9). There is one term for each way of cutting the cycle into arcs. The arc through the cipher
runs from position `b` to position `a` of the next turn, and `bias` sums over the ways of cutting the rest. The terms with
`a = b` count the full chains. -/
theorem deficit_le_chains (φ : K → Fin (r + 1) → Perm X) (k : K) {h : History (Option (Fin r)) X}
    {ω : World (Option (Fin r)) X} (c : Consistent ω h)
    (half : ∀ i, 2 * (#(table h (none, true)) + #(table h (some i, true))) ≤ Fintype.card X) :
    deficit (sequential (φ k)) h ≤ ∑ b ∈ range (r + 1), ∑ a ∈ range (b + 1),
      (cycle φ).chains h k b (a + (r + 1)) * bias (fun i j => 2 * (cycle φ).chains h k i j / Fintype.card X) a b := by
  refine (deficit_le_joinCost φ k c half).trans ?_
  simp only [joinCost]
  rw [sum_comm]
  refine sum_le_sum fun b hb => ?_
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_joined_le ((cycle φ).isPartialPerm_edges k c)
    (cycle_edges_periodic φ h k) a (mem_range_succ_iff.1 hb))) (bias_nonneg (fun _ _ => by positivity) a b)

end OneKey
