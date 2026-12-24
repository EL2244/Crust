import MinRankToLPN.Garbling.Block.Tensor
import MinRankToLPN.Garbling.Block.Array

/-!
# Pseudorandom vectors with sparse linear combinations (Proposition 11.5)

Merge tables that share their secrets into one tensor (`mergedTensor`), cancel their remainders (`exists_exact`), and read the tensor
as an array of pads (`exists_array`).
-/

noncomputable section
namespace MinRankToLPN
open Complexity PlainMinRank Pads

/-- The construction at one size. The hidden subspaces need room for `J` vectors, a margin `n`, and the conditions that cancel the
remainder. -/
theorem Pads.block_of_tables {K I B S : Type} [Field K] [Fintype K] [Algebra F2 K] [Fintype I] [Fintype B] [Fintype S]
    {g r D m pads H v w J n size : ℕ} [NeZero m] {𝒟 : Tests} {ε : ℝ} (L : Layout (Fin r) B S g D pads H)
    (tables : HasTables K I (B × Fin m) (Option S) 𝒟 ε g r pads v w)
    (room : J + n + (w + pads * (r * (Fintype.card B * m))) ≤ v) (card : Fintype.card I ^ (g + 1) = size) :
    HasBlock K D m 𝒟 ((g + 1) * (1 / 2 ^ n) + (ε + pads * ε)) g H J size := by
  obtain ⟨real, ideal, valid, pseudorandom, independent⟩ := tables
  let noise : Set ((Fin (g + 1) → Fin J) → Word K D m) := {E | ∃ α : Fin H → Fin (g + 1) → Fin J → Word K D m,
    (∀ h, ∀ u ≠ 0, ∀ j ω, IsBit (α h u j ω)) ∧ ∀ j, E j = ∑ h, ∏ u, α h u (j u)}
  have zero : 0 ∈ noise := ⟨0, fun _ _ _ _ _ => .inl rfl, fun j =>
    (Finset.sum_eq_zero fun h _ => Finset.prod_eq_zero (Finset.mem_univ 0) rfl).symm⟩
  obtain ⟨ν, near, spans⟩ := exists_array (k := K) (n := n) real (mergedTensor L)
    (mergedTensor_pseudorandom L pseudorandom (independent _ (crossTensor L))) noise zero card fun T hT => by
      -- On the subspaces that cancel the remainder, every array of contractions is such noise.
      obtain ⟨share, bits⟩ := valid T hT
      obtain ⟨W₀, W, large₀, large, products⟩ := exists_exact share
      simp only [Fintype.card_prod, Fintype.card_fin] at large₀ ⊢
      refine ⟨W₀, W, by omega, fun u => by have := large u; omega, fun y₀ y mem₀ mem => ?_⟩
      refine ⟨fun h u j => L.factor (contractedFactor T (secret (y₀ j) fun u => y u j) u) h u, fun h u ne j ω => ?_, fun j => ?_⟩
      · obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.2 ne
        refine L.isBit_factor (fun k ι a ℓ => ?_) _ _ _
        unfold contractedFactor
        simp only [column, ite_eq_right ne, secret_succ, algebraMap_smul]
        exact .const (.sum_smul _ fun i => bits k _ ne _ _ _ i)
      · refine (contract_mergedTensor L (products _ (mem₀ _) _ fun u => mem u _)).trans
          (Finset.sum_congr rfl fun h _ => Finset.prod_congr rfl fun u _ => ?_)
        unfold contractedFactor
        refine Fin.cases ?_ (fun u => ?_) u <;> simp only [secret_zero, secret_succ]
  refine ⟨ν, near, fun Θ B h => ?_⟩
  obtain ⟨E, ⟨α, bits, eq⟩, mem⟩ := spans _ h
  exact ⟨α, bits, fun j => eq j ▸ mem j⟩

/-- The hidden subspaces have room for all the linear conditions. -/
theorem Pads.block_room {q a n pads : ℕ} (large : pads + 3 ≤ q) (ha : 1 ≤ a) (hn : a ≤ n) :
    q ^ n + q + (q ^ (5 * a + 1) + pads * (q * (q ^ a * q ^ (4 * a)))) ≤ q ^ (20 * n - 1) := by
  have le {i j : ℕ} (h : i ≤ j) : q ^ i ≤ q ^ j := Nat.pow_le_pow_right (by omega) h
  calc _ = q ^ n + q ^ 1 + (pads + 1) * q ^ (5 * a + 1) := by ring
    _ ≤ q ^ (6 * n) + q ^ (6 * n) + (pads + 1) * q ^ (6 * n) :=
      add_le_add (add_le_add (le (by omega)) (le (by omega))) (Nat.mul_le_mul_left _ (le (by omega)))
    _ = q ^ (6 * n) * (pads + 3) := by ring
    _ ≤ q ^ (6 * n + 1) := Nat.mul_le_mul_left _ large
    _ ≤ _ := le (by omega)

/-- **Proposition 11.5,** with other sizes. The paper names the noise as the value of one multilinear map. We keep only what the gates
need of it: that it is a sum of `H` products, in which all factors but the first are bits. -/
theorem hasBlock {l : Filter Scale} [Regime l] (tables : TablesExist l) {g e a b H : ℕ} (merge : CanMerge (g + 1) e a b H)
    (he : 1 ≤ e) (ha : e ≤ a) (F : ℕ) {n : ℕ} (hn : a ≤ n) :
    ∀ᶠ s in l, ∀ K : BinaryField, K.degree ≤ s.q ^ F →
      HasBlock K (s.q ^ (a * b)) (s.q ^ (4 * a)) s.tests s.ε g H (s.q ^ n) (s.q ^ (20 * (g + 1) * n)) := by
  obtain ⟨pads, F', merge⟩ := merge
  obtain ⟨q₀, merge⟩ := Filter.eventually_atTop.1 merge
  apply Regime.absorb_one
  filter_upwards [tables g pads (F + F' + 1) (5 * a) (20 * n - 1) (by omega), Regime.large (l := l) (q₀ + pads + g + 3),
    Regime.power_of_two (l := l), Regime.small (l := l), Regime.pos l] with s tables large power small pos K degree
  have : NeZero (s.q ^ (4 * a)) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨merger⟩ := merge s.q (by omega) power
  have padding : Fin s.q ↪ Fin (s.q ^ e) := Fin.castLEEmb (Nat.le_self_pow (by omega) s.q)
  have tables := tables K (degree.trans (Nat.pow_le_pow_right (by omega) (by omega))) (Fin (s.q ^ a) × Fin (s.q ^ (4 * a)))
    (Option (Fin (s.q ^ F'))) (le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring))
    (by rw [Fintype.card_option, Fintype.card_fin]; exact Nat.pow_lt_pow_right (by omega) (by omega))
  obtain ⟨μ, near, noise⟩ := block_of_tables (J := s.q ^ n) (n := s.q) (size := s.q ^ (20 * (g + 1) * n)) ⟨_, merger, padding⟩ tables
    (by rw [Fintype.card_fin]; exact block_room (by omega) (by omega) hn)
    (by rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]; ring)
  have : (g + pads + 2 : ℝ) ≤ s.q := by exact_mod_cast (by omega : g + pads + 2 ≤ s.q)
  exact ⟨μ, near.mono (by nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]), noise⟩

end MinRankToLPN
