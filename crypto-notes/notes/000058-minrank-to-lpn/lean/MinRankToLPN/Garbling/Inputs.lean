import MinRankToLPN.Garbling.Inputs.Sparse
import MinRankToLPN.Garbling.Inputs.Hiding

/-!
# The pads of the inputs (Section 12.3)

Turn the tables into pads with binary secrets (`exists_plainPad`), and merge many of these along conjunctions of literals (`inputPads`).
The active ones leave sparse noise (`outliers_opened`), and the inactive ones hide the wires of low degree (`opened_hides`).
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Pads

/-- The construction at one size. -/
theorem Pads.inputPads_of_tables {K I B S : Type} [Field K] [Finite K] [Algebra F2 K] [Fintype I] [Fintype B] [Fintype S]
    {g r D m M pads H v w w' n size : ℕ} [NeZero m] {𝒟 : Tests} {ε ε' : ℝ} (L : Layout (Term g M × Fin r) B S g D pads H)
    (tables : HasTables K I B (Option S) 𝒟 ε g r 1 v w) (room : m + n ≤ v)
    (short : Fintype.card (Fin pads × Term g M) * (m * Fintype.card I ^ (g + 1)) ≤ size)
    (thin : Fintype.card (Fin pads × Term g M) * (w + r * Fintype.card B) ≤ w')
    (loss : 2 * (Fintype.card (Fin pads × Term g M) * (2 * ((g + 1) * (1 / 2 ^ n) + (ε + ε)))) ≤ ε') :
    HasInputPads K D m 𝒟 ε' (g + 1) M size w' (H / 2 ^ g) := by
  obtain ⟨μ, shape, pad⟩ := exists_plainPad tables room
  obtain ⟨π⟩ := Function.Embedding.nonempty_of_card_le (α := (Fin pads × Term g M) × Fin (m * Fintype.card I ^ (g + 1)))
    (β := Fin size) (by rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  refine ⟨(unif (Str g)).bind fun ρ => (μ.iid _).map (inputPads L π ρ), fun P h => ?_, fun x => ?_, fun x p degree zero => ?_⟩
  · obtain ⟨ρ, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨ξ, -, rfl⟩ := Law.mem_support_map.1 h
    exact ⟨degLE_sum L π ρ ξ, degLE_publicVectors L π _⟩
  · exact (Law.ex_comm (unif (Str g)) (μ.iid _) _).trans_le <| Law.ex_le_const_support _ fun ξ h =>
      outliers_opened L π (fun p => shape _ (Law.mem_support_pi.1 h p)) thin x
  · exact (Tests.Near.bind (unif (Str g)) fun ρ _ => opened_hides L π x pad ρ degree zero).mono loss

/-- **The inputs.** All the pads of the inputs together leave only `H` products in the noise. Unlike the paper, we bound the number of
noisy positions only on average. -/
theorem hasInputPads {l : Filter Scale} [Regime l] (tables : TablesExist l) {g e a b H : ℕ} (merge : CanMerge (g + 1) e a b H)
    (he : 20 * (g + 1) ≤ e) (ha : e ≤ a) (F : ℕ) :
    ∀ᶠ s in l, ∀ K : BinaryField, K.degree ≤ s.q ^ F → ∀ M ≤ s.q ^ 10, 0 < M →
      HasInputPads K (s.q ^ (a * b)) (s.q ^ (4 * a)) s.tests s.ε (g + 1) M (s.q ^ (20 * (g + 1) * a)) (s.q ^ (3 * a))
        (H / 2 ^ g) := by
  obtain ⟨pads, F', merge⟩ := merge
  obtain ⟨q₀, merge⟩ := Filter.eventually_atTop.1 merge
  apply Regime.absorb (11 * (g + 1) + 2)
  filter_upwards [tables g 1 (F + F' + 1) a (4 * a + 1) (by omega), Regime.large (l := l) (q₀ + pads + 4 * (g + 3)),
    Regime.power_of_two (l := l), Regime.small (l := l), Regime.pos l] with s tables large power small pos K degree M few _
  obtain ⟨𝒟, q, ε⟩ := s
  dsimp only at *
  have le {i j : ℕ} (h : i ≤ j) : q ^ i ≤ q ^ j := Nat.pow_le_pow_right (by omega) h
  have double (i : ℕ) : q ^ i + q ^ i ≤ q ^ (i + 1) := (Nat.mul_two _).ge.trans (Nat.mul_le_mul_left _ (by omega))
  have : NeZero (q ^ (4 * a)) := ⟨pow_ne_zero _ (by omega)⟩
  have terms : Fintype.card (Term g M) ≤ q ^ (11 * (g + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_left ((Nat.mul_two M).le.trans ((add_le_add few few).trans (double 10))) _
  have samples : Fintype.card (Fin pads × Term g M) ≤ q ^ (11 * (g + 1) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, pow_succ']
    exact Nat.mul_le_mul (by omega) terms
  obtain ⟨merger⟩ := merge q (by omega) power
  obtain ⟨padding⟩ := Function.Embedding.nonempty_of_card_le (α := Term g M × Fin q) (β := Fin (q ^ e)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.mul_le_mul_right q terms).trans ((pow_succ _ _).ge.trans (le (by omega))))
  have tables := tables K (degree.trans (le (by omega))) (Fin (q ^ a)) (Option (Fin (q ^ F'))) (Fintype.card_fin _).le
    (by rw [Fintype.card_option, Fintype.card_fin]; exact Nat.pow_lt_pow_right (by omega) (by omega))
  refine inputPads_of_tables (n := q) ⟨_, merger, padding⟩ tables
    ((Nat.add_le_add_left (Nat.le_self_pow (by omega) q) _).trans (double _)) ?_ ?_ ?_
  · refine (Nat.mul_le_mul_right _ samples).trans ?_
    rw [Fintype.card_fin, ← pow_mul, ← pow_add, ← pow_add]
    exact le (by nlinarith [Nat.mul_le_mul_left g (by omega : 1 ≤ a)])
  · rw [Fintype.card_fin, ← pow_succ']
    exact (Nat.mul_le_mul samples (double _)).trans ((pow_add _ _ _).ge.trans (le (by omega)))
  · calc _ ≤ 2 * (Fintype.card (Fin pads × Term g M) * (2 * ((g + 1) * ε + (ε + ε)))) := by gcongr
      _ = (Fintype.card (Fin pads × Term g M) * (4 * (g + 3)) : ℕ) * ε := by
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul samples (by omega)).trans (pow_succ q _).ge)) pos.le

end MinRankToLPN
