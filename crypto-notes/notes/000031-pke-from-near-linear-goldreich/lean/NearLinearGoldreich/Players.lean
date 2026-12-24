import NearLinearGoldreich.Players.FewerFactors

/-! # Many players (Section 18)

Three XORs splits products of T factors directly, but on two partitioned sets this takes more than T^T columns. So we first
reduce the number of factors to its logarithm, twice. -/
noncomputable section
namespace NearLinearGoldreich
open Finset Pke Pke.Keys Pke.BiasedNoise.Node

/-- After two reductions there are so few factors, g, that g^g is polynomial in T. -/
theorem Players.exists_sizes (k : ℕ) : ∃ e, ∀ T, ∃ q q', 4 ≤ q ∧ 4 ≤ q' ∧ T ≤ 2 ^ q ∧ k * q ≤ 2 ^ q' ∧ 2 ^ q ≤ (T + 2) ^ e ∧
    (k * q') ^ (k * q' + 3) ≤ (T + 2) ^ e := by
  obtain ⟨n, square⟩ := Filter.eventually_atTop.1 (show ∀ᶠ q' : ℕ in Filter.atTop, k * q' * (k * q' + 3) ≤ 2 ^ q' by growth)
  have log (n x : ℕ) : ∃ q, n ≤ q ∧ x ≤ 2 ^ q ∧ 2 ^ q ≤ 2 ^ (n + 1) * (x + 1) := by
    obtain ⟨i, low, high⟩ := exists_le_pow_le_mul one_lt_two x.succ_pos
    refine ⟨n + i, by omega, le_trans (by omega) (Nat.pow_le_pow_right two_pos (Nat.le_add_left i n)), ?_⟩
    rw [pow_add, pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ high
  refine ⟨6 * (2 ^ (n + 4 + 1) * (k + 1)), fun T => ?_⟩
  obtain ⟨q, hq, low, high⟩ := log 4 T
  obtain ⟨q', hq', low', high'⟩ := log (n + 4) (k * q)
  replace high : 2 ^ q ≤ (T + 2) ^ 6 := high.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_left 2 T) 5) (Nat.le_succ _))
  refine ⟨q, q', hq, by omega, low, low', high.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by positivity))), ?_⟩
  calc (k * q') ^ (k * q' + 3) ≤ 2 ^ (k * q' * (k * q' + 3)) := pow_le_pow_mul Nat.lt_two_pow_self.le _
    _ ≤ 2 ^ (2 ^ (n + 4 + 1) * (k * q + q)) :=
      Nat.pow_le_pow_right two_pos ((square q' (by omega)).trans (high'.trans (Nat.mul_le_mul_left _ (by omega))))
    _ = (2 ^ q) ^ (2 ^ (n + 4 + 1) * (k + 1)) := by rw [← pow_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_mul high _

/-- **Proposition 9.2.** On four partitioned sets with polynomially many columns there is a rule with T sets such that
short sums of products of T tables, each blind to one of these sets, split into polynomially many products. -/
theorem many_players : ∃ c, ∀ (X : Type) [Fintype X] [DecidableEq X] (T Λ a : ℕ) (Y : Finset X) (G : Fin 4 → Partitioned X),
    (∀ i, Disjoint Y (G i).set) → (Pairwise fun i j => Disjoint (G i).set (G j).set) →
    (∀ i, (T + Λ + a + #Y + ∑ j ∈ Iio i, #(G j).set + 2) ^ c ≤ (G i).columns) →
    ∃ D : Fin T → (X → F2) → Finset X, IsRule ((G 0).set ∪ (G 1).set ∪ (G 2).set) (G 3).set D ∧
      ∀ (A B : Type) [Fintype A] [Fintype B] (F : A → B → Table X), Fintype.card A * Fintype.card B ≤ 2 ^ a →
        (∀ α β, SumOf (fun g => ∃ φ : Fin T → Table X, (∀ l, Free (D l) (φ l)) ∧ g = ∏ l, φ l) (2 ^ Λ) (F α β)) →
        Splits Y (⨆ i, Thin (G i)) ((T + 2) ^ c) F := by
  obtain ⟨c, fewer⟩ := Players.fewer_factors
  obtain ⟨e, sizes⟩ := Players.exists_sizes 1152
  refine ⟨(e * c + e + 1) * 16, fun X _ _ T Λ a Y G hY hG many => ?_⟩
  obtain ⟨q, q', hq, hq', first, second, small, small'⟩ := sizes T
  have factors := Players.card_few q'
  have large : q' ≤ 1152 * q' := by omega
  generalize 1152 * q' = g at small' factors large
  have index : 2 ^ g ≤ (T + 2) ^ e := ((Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans small'
  -- Every number that occurs is at most M, where set i has M^16 columns.
  have room (i : Fin 4) : ∃ M, 2 ≤ M ∧ M ^ 16 ≤ (G i).columns ∧ (2 ^ q) ^ c ≤ M ∧ (2 ^ q') ^ c ≤ M ∧ g ^ (g + 3) ≤ M ∧
      Λ + a + #Y + ∑ j ∈ Iio i, #(G j).set ≤ M := by
    have many := many i
    rw [pow_mul] at many
    have le {k : ℕ} (h : k ≤ e * c + e + 1) : (T + 2) ^ k ≤ (T + Λ + a + #Y + ∑ j ∈ Iio i, #(G j).set + 2) ^ (e * c + e + 1) :=
      (Nat.pow_le_pow_right (by omega) h).trans (Nat.pow_le_pow_left (by omega) _)
    exact ⟨_, le_trans (by omega) (Nat.le_self_pow (by omega) _), many, (pow_le_pow_mul small c).trans (le (by omega)),
      (pow_le_pow_mul ((Nat.pow_le_pow_right two_pos large).trans index) c).trans (le (by omega)), small'.trans (le (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _)⟩
  have enough {i j : Fin 4} (lt : j < i) : (2 ^ q) ^ c * (#(G j).set + 1) ≤ (G i).columns ∧ (2 ^ q') ^ c * (#(G j).set + 1) ≤ (G i).columns := by
    obtain ⟨M, two, columns, h, h', -, sum⟩ := room i
    have : #(G j).set ≤ M := (single_le_sum (f := fun j => #(G j).set) (fun _ _ => Nat.zero_le _) (mem_Iio.2 lt)).trans (by omega)
    have bound : M * (#(G j).set + 1) ≤ M ^ 16 := by monomial_bound two
    exact ⟨(Nat.mul_le_mul_right _ h).trans (bound.trans columns), (Nat.mul_le_mul_right _ h').trans (bound.trans columns)⟩
  have apart {i j : Fin 4} (ne : i ≠ j := by decide) : Disjoint (G i).set (G j).set := hG ne
  have : NeZero (2 * (9 * q')) := ⟨by omega⟩
  -- Three rules, each chosen from the one before.
  obtain ⟨H'', rule'', splits⟩ := exists_splitting_rule (L := Players.Few q') (g := g) (h := 1) (Λ := Λ + (2 ^ q) ^ c + (2 ^ q') ^ c) (a := a)
    Y (G 0).set (fun i => G (i.castLE (show 1 + 1 ≤ 4 by decide))) (by omega) (by rw [factors, pow_one]) (fun i => hY _)
    (fun i j ne => hG ((Fin.castLE_injective _).ne ne)) (fun d => by rw [Fin.exists_fin_one]; rfl) fun i => by
      obtain ⟨M, two, columns, h, h', power, sum⟩ := room (i.castLE (by decide))
      have before := LocalGenerators.Nd.sum_Iio_le (Fin.castLE (show 1 + 1 ≤ 4 by decide)) (fun _ _ h => h) (fun j => #(G j).set) i
      have gM : g ≤ M := (Nat.le_self_pow (by omega) g).trans power
      have product := Nat.mul_le_mul gM (before.trans (show _ ≤ M by omega))
      have bound : 4 * M * (4 * M + M * M + 2) ≤ M ^ 16 := by monomial_bound two
      rw [mul_one (g + 1)]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 power) ?_) (bound.trans columns)
      omega
  obtain ⟨H', rule', reduce'⟩ := fewer (Players.Few q) (G := (G 1).set) (G 2) hq' ((Players.card_few q).trans_le second) rule'' apart
    (disjoint_union_left.2 ⟨apart, apart⟩) (enough (by decide)).2
  obtain ⟨D, rule, reduce⟩ := fewer (Fin T) (G 3) hq ((Fintype.card_fin T).trans_le first) rule' (disjoint_union_left.2 ⟨apart, apart⟩)
    (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨apart, apart⟩, apart⟩) (enough (by decide)).1
  refine ⟨D, rule, fun A B _ _ F entries hF => ?_⟩
  choose θ thin once using fun α β => reduce Λ _ (hF α β)
  choose θ' thin' twice using fun α β => reduce' _ _ (once α β)
  have rest : Splits Y (⨆ i, Thin (G i)) 0 fun α β => -(θ' α β + θ α β) :=
    .of_mem fun α β => neg_mem (add_mem (Submodule.mem_iSup_of_mem 2 (thin' α β)) (Submodule.mem_iSup_of_mem 3 (thin α β)))
  exact (((splits A B _ entries twice).mono (n' := (T + 2) ^ ((e * c + e + 1) * 16)) (iSup_le fun i => le_iSup (fun i => Thin (G i)) _)
    ((one_mul _).trans_le (index.trans (Nat.pow_le_pow_right (by omega) (by omega))))).add rest).congr fun α β => by ring

end NearLinearGoldreich
