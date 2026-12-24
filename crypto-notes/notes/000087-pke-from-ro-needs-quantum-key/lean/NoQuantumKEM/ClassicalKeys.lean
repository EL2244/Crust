import NoQuantumKEM.Statements
import NoQuantumKEM.Background.Margin
import NoQuantumKEM.ClassicalKeys.Faking

/-!
# A cheaper attack on classical secret keys

Section 12 of the paper. If the secret key is a string, Eve needs no walk. She fakes a key and patches the oracle at
polynomially many points. The steps are in the folder `ClassicalKeys`:

* `TwoTrees`: a short table stands for Alice's queries, and Eve reads the points that are likely to be in it;
* `Unread`: the other points of that table go unnoticed;
* `Faking`: so a faked key and table decrypt nearly as well as the real ones.
-/

namespace NoQuantumKEM
open Real (logb)

/-- The attack, before `δ` is rescaled. -/
theorem ClassicalKeyKEM.exists_attack {X Y : Register} [AddCommGroup Y] (M : ClassicalKeyKEM X Y) {S n k : ℕ} {δ : ℝ}
    (short : Fintype.card (M.PublicKey × M.SecretKey) ≤ 2 ^ S)
    (queries : ∀ pk sk, (M.enc pk).queries + (M.dec sk).queries ≤ n) (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 6 * 2 ^ S / 2 ^ k ≤ δ) :
    ∃ eve : M.PublicKey → TwoPhase X Y M.Ciphertext M.Key,
      (∀ pk, (eve pk).QueriesAtMost (classical := 3 * 2 ^ 26 * n ^ 7 * S * k ^ 3 / δ ^ 7) (quantum := n)) ∧
      M.completeness - 12 * δ ≤ M.success eve := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have reveals : RevealsAtMost M.keys S := .of_card_le short
  -- Step 1: the two tables.
  obtain ⟨t, few, hidden, fools⟩ :=
    TwoTrees.exists_final reveals hδ (η := δ ^ 2 / n ^ 2) (by positivity) ⌊2 ^ 26 * n ^ 5 * k ^ 3 / δ ^ 3⌋₊
  -- Step 2: outside Alice's table, the oracle looks uniform to `n` quantum queries.
  have uniform := fools.looksUniform reveals hn hδ hδ1 hk
  -- Step 3: Eve reads her table, and decrypts with a faked key.
  choose finish cheap run using ClassicalKeyKEM.costs_fake t queries
  refine ⟨fun pk => ⟨Table X Y, withLeaf (t.eve pk), fun D => finish (pk, D)⟩, fun pk =>
    ⟨(atMost_withLeaf (t.atMost pk)).mono (Nat.le_floor (few.trans ?_)),
      fun D => Nat.cast_le.2 ((cheap _).trans (Nat.sub_le _ _))⟩, ?_⟩
  · calc _ ≤ 3 * S / δ ^ 2 * (2 ^ 26 * n ^ 5 * k ^ 3 / δ ^ 3) / (δ ^ 2 / n ^ 2) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = _ := by field_simp
  -- Step 4: her success.
  · refine (ClassicalKeyKEM.completeness_le_fakeSuccess t queries hn hδ.le uniform hidden).trans_eq
      ((unif (X → Y)).ex_congr fun H => (M.keys H).ex_congr fun (pk, sk) => ?_)
    show agreement _ (M.fake t (pk, leaf (t.eve pk) H) H) = agreement _ ((finish (pk, (withLeaf _).run H)).run _)
    rw [run_withLeaf, funext (run _ H)]
    rfl

/-- **Theorem 12.1.** -/
theorem classical_keys : ClassicalKeys := by
  refine ⟨3 * 2 ^ 26 * 9 ^ 4 * 16 ^ 7, fun X Y _ M S n δ hS short hn queries hδ hδ1 => ?_⟩
  obtain ⟨k, large, margin, small⟩ := exists_margin hS hδ hδ1
  obtain ⟨eve, cost, success⟩ := M.exists_attack short queries hn (by positivity) (by linarith) margin
  refine ⟨eve, fun pk => ⟨(cost pk).1.mono (Nat.floor_mono ?_), (cost pk).2⟩, by linarith⟩
  have S_small := (Nat.cast_le.2 large).trans small
  generalize S + logb 2 (1 / δ) = s at small S_small
  have s_nonneg : 0 ≤ s := by linarith [S.cast_nonneg (α := ℝ)]
  calc _ ≤ 3 * 2 ^ 26 * n ^ 7 * (9 * s) * (9 * s) ^ 3 / (δ / 16) ^ 7 := by gcongr
    _ = 3 * 2 ^ 26 * 9 ^ 4 * 16 ^ 7 * n ^ 7 * s ^ 4 / δ ^ 8 * δ := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hδ1

end NoQuantumKEM
