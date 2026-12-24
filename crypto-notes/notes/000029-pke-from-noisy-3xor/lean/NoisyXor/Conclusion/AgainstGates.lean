import NoisyXor.ExactStatements
import NoisyXor.Conclusion.Samples
import NoisyXor.Generator.TwoCopies
import NoisyXor.ThreeXors.Gates

/-! # The assumptions survive the passage to extra gates (Proposition 11.2)

The gates raise an attacker's success by at most an inverse polynomial of our choice. So a failure probability `n ^ -i`
becomes `n ^ -(i + 1)`, and an advantage `1 / log n` becomes `2 / log n`. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter
open ThreeXors.PostQuantum (Game Pair indexSize)

variable {V : Attackers} {hardness : Hardness} {model : Positions} {k i c : ℕ} {P : ℕ → Predicate k} {m : ℕ → ℕ}

/-- Classical attackers need no extra gates, and nothing is lost. -/
theorem PredicateIsHard.classical {η : ℕ → ℝ} (hard : PredicateIsHard .classical hardness model P m η) :
    hardness.Allows fun u L => HardWith noGates (model.tuple k (Fin (2 ^ u))) (P u) (m u) (2 ^ L) (η u) := by
  rcases hard with hidden | ⟨ν, looks⟩
  · refine (hidden.allows fun _ _ _ _ le h A hA => h A (hA.mono le)).imp fun u L hidden => .inl ?_
    exact keyHiddenWith_of_planted fun A hA =>
      (Attackers.classical_success_iff _ Prod.fst (fun q x' => SameKey (P u) x' q.2) _).1 hidden A (hasCircWith_noGates.1 hA)
  · exact (looks.allows fun _ _ _ _ le h => Attackers.Indist.mono h le).imp fun u L looks =>
      .inr ⟨ν, looksIndependentWith_of_planted (indistWith_noGates.2 (Attackers.classical_indist_iff.1 looks))⟩

/-- A family of games, where none is needed. -/
def noGames (_ : List ℕ) : Game := ⟨(Law.pure (0, ∅) : Law (F2 × Set F2))⟩

theorem PredicateIsHard.exists_gates (hard : PredicateIsHard V hardness model P m (inversePower i))
    (few : ∀ u, m u ≤ 2 ^ (c * u)) : ∃ G, ConstructionWorks G V ∧
      hardness.Allows fun u L => HardWith G (model.tuple k (Fin (2 ^ u))) (P u) (m u) (2 ^ L) (inversePower (i + 1) u) := by
  obtain ⟨C, gates⟩ := NoisyXor.exists_gates
  have short {u : ℕ} (large : k + 2 ≤ u) (L : ℕ) :
      indexSize [u] + len (Tuples (2 ^ u) (m u) k × Str (m u)) + len (Str (2 ^ u)) < 2 ^ (L + (c + i + 3) * u) := by
    refine lt_of_lt_of_le ?_ (two_pow_le (a := c * u + u * 3) (by nlinarith [Nat.zero_le (i * u)]))
    have lt : u < 2 ^ u := Nat.lt_two_pow_self
    have seen := Nat.mul_le_mul (few u) (show k * u + 1 ≤ (2 ^ u) ^ 2 by nlinarith)
    have key : 2 ^ u ≤ 2 ^ (c * u) * (2 ^ u) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
    have all := Nat.mul_le_mul_left (2 ^ (c * u) * (2 ^ u) ^ 2) (two_pow_le (show 2 ≤ u by omega))
    simp only [show indexSize [u] = u + 1 from rfl, len_prod, len_fun, len_F2, len_positions, Fintype.card_fin]
    rw [pow_add, pow_mul 2 u 3]
    nlinarith
  have loss {u : ℕ} (large : k + 2 ≤ u) (L : ℕ) :
      1 - inversePower i u + 1 / (2 ^ (L + (c + i + 3) * u) : ℕ) ≤ 1 - inversePower (i + 1) u := by
    have gain : (1 / (2 ^ (L + (c + i + 3) * u) : ℕ) : ℝ) ≤ inversePower (i + 1) u := by
      rw [inversePower, ← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast two_pow_le (by nlinarith [Nat.zero_le (c * u)]))
    have two : (2 : ℝ) ≤ 2 ^ u := le_self_pow₀ one_le_two (by omega)
    have next : inversePower i u = 2 ^ u * inversePower (i + 1) u := by rw [inversePower, inversePower, pow_succ]; field_simp
    nlinarith [show 0 < inversePower (i + 1) u by unfold inversePower; positivity]
  let planted (u : ℕ) := plantedLocal (model.tuples (2 ^ u) (m u) k) (P u)
  rcases hard with hidden | ⟨ν, looks⟩
  · obtain ⟨G, stands⟩ := gates V (fun l => ⟨(planted (l.headD 0)).map fun q =>
      (q.1, {x' | SameKey (P (l.headD 0)) x' q.2})⟩)
      fun _ => ⟨unif F2, unif F2⟩
    refine ⟨G, stands.works, hidden.reduce (fun _ _ _ _ le h A hA => h A (hA.mono le)) C (c + i + 3) ?_⟩
    filter_upwards [eventually_ge_atTop (k + 2)] with u large L hidden
    exact .inl (keyHiddenWith_of_planted fun A hA =>
      (stands.game [u] (short large L) hidden A (hA.mono (two_pow_le (L.le_add_right _)))).trans (loss large L))
  · obtain ⟨G, stands⟩ := gates V noGames fun l => ⟨(planted (l.headD 0)).map Prod.fst, (model.tuples _ _ k).prod (ν.iid _)⟩
    refine ⟨G, stands.works, looks.reduce (fun _ _ _ _ le h => Attackers.Indist.mono h le) C (c + i + 3) ?_⟩
    filter_upwards [eventually_ge_atTop (k + 2)] with u large L looks
    exact .inr ⟨ν, looksIndependentWith_of_planted
      ((stands.pair [u] ((Nat.le_add_right _ _).trans_lt (short large L)) looks).mono (two_pow_le (L.le_add_right _))
        (loss large L))⟩

/-- For each length and level we name beforehand one generator that is secure, if there is any. -/
theorem NoisyGeneratorsExist.exists_gates {d : ℕ} {μ : ℝ} (generators : NoisyGeneratorsExist V hardness k μ d)
    (hint : HintIsHard V hardness) : ∃ G, ConstructionWorks G V ∧ hardness.Allows (WeakGenerator G k μ d) ∧
      hardness.Allows (LpnObfuscation.Quoted.HintIsHard G) := by
  obtain ⟨C, gates⟩ := NoisyXor.exists_gates
  let Secure (u L : ℕ) (F : Law (LocalMap k (Fin (2 ^ u)) (Fin (stretch d u)))) :=
    V.Indist (2 ^ (C * (L + 1))) (1 / u) (joint F (noisyOutputs μ)) (F.prod (unif _))
  let pair (u L : ℕ) : Pair :=
    ⟨joint (Classical.epsilon (Secure u L)) (noisyOutputs μ), (Classical.epsilon (Secure u L)).prod (unif _)⟩
  obtain ⟨G, stands⟩ := gates V noGames fun l => pair (l.headD 0) (l.tail.headD 0)
  refine ⟨G, stands.works, ?_, ?_⟩
  · refine Hardness.Holds.reduce generators (fun _ _ _ _ le => Exists.imp fun _ h => h.mono le) C 4 ?_
    filter_upwards [eventually_ge_atTop 2, linear_le_two_pow (k + 2 ^ k + 5) one_pos] with u large small L some
    rw [Nat.div_one] at small
    have index : u + (L + 4 * u) + 2 < 2 ^ (L + u) := by
      rw [pow_add]
      exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (L * (5 * u + 2))])
        (Nat.mul_le_mul (Nat.lt_two_pow_self (n := L))
          (show 5 * u + 3 ≤ 2 ^ u by nlinarith [Nat.zero_le ((k + 2 ^ k) * (u + 1))]))
    have sample := mul_le_two_pow (stretch_le d u) (show k * u + 2 ^ k + 1 ≤ 2 ^ u by nlinarith [Nat.zero_le (2 ^ k * u)])
    have short : indexSize [u, L + 4 * u] + len (LocalMap k (Fin (2 ^ u)) (Fin (stretch d u)) × Str (stretch d u)) <
        2 ^ (L + 4 * u) := by
      have := two_pow_le (show L + u ≤ L + 3 * u by omega)
      have := two_pow_le (show 2 * u + u ≤ L + 3 * u by omega)
      have := (pow_succ ..).ge.trans (two_pow_le (show L + 3 * u + 1 ≤ L + 4 * u by omega))
      simp only [show indexSize [u, L + 4 * u] = u + (L + 4 * u) + 2 from rfl, len_prod, len_fun, len_F2, len_positions,
        Fintype.card_fin, show Fintype.card (Str k) = 2 ^ k by simp]
      linarith
    refine ⟨Classical.epsilon (Secure u (L + 4 * u)),
      (stands.pair [u, L + 4 * u] short (Classical.epsilon_spec (p := Secure u (L + 4 * u)) some)).mono
        (two_pow_le (L.le_add_right _)) ?_⟩
    have gain : (1 / (2 ^ (L + 4 * u) : ℕ) : ℝ) ≤ 1 / u := one_div_le_one_div_of_le (by positivity) <|
      Nat.cast_le.2 (Nat.lt_two_pow_self.le.trans (two_pow_le (by omega)))
    exact (add_le_add le_rfl gain).trans_eq (by ring)
  · refine Hardness.Holds.reduce hint (fun _ _ _ pos le hard solved => hard (solved.mono pos le)) C 4 ?_
    filter_upwards [eventually_ge_atTop 2] with u large L
    exact stands.hint (by omega) (L.le_add_right _)

end NoisyXor
