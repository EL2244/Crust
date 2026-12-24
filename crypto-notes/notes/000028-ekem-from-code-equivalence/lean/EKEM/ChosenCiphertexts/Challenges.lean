import EKEM.ChosenCiphertexts.Games.Ideal
import EKEM.Scheme.Join

/-! # The law of the simulation

The games and the reduction obtain their challenges in different ways, but with the same law. Unless two of the sorted
integers are equal the halves are uniform, and then masks on the two codes of a key make no difference. -/

noncomputable section
namespace EKEM

attribute [local irreducible] first

variable {U : ℕ}

/-- A challenge for the message `K`, with halves from `μ`, a uniform tag and a uniform shared key. -/
def Source.challenge (k : Source) (μ : Law (Finset (Fin n))) (K : Message) : Law (Option (List Bool)) :=
  (μ.prod μ).bind fun JI => (randomString (2176 + 512)).map fun rest => (k.spaces K JI).map (·.encode ++ rest)

/-- The simulation for the given keys and hash function, with halves from `μ`. -/
def simulations (μ : Law (Finset (Fin n))) (keys : Fin U → Source) (H : Hash) : Law (Simulation U) :=
  (randomOracle maxQuery).bind fun f => (unif (Index U → Message)).bind fun message =>
    (Law.pi fun c : Index U => (keys c.1).challenge μ (message c)).map fun challenge =>
      ⟨revealingTags f H, f, fun i => (keys i).pk, message, challenge⟩

theorem ex_randomString_add (a b : ℕ) (φ : List Bool → ℝ) :
    (randomString (a + b)).ex φ = (unif (Chunk a)).ex fun x => (randomString b).ex fun y => φ (x.toList ++ y) := by
  rw [ex_randomString, ← ex_unif_equiv (Fin.appendEquiv a b), ex_unif_pair]
  exact Law.ex_congr _ fun x => (unif (Chunk b)).ex_congr fun y => congrArg φ (List.ofFn_fin_append x y)

theorem Keys.law_challenge (k : Keys U) (i : Fin U) (K : Message) :
    law (fun e : Chunk 512 × Page => k.challenge false i (K, e.1) e.2) =
      ((k.sk i).pk.source k.base).challenge sortedHalf K := by
  refine Law.ext' fun φ => ?_
  rw [Source.challenge, ← law_halves, ex_law, ex_unif_pair, Law.ex_comm, ex_unif_pair, Law.ex_bind, ex_law]
  refine Law.ex_congr _ fun c => ?_
  rw [Law.ex_map, show 2176 + 512 = 1648 + (528 + 512) from rfl, ex_randomString_add, ex_unif_pair, ex_unif_pair]
  refine Law.ex_congr _ fun head => ?_
  rw [ex_randomString_add]
  refine Law.ex_congr _ fun tail => (Law.ex_congr _ fun key => (unif (Chunk 512)).ex_congr fun r =>
    ?_).trans (Law.ex_const ..)
  simp only [challenge, PublicKey.encryptOn, Option.map_map, Function.comp_def, Tag.toList, List.append_assoc]
  rfl

theorem Keys.ex_challenges (k : Keys U) (φ : (Index U → Message) → (Index U → Option (List Bool)) → ℝ) :
    (unif (Index U → Draw × Page)).ex (fun ω => φ (fun c => (ω c).1.1) fun c => k.challenge false c.1 (ω c).1 (ω c).2) =
      (unif (Index U → Message)).ex fun message =>
        (Law.pi fun c : Index U => ((k.sk c.1).pk.source k.base).challenge sortedHalf (message c)).ex (φ message) := by
  let e : (Index U → Message) × (Index U → Chunk 512 × Page) ≃ (Index U → Draw × Page) :=
    ⟨fun p c => ((p.1 c, (p.2 c).1), (p.2 c).2), fun ω => (fun c => (ω c).1.1, fun c => ((ω c).1.2, (ω c).2)),
      fun _ => rfl, fun _ => rfl⟩
  rw [← ex_unif_equiv e, ex_unif_pair]
  simp only [← k.law_challenge, ← law_pi_eq_pi, ex_law]
  rfl

theorem law_freshChallenge (k : Source) (K : Message) :
    law (fun c : Chunk (8 * 46 * n + (8 * 46 * n + (2176 + 512))) => freshChallenge k.C₀ k.C₁ K (padded c.toList)) =
      k.challenge sortedHalf K := by
  refine Law.ext' fun φ => ?_
  rw [ex_law, ← ex_randomString _ fun x => φ (freshChallenge k.C₀ k.C₁ K (padded x)), ex_randomString_add,
    Source.challenge, Law.ex_bind, Law.ex_prod, sortedHalf, ex_law]
  refine Law.ex_congr _ fun x => ?_
  rw [ex_randomString_add, ex_law]
  refine Law.ex_congr _ fun y => ?_
  rw [Law.ex_map, ex_randomString, ex_randomString]
  refine Law.ex_congr _ fun z => congrArg φ ?_
  rw [Source.spaces, freshChallenge, readHalf_congr (s := padded _) (s' := padded x.toList),
    readHalf_congr (s := fun _ => padded _ (_ + _)) (s' := padded y.toList), Chunk.first_eq_toList (c := z)]
  · intro i
    rw [padded_append, padded_append, x.length_toList, y.length_toList, ite_eq_right (by omega), ite_eq_right (by omega),
      ← z.padded_toList i.2]
    exact congrArg _ (by omega)
  · intro i hi
    rw [padded_append, padded_append, x.length_toList, y.length_toList, Nat.add_sub_cancel_left,
      ite_eq_right (by omega), ite_eq_left hi]
  · intro i hi
    rw [padded_append, x.length_toList, ite_eq_left hi]

theorem ex_simulate (hU : U ≤ 2 ^ 32) (keys : Fin U → Source) (H : Hash) (φ : Simulation U → ℝ) :
    ((unif (Index U → Message)).ex fun message => (randomOracle maxQuery).ex fun f =>
      (randomOracle maxQuery).ex fun fresh => φ (simulate keys message H f fresh)) =
        (simulations sortedHalf keys H).ex φ := by
  rw [Law.ex_comm, simulations, Law.ex_bind]
  refine Law.ex_congr _ fun f => (unif (Index U → Message)).ex_congr fun message => ?_
  simp only [← law_freshChallenge, ← law_pi_eq_pi, Law.ex_map, ex_law]
  generalize hL : 8 * 46 * n + (8 * 46 * n + (2176 + 512)) = L
  rw [← ex_unif_equiv (Equiv.curry (Index U) (Fin L) Bool),
    ← ex_read (L := maxQuery) (e := fun q : Index U × Fin L => (q.1.name, q.2.val))]
  · refine Law.ex_congr _ fun fresh => congrArg (fun challenge => φ ⟨_, _, _, _, challenge⟩) (funext fun c => ?_)
    have same (i) (hi : i < L) : fresh c.name i = padded (Chunk.of (fresh c.name) : Chunk L).toList i :=
      (Chunk.padded_toList (.of (fresh c.name)) hi).symm
    refine congrArg₂ Option.map (funext fun S => congrArg _ (first_eq_first.2 fun i hi => same _ (by omega))) ?_
    exact congrArg₂ (makeSpaces _ _ · · _) (readHalf_congr fun i hi => same _ (by omega))
      (readHalf_congr fun i hi => same _ (by omega))
  · rintro ⟨⟨i, j⟩, a⟩ ⟨⟨i', j'⟩, a'⟩ h
    have := maxChallenges_def
    obtain ⟨hi, hj⟩ := List.append_inj (congrArg Prod.fst h) (length_binary.trans length_binary.symm)
    simp only [Prod.mk.injEq, Fin.ext_iff]
    exact ⟨⟨binary_inj (i.2.trans_le hU) (i'.2.trans_le hU) hi, binary_inj (j.2.trans_eq this) (j'.2.trans_eq this) hj⟩,
      congrArg Prod.snd h⟩
  · intro q
    have := n_eq
    simp only [Index.name, List.length_append, length_binary, maxQuery_def]
    omega

set_option exponentiation.threshold 400 in
theorem simulations_inside (hU : U ≤ 2 ^ 32) (keys : Fin U → Source) (H : Hash) :
    Inside (1 - 1 / 2 ^ 275) (simulations uniformHalf keys H) (simulations sortedHalf keys H) := by
  have two : Inside (1 + -(1 / 2 ^ 339)) (uniformHalf.prod uniformHalf) (sortedHalf.prod sortedHalf) :=
    (sortedHalf_inside.1.prod sortedHalf_inside.1 (by norm_num)).mono (by norm_num)
  refine .after _ fun f => .after _ fun message => .bind ((Inside.pi (fun c => two.bind _) (by norm_num)).mono ?_) _
  refine le_trans ?_ (one_add_mul_le_pow (by norm_num) _)
  linarith [card_index hU]

theorem ex_uniformHalf_image (σ : Equiv.Perm (Fin n)) (φ : Finset (Fin n) → ℝ) :
    uniformHalf.ex (fun A => φ (A.image σ)) = uniformHalf.ex φ := by
  simp only [uniformHalf, Law.ex_cond (pr_unif_pos (E := (Finset.card · = half)) ⟨_, Sorting.card_top 0⟩)]
  conv_rhs => rw [← ex_unif_comp (law_bijective
    (Finite.injective_iff_bijective.1 (Finset.image_injective σ.injective)))]
  simp only [Finset.card_image_of_injective _ σ.injective]

/-- A ciphertext does not show the masks on its two codes, or a common isometry of their first blocks. -/
theorem Source.challenge_move (pk : PublicKey) (C₀ C₁ : Padded) (g₀ g₁ : Mask n) (a : Isometries Block) :
    Source.challenge ⟨pk, move g₀ a id C₀, move g₁ a id C₁⟩ uniformHalf =
      Source.challenge ⟨pk, C₀, C₁⟩ uniformHalf := by
  refine funext fun K => Law.ext' fun φ => ?_
  simp only [challenge, Law.ex_bind, Law.ex_prod, spaces]
  rw [← ex_uniformHalf_image g₁.perm]
  refine Law.ex_congr _ fun J => ?_
  rw [← ex_uniformHalf_image g₀.perm]
  exact Law.ex_congr _ fun I => by rw [makeSpaces_move a C₀ C₁ (J := J) (I := I) (by simp) (by simp)]

end EKEM
