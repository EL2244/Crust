import SpnFromLpn.Tree.Length
import SpnFromLpn.Tree.Streams

/-! # One level of the recursion (Lemma 8.9) -/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography Equiv

/-- The runs of the subtrees can be replaced one at a time. -/
theorem nodeWord_indist {W : Type} [Finite W] {L L' R R' : Law (Perm (W → F2))} {S : ℕ} {δ : ℝ} (left : L ≈[S, δ] L')
    (right : R ≈[S, δ] R') (n m N : ℕ) (g s) : nodeWord n m N L R g s ≈[S, calls n m N * δ] nodeWord n m N L' R' g s := by
  have phase (g) := indist_mul (indist_pow (indist_mul (.refl g) right) n) left
  refine (indist_mul (indist_mul left right) (indist_pow (indist_mul (phase s) (indist_pow (phase g) N)) m)).mono le_rfl ?_
  exact le_of_eq (by simp only [calls]; push_cast; ring)

/-- A uniform table is a random shuffle. -/
theorem unif_map_byTable (A : Type) [Finite A] : (unif _).map (byTable (A := A)) = randomShuffle _ := by
  refine law_comp (e := lookUp (A := A)) (law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun γ x x' p => γ (Sum.elim (Sum.elim x p.1) (Sum.elim x' p.2)), fun _ => rfl, fun γ => ?_⟩)) controlled
  exact funext fun z => congrArg γ (by ext ((_ | _) | (_ | _)) <;> rfl)

/-- Each entry of the permutation matrix depends on one block of the table. -/
theorem hasCirc_byTable : ∃ C, ∀ (A : Type) [Finite A], HasCirc (byTable (A := A)) (C * Nat.card (A → F2) ^ 4) := by
  obtain ⟨c, block⟩ := exists_table_size Shuffles F2
  refine ⟨2 ^ 24 * c, fun A _ => (HasCirc.of_bits (s := c) fun p => ?_).mono (le_of_eq ?_)⟩
  · exact (block fun γ => bit p (byTable (A := A) fun _ _ => γ)).comp_proj
      ((IsProj.apply (δ := fun _ => Shuffles) fun a => p.1 (.inl (.inr (.inl a)))).comp
        (IsProj.apply (δ := fun _ => (A → F2) → Shuffles) fun a => p.1 (.inl (.inl (.inl a)))))
  · have two : Nat.card F2 = 2 := by simp
    change Nat.card ((Node A → F2) × (Node A → F2)) * c = _
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_sum, Nat.card_fin, two, pow_add]
    ring

/-- **Lemma 8.9(a).** A leaf is a plain shuffle. -/
theorem leaf_shufflesDeck {n t : ℕ} (mixes : Mixes n t) (S : ℕ) :
    ShufflesDeck (repeated n (anyShuffle Empty)) S (2 * (1 / 2 ^ t)) := by
  refine shufflesDeck_of_indist (j := 1) ?_
  rw [one_mul, run_repeated, (anyShuffle_spec Empty).run_eq, ← pow_map]
  exact (mixes.leaf.map _).indist

/-- **Lemma 8.9(b).** If the subtrees shuffle their decks, and shuffling and cutting is a weak PRF for as many inputs as
there are columns, then the node shuffles its deck. -/
theorem node_shufflesDeck : ∃ C, ∀ {A : Type} [Finite A] {c : KeyedCircuit (A ⊕ Fin 4)} {n t m N S Y : ℕ} {δ ε : ℝ},
    Mixes n t → KeepsAddress c → Nat.card (A → F2) ≤ Y → m ≤ Y → N + 1 ≤ Y → ShufflesDeck c S δ →
    WeaklyPseudorandom (shuffleAndCut cuts N m) (Nat.card (A → F2)) (S + C * Y ^ 4) ε →
    ShufflesDeck (node n m N c) S (2 * (calls n m N * δ + (Y ^ 3 / 2 ^ t + Y * ε))) := by
  obtain ⟨a, matrix⟩ := hasCirc_byTable
  obtain ⟨b, rows⟩ := grid_entry_pseudorandom
  refine ⟨a + b, fun {A _ c n t m N S Y δ ε} mixes keeps hq hm hN subtree weak => ?_⟩
  -- The subtrees are made ideal, so that the node applies its table.
  have ideal := nodeWord_indist (indist_onWires subtree leftWires) (indist_onWires subtree rightWires) n m N
    (byGadget A (law keyedProduct)) (byGadget A anyBlock)
  obtain ⟨j, hj⟩ := nodeWord_ideal n m N keeps
  rw [← run_node, hj] at ideal
  -- The table is close to that of a weak PRF, and so looks uniform.
  have size : S + a * Nat.card (A → F2) ^ 4 + b * (Nat.card (A → F2) ^ 2 * (m * (N + 1))) ≤ S + (a + b) * Y ^ 4 :=
    calc _ ≤ S + a * Y ^ 4 + b * (Y ^ 2 * (Y * Y)) := by gcongr
      _ = _ := by ring
  have table :=
    ((nodeTable_close mixes (A → F2) m N).indist.trans (rows (Indist.mono weak size le_rfl))).map (matrix A) le_rfl
  rw [unif_map_byTable] at table
  refine shufflesDeck_of_indist ((ideal.trans (indist_mul (.refl j) table)).mono le_rfl ?_)
  have nonneg : 0 ≤ ε := Indist.nonneg weak
  have steps : (m * (N + 1) * Nat.card (A → F2) : ℝ) ≤ Y ^ 3 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hm hN) hq).trans_eq (by ring)
  rw [zero_add]
  gcongr

end SpnFromLpn.Decks
