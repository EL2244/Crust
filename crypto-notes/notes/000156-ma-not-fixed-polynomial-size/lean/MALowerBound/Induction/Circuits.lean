import MALowerBound.Compression
import MALowerBound.Compression.Chain
import MALowerBound.Induction.Lengths

/-!
# Whatever the algorithm evaluates has a small circuit

These are Steps 3 and 4 in the proof of Proposition 9.3. The algorithm is slow, but its input is short: the length `m`,
the stage, the coins, a count for each stage, and a point. So it is compressed by a circuit for one language in NP. That
language is defined without reference to any circuit, and it does not matter here whether the algorithm is right.

The paper computes `m` and `s` from the length of the input. Here `m` is written in the input and `s` is the padding, so
that one language serves for all exponents.
-/

noncomputable section

namespace MALowerBound.Family

open Complexity

variable {W : World} (𝓕 : Family W)

section

variable {𝓕} {α : Type} {e advice : α → Tree} {m s i : α → ℕ} {ρ : ∀ a, Coins W.𝔽 (𝓕.parameters (m a) (s a))}

/-- The counts of the earlier stages, which do not depend on any point, let an NP machine compute the last table. -/
theorem byCensus_table (hm : PTime (slow advice s) m) (hρ : PTime (slow advice s) ρ) (hi : PTime (slow advice s) i) :
    ∃ (counts : α → Tree) (c : ℕ), (∀ a, (advice a).size ≤ s a → (counts a).size ≤ c * (i a * ((s a).log2 + 1)) + 1) ∧
      ByCensus W.O (slow (fun a => .node (advice a) (counts a)) s) fun a => 𝓕.tableBefore (m a) (s a) (ρ a) (i a) := by
  have hs : PTime (slow advice s) s := PTree.self.snd
  obtain ⟨b, hb, small⟩ := tables_small hm hs hρ
  refine ByCensus.chain_with_advice (σ := fun a => 𝓕.tableBefore (m a) (s a) (ρ a))
    (next := fun a x => (samples _ (ρ a)).map (𝓕.value (m a) (s a) (ρ a) x.1 x.2)) ?_
    (fun _ _ => rfl) .nil hi.pbound hb small
  refine .map ?_ (byCensus_value ?_ ?_ ?_ ?_ ?_ ?_) <;> ptime

/-- One more round gives the value at a point. -/
theorem byCensus_algorithm {p : ∀ a, Fin (𝓕.M (m a)) → W.𝔽 (𝓕.parameters (m a) (s a)).κ}
    (table : ByCensus W.O e fun a => 𝓕.tableBefore (m a) (s a) (ρ a) (i a))
    (hm : PTime e m) (hs : PTime e s) (hρ : PTime e ρ) (hi : PTime e i) (hp : PTime e p) :
    ByCensus W.O e fun a => W.𝔽.bits (𝓕.algorithm (m a) (s a) (ρ a) (i a) (p a)) := by
  refine (table.bind (fun a table => 𝓕.value (m a) (s a) (ρ a) (i a) table (p a)) ?_).apply fun _ y => W.𝔽.bits y
  refine byCensus_value ?_ ?_ ?_ ?_ ?_ ?_ <;> ptime

end

/-- The circuit for the algorithm with the coins `w`, provided that its input fits in `n` bits. -/
theorem circuit_of_fits : ∃ U ∈ NPWith W.O, ∃ c, ∀ m s i w n B t,
    let π := 𝓕.parameters m s
    c * (m + w.length + i * (s.log2 + 1) + (s.log2 + 1) + (π.M * (π.κ + 1) + (π.κ + 1))) ≤ n → n ≤ s →
    InSize B (atLengthPadded U n s) t →
    MapInSize B (onBits (𝓕.algorithm m s (.ofBits _ π w) i)) ((c * (s.log2 + 1) + (π.κ + 1)) * t) := by
  -- The advice consists of the length `m`, the stage `i`, the coins `w` and the counts.
  obtain ⟨counts, b, short, table⟩ := 𝓕.byCensus_table (advice := fun a : (ℕ × ℕ × List Bool) × ℕ => enc a.1)
    (m := fun a => a.1.1) (s := fun a => a.2) (i := fun a => a.1.2.1) (ρ := fun a => .ofBits _ _ a.1.2.2)
    (show PTime enc _ by ptime) (show PTime enc _ by ptime) (show PTime enc _ by ptime)
  have : PTime (slow (fun a => .node (enc a.1) (counts a)) (·.2)) fun a => a := PTree.self.fst.fst.node PTree.self.snd
  have census := byCensus_algorithm (p := fun p j => W.𝔽.bits.symm fun b => p.2 (j, b))
    (table.pull _ (ptree_ext (ι := fun a => Fin (𝓕.M a.1.1) × Fin ((𝓕.parameters a.1.1 a.2).κ + 1) → Bool)))
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
  obtain ⟨U, hU, c, compress⟩ := census.compress
    (F := fun a : (ℕ × ℕ × List Bool) × ℕ => onBits (𝓕.algorithm a.1.1 a.2 (.ofBits _ _ a.1.2.2) a.1.2.1))
    (by ptime) (by ptime)
  refine ⟨U, hU, b + c + 9, fun m s i w n B t fits le circuit => ?_⟩
  have advice : (enc (m, i, w)).size = 2 * m + 1 + (2 * i + 1 + (enc w).size + 1) + 1 :=
    size_enc_nat m ▸ size_enc_nat i ▸ rfl
  have coins : (enc w).size ≤ _ := Tree.size_ofBits_le w
  have stage := Nat.le_mul_of_pos_right i (Nat.le_add_left 1 s.log2)
  dsimp only at fits
  generalize sum : m + w.length + _ + _ + _ = total at fits
  rw [add_mul, add_mul] at fits
  have earlier := (short ((m, i, w), s) (by dsimp only; omega)).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_left b (show i * (s.log2 + 1) ≤ total by omega)))
  have last := Nat.mul_le_mul_left c (show s.log2 + 1 ≤ total by omega)
  refine (compress ((m, i, w), s) n B t ?_ le circuit).mono (by dsimp only; gcongr; omega)
  rw [Tree.size]
  simp only [Nat.card_prod, Nat.card_fin]
  omega

/-- **Whatever the algorithm evaluates has a small circuit.** There is a language `U` in NP with this property. Let `U`,
padded with `s`, have a circuit of size `t` at a length `n` that holds the input of the algorithm. Then at every stage
and for all coins, the function that the algorithm computes has a circuit of size `O(t log s)`. -/
theorem circuit_for_algorithm : ∃ U ∈ NPWith W.O, ∃ c₀, ∀ c ≥ c₀, ∀ m n t s, c * 𝓕.inputLength m s ≤ n → n ≤ s →
    InSize (gatesWith W.A t) (atLengthPadded U n s) t →
    ∀ ρ, ∀ i ≤ 𝓕.I m, HasCircuit W.A (𝓕.algorithm m s ρ i) (c * (s.log2 + 1) * t) := by
  obtain ⟨U, hU, a, circuits⟩ := 𝓕.circuit_of_fits
  obtain ⟨b, short⟩ := 𝓕.exists_short
  refine ⟨U, hU, a * (2 * b + 1) + a + b, fun c large m n t s fits le circuit ρ i hi => ?_⟩
  obtain ⟨w, length, rfl⟩ := ρ.exists_ofBits
  obtain ⟨-, value, point, coins⟩ := short b le_rfl m s ((Nat.mul_le_mul_right _ (by omega)).trans (fits.trans le))
  have rest := 𝓕.le_inputLength m s
  have stages := Nat.mul_le_mul_right (s.log2 + 1) hi
  have size : a * (s.log2 + 1) + ((𝓕.parameters m s).κ + 1) ≤ c * (s.log2 + 1) :=
    (Nat.add_le_add_left value _).trans (add_mul a b _ ▸ Nat.mul_le_mul_right _ (by omega))
  refine ((circuits m s i w n _ t (le_trans ?_ fits) le circuit).mono (Nat.mul_le_mul_right t size)).mono_gates
    fun _ => .imp_right <| .imp_left fun h => h.trans (Nat.le_mul_of_pos_left t (by omega))
  calc _ ≤ a * ((2 * b + 1) * 𝓕.inputLength m s) :=
        Nat.mul_le_mul_left a (by simp only [add_mul, mul_assoc]; omega)
    _ ≤ _ := mul_assoc a .. ▸ Nat.mul_le_mul_right _ (by omega)

end MALowerBound.Family
