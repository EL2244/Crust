import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.HintProblem.LabelsFromNeighboringPositions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! # The labels hide the hidden bits

This file finishes the proof of Lemma 16.3, which `LabelsFromNeighboringPositions` began. There are two things left to
show.

A small circuit computes the selected labels from the hidden bits. It contains the first bit of the key, so it can add
up the differences to get the whole key, and the coins are not part of it.

Nobody finds all hidden bits from the labels. An inverter can make the labels from the published outputs without knowing
the key. If it then learned the hidden bits, it would try both values of the first key bit and have the key. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch SampleTests Finset Pke.Keys
variable {u k g G N : ℕ} {J : Type}

/-! ## The instance of the hint problem -/

/-- What the circuit contains: the other positions of each output, the public bits h, and the first bit of the key. -/
abbrev LabelParameter (u k : ℕ) (J : Type) (g : ℕ) : Type :=
  OtherPositions u k J g × (Fin (2 ^ u) × J × Fin g → F2) × F2

/-- The selected labels, for the parameter ρ, the hidden bits c and the key x. -/
def labelsFromKey (Q : V k → F2 → F2) (e : Fin (2 ^ u) ≃ V u) (ρ : LabelParameter u k J g) (c : V (2 ^ u))
    (x : Key u) : Fin (2 ^ u) → J → F2 :=
  selectedLabels (unmovedOutputs Q e x ρ.1) (outputSensitivity Q x ρ.1) ρ.2.1 c

/-- **The circuit** of the hint problem. It recovers the key from the hidden bits, and computes the selected labels. -/
def labelCircuit (Q : V k → F2 → F2) (e : Fin (2 ^ u) ≃ V u) :
    LabelParameter u k J g × V (2 ^ u) → Fin (2 ^ u) → J → F2
  | (ρ, c) => labelsFromKey Q e ρ c (keyFromDifferences e ρ.2.2 c)

/-- The parameter and the labels, made from outputs y with the other positions a, and from a first key bit b. -/
def labelInstance (coins : LabelCoins (Fin (2 ^ u)) J g) (a : OtherPositions u k J g)
    (y : LabelOutput (Fin (2 ^ u)) J g → F2) (b : F2) : LabelParameter u k J g × (Fin (2 ^ u) → F2 → J → F2) :=
  ((a, maskedLabelBits y coins, b), bothLabels y coins)

/-- The parameter and the labels when the outputs and the first bit do come from the key x. -/
def labelInstanceOfKey (Q : V k → F2 → F2) (e : Fin (2 ^ u) ≃ V u) (a : OtherPositions u k J g) (x : Key u)
    (coins : LabelCoins (Fin (2 ^ u)) J g) : LabelParameter u k J g × (Fin (2 ^ u) → F2 → J → F2) :=
  labelInstance coins a
    (movedOutputs (unmovedOutputs Q e x a) (outputSensitivity Q x a) (keyDifferences e x) coins.1) (x 0)

/-- By Step 1, this is distributed as an instance of the hint problem of the circuit. -/
theorem labelInstanceOfKey_planted [Finite J] {Q : V k → F2 → F2} {e : Fin (2 ^ u) ≃ V u}
    (first : e ⟨0, Nat.two_pow_pos u⟩ = 0) {a : OtherPositions u k J g} {x : Key u}
    (sensitive : HasSensitiveOutputs (outputSensitivity Q x a)) :
    law (labelInstanceOfKey Q e a x) = law fun q : LabelCoins (Fin (2 ^ u)) J g × (Fin (2 ^ u) → F2 → J → F2) =>
      letI ρ := (labelInstanceOfKey Q e a x q.1).1
      (ρ, plant₂ (labelCircuit Q e (ρ, keyDifferences e x)) (keyDifferences e x) q.2) := by
  simp only [labelInstanceOfKey, labelInstance, labelCircuit, differences_determine_key first]
  have planted := bothLabels_planted (p := unmovedOutputs Q e x a) (c := keyDifferences e x) sensitive
  exact congr(($planted).map fun z => ((a, z.1, x 0), z.2))

/-! ## Sizes -/

/-- N bounds the length of the key, the truth table of the predicate, the number of bits in the labels for 0, and the
number of outputs set aside for them. All sizes below are then at most 64 N⁶. -/
structure LabelSizesLe (u k m g N : ℕ) : Prop where
  key : 2 ^ u ≤ N
  table : 2 ^ k ≤ N
  bits : 2 ^ u * m ≤ N
  outputs : 2 ^ u * (m * g) ≤ N

/-- Recovering the key takes one sum for each of its bits. -/
theorem hasCirc_keyFromDifferences {α : Type} [Bits α] (e : Fin (2 ^ u) ≃ V u) {b : α → F2} {c : α → V (2 ^ u)}
    (hb : IsProj b) (hc : IsProj c) : HasCirc (fun y => keyFromDifferences e (b y) (c y)) (2 ^ u * (2 ^ u + 1)) := by
  have difference (j : ℕ) : HasCirc (fun y => if h : j < 2 ^ u then c y ⟨j, h⟩ else 0) 0 := by
    by_cases h : j < 2 ^ u <;> simp only [h, dite_true, dite_false] <;> exact IsProj.hasCirc (by fun_prop)
  have keyBit (v : V u) : HasCirc (fun y => keyFromDifferences e (b y) (c y) v) (2 ^ u + 1) :=
    (HasCirc.op (· + ·) (hb.hasCirc (s := 0)) (.sum (range (e.symm v)) fun j _ => difference j)).mono (by simp)
  simpa using HasCirc.pi_const keyBit

/-- A predicate of k key bits takes k lookups in the key and one in the truth table. -/
theorem hasCirc_predicate_at_positions {α : Type} [Bits α] (q : V k → F2) {x : α → Key u} {a : α → Hyperedge u k}
    (hx : IsProj x) (ha : IsProj a) :
    HasCirc (fun y => q fun l => x y (a y l)) (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2))) := by
  have lookup (l : Fin k) : HasCirc (fun y => x y (a y l)) (2 ^ u * (u + 2)) :=
    (HasCirc.lookup (s := 0) (t := 0) hx.hasCirc (IsProj.hasCirc (by fun_prop))).mono (by simp)
  exact ((HasCirc.table q).comp (.pi_const lookup)).mono (by simp)

/-- Given the key, one bit of a selected label takes a few such predicates for each of its g outputs. -/
theorem hasCirc_labelsFromKey [Fintype J] (Q : V k → F2 → F2) (e : Fin (2 ^ u) ≃ V u) {Z : ℕ}
    (hZ : 2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) ≤ Z) (i : Fin (2 ^ u)) (j : J) :
    HasCirc (fun y : (LabelParameter u k J g × V (2 ^ u)) × Key u => labelsFromKey Q e y.1.1 y.1.2 y.2 i j)
      (g * (5 * Z + 8) + 3) := by
  have wire {f : (LabelParameter u k J g × V (2 ^ u)) × Key u → F2} (hf : IsProj f) : HasCirc f 0 := hf.hasCirc
  have predicate (q : V k → F2) (r : LabelOutput (Fin (2 ^ u)) J g) :
      HasCirc (fun y : (LabelParameter u k J g × V (2 ^ u)) × Key u => q fun l => y.2 (y.1.1.1 r l)) Z :=
    (hasCirc_predicate_at_positions q (by fun_prop) (by fun_prop)).mono hZ
  -- The bits c, h, R and p.
  have c := wire (f := fun y => y.1.2 i) (by fun_prop)
  have h (t : Fin g) := wire (f := fun y => y.1.1.2.1 (i, j, t)) (by fun_prop)
  have R := predicate fun v => Q v 0 + Q v 1
  have p (r : LabelOutput (Fin (2 ^ u)) J g) :=
    ((predicate (Q · 0) r).op (· + ·) ((R r).op (· * ·) (wire (f := fun y => y.2 (e r.1)) (by fun_prop)))).congr
      fun y => affine_in_one_bit (Q fun l => y.2 (y.1.1.1 r l)) _
  -- The labels for 0 and for 1, and the choice between them.
  have zero := HasCirc.sum univ fun t _ => p (i, j, 0, t)
  have one := HasCirc.prod univ fun t _ => (R (i, j, 1, t)).op (1 + · * ·) ((h t).op (· + ·) (p (i, j, 1, t)))
  refine ((c.op (fun c s => (c + 1) * s) zero).op (· + ·) (c.op (fun c s => c * (1 + s)) one)).mono (le_of_eq ?_)
  simp only [card_univ, Fintype.card_fin, len_F2]
  ring

/-- The circuit has polynomial size. -/
theorem hasCirc_labelCircuit [Fintype J] (Q : V k → F2 → F2) (e : Fin (2 ^ u) ≃ V u)
    (sizes : LabelSizesLe u k (Fintype.card J) g N) : HasCirc (labelCircuit (J := J) (g := g) Q e) (64 * N ^ 6) := by
  obtain ⟨key, table, bits, outputs⟩ := sizes
  have hu : u < N := Nat.lt_two_pow_self.trans_le key
  have hk : k < N := Nat.lt_two_pow_self.trans_le table
  have predicate : 2 ^ k * (k + 2) + k * (2 ^ u * (u + 2)) ≤ N * (N + 2) + N * (N * (N + 2)) := by gcongr
  have recover := hasCirc_keyFromDifferences e (α := LabelParameter u k J g × V (2 ^ u)) (b := (·.1.2.2)) (c := (·.2))
    (by fun_prop) (by fun_prop)
  refine (recover.share (.pi_const fun i => .pi_const (hasCirc_labelsFromKey Q e predicate i))).mono ?_
  calc _ = 2 ^ u * (2 ^ u + 1) + 2 ^ u * (Fintype.card J * g) * (5 * (N * (N + 2) + N * (N * (N + 2))) + 8) +
        3 * (2 ^ u * Fintype.card J) := by rw [Fintype.card_fin]; ring
    _ ≤ N * (N + 1) + N * (5 * (N * (N + 2) + N * (N * (N + 2))) + 8) + 3 * N := by gcongr
    _ ≤ 64 * N ^ 6 := by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hu)
        ring_nf
        omega

/-- So does its parameter. -/
theorem len_labelParameter_le [Fintype J] (sizes : LabelSizesLe u k (Fintype.card J) g N) :
    len (LabelParameter u k J g) ≤ 64 * N ^ 6 := by
  obtain ⟨key, table, -, outputs⟩ := sizes
  have hu : u < N := Nat.lt_two_pow_self.trans_le key
  have hk : k < N := Nat.lt_two_pow_self.trans_le table
  calc _ = 2 ^ u * (Fintype.card J * g) * (2 * k * u + 1) + 1 := by
        simp only [len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fin, ZMod.card]
        ring
    _ ≤ N * (2 * N * N + 1) + 1 := by gcongr
    _ ≤ 64 * N ^ 6 := by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hu)
        ring_nf
        omega

/-! ## Finding the hidden bits inverts the function -/

/-- What the inverter sees: for each position of the key, G outputs that read it last, with their other positions. -/
abbrev SortedOutputs (u k G : ℕ) : Type := (V u × Fin G → Hyperedge u k) × (V u × Fin G → F2)

/-- The inverter's candidate for the key, if its first bit is b. It makes the labels from the outputs that the coins
choose, asks A for the hidden bits, and adds them up. -/
def keyFromAttackOnLabels (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × F2 × Fin g ↪ Fin G)
    (A : LabelParameter u k J g × (Fin (2 ^ u) → F2 → J → F2) → V (2 ^ u)) (coins : LabelCoins (Fin (2 ^ u)) J g)
    (view : SortedOutputs u k G) (b : F2) : Key u :=
  letI chosen := chosenOutput e ι coins.1
  keyFromDifferences e b (A (labelInstance coins (fun r => view.1 (chosen r)) (fun r => view.2 (chosen r)) b))

/-- With the coins fixed, making the labels takes a few gates for each output. -/
theorem hasCirc_labelInstance [Fintype J] (sizes : LabelSizesLe u k (Fintype.card J) g N)
    (coins : LabelCoins (Fin (2 ^ u)) J g) (chosen : LabelOutput (Fin (2 ^ u)) J g → V u × Fin G) (b : F2) :
    HasCirc (fun view : SortedOutputs u k G =>
      labelInstance coins (fun r => view.1 (chosen r)) (fun r => view.2 (chosen r)) b) (5 * N) := by
  have positions : IsProj fun (view : SortedOutputs u k G) r => view.1 (chosen r) := by fun_prop
  have output (r) : HasCirc (fun view : SortedOutputs u k G => view.2 (chosen r)) 0 := IsProj.hasCirc (by fun_prop)
  have fixed (b : F2) : HasCirc (fun _ : SortedOutputs u k G => b) 0 := (IsProj.const b).hasCirc
  have masked (q : Fin (2 ^ u) × J × Fin g) :
      HasCirc (fun view : SortedOutputs u k G => maskedLabelBits (fun r => view.2 (chosen r)) coins q) 1 :=
    (output _).op (coins.2 (q.1, q.2.1) + · + ·) (fixed _)
  have label (i : Fin (2 ^ u)) (b : F2) (j : J) :
      HasCirc (fun view : SortedOutputs u k G => bothLabels (fun r => view.2 (chosen r)) coins i b j) (g + 1) :=
    ((HasCirc.sum univ fun t _ => output (i, j, 0, t)).op ((b + 1) * · + b * ·) (fixed _)).mono (by simp)
  refine (((positions.hasCirc (s := 0)).prodMk ((HasCirc.pi_const masked).prodMk (fixed b))).prodMk
    (.pi_const fun i => .pi_const fun b => .pi_const (label i b))).mono ?_
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  linarith [sizes.bits, sizes.outputs]

/-- The inverter runs A twice, and little else. -/
theorem hasCirc_keyFromAttackOnLabels [Fintype J] (sizes : LabelSizesLe u k (Fintype.card J) g N)
    (e : Fin (2 ^ u) ≃ V u) (ι : F2 × J × F2 × Fin g ↪ Fin G) {s : ℕ}
    {A : LabelParameter u k J g × (Fin (2 ^ u) → F2 → J → F2) → V (2 ^ u)} (hA : HasCirc A s)
    (coins : LabelCoins (Fin (2 ^ u)) J g) : HasCirc (keyFromAttackOnLabels e ι A coins) (2 * s + 64 * N ^ 6) := by
  have key := sizes.key
  refine (HasCirc.pi_const fun b : F2 => (hasCirc_keyFromDifferences e (IsProj.const b) IsProj.id).comp
    (hA.comp (hasCirc_labelInstance sizes coins (chosenOutput e ι coins.1) b))).mono ?_
  calc _ ≤ 2 * (N * (N + 1) + (s + 5 * N)) := by rw [ZMod.card]; gcongr
    _ ≤ 2 * s + 64 * N ^ 6 := by
        obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one.2 ((Nat.two_pow_pos u).trans_le key)
        ring_nf
        omega

/-- **Step 3.** If A finds the hidden bits, then one of the inverter's two candidates is the key. So this happens with
probability at most 5/8, whatever the coins. -/
theorem pr_finds_hidden_bits_le [Fintype J] {Q : V k → F2 → F2} (sizes : LabelSizesLe u k (Fintype.card J) g N)
    {e : Fin (2 ^ u) ≃ V u} (first : e ⟨0, Nat.two_pow_pos u⟩ = 0) (ι : F2 × J × F2 × Fin g ↪ Fin G) {s : ℕ}
    (hidden : HiddenGivenSortedOutputs Q u G 1 (2 * s + 64 * N ^ 6))
    {A : LabelParameter u k J g × (Fin (2 ^ u) → F2 → J → F2) → V (2 ^ u)} (hA : HasCirc A s)
    (coins : LabelCoins (Fin (2 ^ u)) J g) :
    ((unif (OtherPositions u k J g × Key u)).pr fun ω =>
      A (labelInstanceOfKey Q e ω.1 ω.2 coins) = keyDifferences e ω.2) ≤ 5 / 8 := by
  -- The chosen outputs have uniform other positions, independent of the key.
  have uniform := law_pair_unif (Y := fun _ (x : Key u) => x)
    (law_restrict (Ω := Hyperedge u k) (chosenOutput_injective e ι coins.1)) fun _ => law_id
  rw [← uniform, pr_law]
  refine le_trans (Law.pr_mono _ fun ω found => ⟨ω.2 0, ?_⟩)
    (hidden F2 _ (ZMod.card 2).le (hasCirc_keyFromAttackOnLabels sizes e ι hA coins))
  simp only [labelInstanceOfKey, ← chosenOutput_eq_moved Q e ι] at found
  simp only [keyFromAttackOnLabels, found, differences_determine_key first]

/-- **Lemma 16.3: Goldreich's function gives labels.** An attacker finds the hidden bits of the labels that we make with
probability at most 5/8. Except with probability 1/8, these labels are a true instance of the hint problem. -/
theorem neighbors_give_labels (hB : BiasBounds) : NeighborsGiveLabels := by
  refine ⟨6, fun J _ u k g B G s τ Q w sensitive large hu hk hG room hg hJ hidden => ?_⟩
  rw [show 2 ^ (6 * τ + 6) = 64 * (2 ^ τ) ^ 6 by ring] at hidden ⊢
  -- Number the positions, starting with 0, and the outputs at each position.
  obtain ⟨e, first⟩ : ∃ e : Fin (2 ^ u) ≃ V u, e ⟨0, Nat.two_pow_pos u⟩ = 0 :=
    ⟨(Fintype.equivOfCardEq (by simp)).setValue _ 0, Equiv.setValue_eq ..⟩
  obtain ⟨ι⟩ : Nonempty (F2 × J × F2 × Fin g ↪ Fin G) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    linarith)
  have sizes : LabelSizesLe u k (Fintype.card J) g (2 ^ τ) := by
    have outputs : 2 ^ u * (Fintype.card J * g) ≤ 2 ^ τ := (Nat.mul_le_mul_left _ (by nlinarith)).trans hG
    refine ⟨Nat.pow_le_pow_right two_pos hu, Nat.pow_le_pow_right two_pos hk, le_trans ?_ outputs, outputs⟩
    obtain rfl | positive := g.eq_zero_or_pos
    · obtain rfl : B = 0 := by simpa using hg
      omega
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ positive)
  -- Draw the other positions, the key and the coins. The hidden bits are the differences of the key.
  refine ⟨(OtherPositions u k J g × Key u) × LabelCoins (Fin (2 ^ u)) J g, LabelParameter u k J g,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun ω => (labelInstanceOfKey Q e ω.1.1 ω.1.2 ω.2).1, fun ω => keyDifferences e ω.1.2,
    labelCircuit Q e, len_labelParameter_le sizes, hasCirc_labelCircuit Q e sizes, fun A hA => ?_⟩
  calc _ ≤ 5 / 8 + (unif (OtherPositions u k J g × Key u)).pr fun ω =>
          ¬HasSensitiveOutputs (outputSensitivity Q ω.2 ω.1) :=
        pr_le_add_pr_bad_data _ (fun ω => A (labelInstanceOfKey Q e ω.1.1 ω.1.2 ω.2) = keyDifferences e ω.1.2) _
          (fun ω good => congrArg (·.pr (A · = keyDifferences e ω.2))
             (labelInstanceOfKey_planted first (not_not.1 good)).symm)
          (pr_finds_hidden_bits_le sizes first ι hidden hA)
    _ ≤ 5 / 8 + 1 / 8 := add_le_add le_rfl (pr_not_hasSensitiveOutputs hB Q w sensitive large hg hJ)
    _ = 3 / 4 := by norm_num

end AnyPredicate
