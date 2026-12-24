import Toolkit.StandardForms
import Toolkit.HiddenStructure.HalfKey.TriangularKey
import Toolkit.HiddenStructure.FastProduct.Construction
import Toolkit.HiddenStructure.FastProduct.SeveralSources
/-!
# Section 7: structure that only the key holder sees

In the parity-check form, the assumption says that a short or sparse combination `H e` of the columns of a uniform matrix
looks like a fresh uniform column. So the holder of a key can extend a matrix by columns that look uniform, and keep a short
description of each in terms of the earlier ones. That step is common to all three theorems.
-/
namespace Toolkit
noncomputable section
open Classical Cryptography Law Matrix
open Fintype (card card_fin)
variable {B : Operations} {ρ n m r c c' : ℕ}

/-! ## Gadget trapdoors

One syndrome looks uniform. Hence so does `H E`, and hence so does `G - H E`. -/

namespace GadgetTrapdoor
variable {R ℓ : Type} [CommRing R] [Finite R] [Fintype ℓ] [Arith B R] {χ : Law (Fin m → R)}

/-- If one syndrome `H e` looks uniform given `H`, then so do the `ℓ` columns of `H E`. This is the hybrid argument of
`ManySecrets`, with no error to add. -/
theorem many_syndromes (draws : Draws B χ c') :
    Reduces B (Syn R r m χ).adv
      (vsUniform (joint (unif (Matrix (Fin r) (Fin m) R)) fun H => (columns ℓ χ).map (H * ·))).adv
      (card ℓ) 1 (card ℓ * (c' + 2 * r * m + 4 * r + 2) + r) (card ℓ * ·) := by
  have one : (Syn R r m χ).decision = ⟨joint (unif _) fun H => χ.map (H *ᵥ ·), joint (unif _) fun _ => unif _⟩ := by
    simp only [decision_def, pure_bind, add_zero]; rfl
  have fresh : Program B (fun H : Matrix (Fin r) (Fin m) R => χ.map (H *ᵥ ·)) (c' + 2 * r * m + 3 * r + 1) :=
    (Program.map (g := fun (H : Matrix (Fin r) (Fin m) R) e => H *ᵥ e) (Program.draw draws)
      (Computes.id.fst.mulVec Computes.id.snd)).le (by cost)
  simp only [NoisyEquations.adv, one, vsUniform, ← joint_uniform, ← columns_mulVec]
  exact many_columns _ fresh (by cost) (by cost)

/-- Subtracting from `G` is a bijection, so the key `(H, G - H E)` looks as uniform as `(H, H E)` does. -/
theorem subtract_from_gadget (G : Matrix (Fin r) ℓ R) (draws : Draws B χ c') :
    Reduces B (Syn R r m χ).adv (vsUniform (trapdoorKey χ G)).adv
      (card ℓ) 1 (card ℓ * (c' + 2 * r * m + 7 * r + 2) + 2 * r) (card ℓ * ·) := by
  refine (many_syndromes draws).thenMap (fun x : Matrix (Fin r) (Fin m) R × Matrix (Fin r) ℓ R => pure (x.1, G - x.2))
    (3 * r * card ℓ + r) (by prog; cost) (by cost) (Law.ext' fun F => ?real) (Law.ext' fun F => ?random)
  case real => simp only [trapdoorKey, joint, ex_bind', ex_map, ex_pure']
  case random =>
    simp only [ex_bind', ex_pure', ex_unif_pair]
    exact ex_congr _ fun H => ex_unif_equiv (Equiv.subLeft G) fun C => F (H, C)

/-- Theorem 7.1, with the further columns indexed by any finite type. -/
theorem reduces (G : Matrix (Fin r) ℓ R) (res : LocalWithResidue R ρ) (large : 11 ≤ r) (size : m = n + r)
    (inv : Inverts B R c) (draws : Draws B χ c') :
    Reduces B (Plain R n m χ).adv (vsUniform (trapdoorKey χ G)).adv
      (card ℓ) 1 (card ℓ * (c' + 2 * (m + 2) ^ 2) + 400 * (m + c + 6) ^ 3)
      fun ε => card ℓ * (1.001 * ε + (ρ : ℝ)⁻¹ ^ n / (ρ - 1)) :=
  ((SyndromeForm.to_syndrome res inv size χ large).decision.then (subtract_from_gadget G draws)).cost
    (by unfold SyndromeForm.steps gaussCost; rw [size]; ring_nf; omega)

/-- In the numerical cases, the additive term absorbs the factor `ℓ ≤ 2 ^ b`. -/
theorem bound_le {ℓ a b : ℕ} {factor ε : ℝ} (few : (ℓ : ℝ) ≤ 2 ^ b) (rounded : ℓ * 1.001 ≤ factor) (nonneg : 0 ≤ ε) :
    ℓ * (1.001 * ε + ((2 : ℕ) : ℝ)⁻¹ ^ (a + b) / ((2 : ℕ) - 1)) ≤ factor * ε + 2⁻¹ ^ a := by
  rw [mul_add, ← mul_assoc, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one, pow_add, Nat.cast_ofNat]
  refine add_le_add (mul_le_mul_of_nonneg_right rounded nonneg) ?_
  calc (ℓ : ℝ) * (2⁻¹ ^ a * 2⁻¹ ^ b) ≤ 2 ^ b * (2⁻¹ ^ a * 2⁻¹ ^ b) := by gcongr
    _ = 2⁻¹ ^ a := by rw [mul_left_comm, ← mul_pow]; norm_num

end GadgetTrapdoor

/-- **Theorem 7.1.** -/
theorem gadget_trapdoor : GadgetTrapdoor := by
  intro B R _ _ _ ρ n r m ℓ c c' χ G res large size inv draws
  simpa only [card_fin] using GadgetTrapdoor.reduces G res large size inv draws

theorem gadget_trapdoor_sized : GadgetTrapdoor.Sized := by
  intro B _ G inv draws source
  have error : Draws B source.error _ := Program.pi fun _ => draws
  exact (gadget_trapdoor B _ 2 1024 _ _ _ _ _ _ G (residue_zmod Nat.prime_two 23 rfl) (by omega) rfl inv error).round
    (by omega) (Decision.adv_nonneg _) (by norm_num)
    fun _ => GadgetTrapdoor.bound_le (a := 1000) (b := 24) (by norm_num) (by norm_num)

/-! ## Half of the key can be a public string

The holder finds preimages because `H (E z) + C z = (H E + C) z`. For this, `H E + C` need not equal the gadget matrix. It is
enough that the two agree on and above the diagonal, so the blocks of `C` below the diagonal can be anything. -/

namespace HalfKey
variable {q k β : ℕ} [NeZero q] [Arith B (ZMod q)]

/-- Part (a): overwrite the blocks below the diagonal of a gadget key by uniform ones. -/
theorem of_gadget_key (χ : Law (Fin m → ZMod q)) :
    Reduces B (vsUniform (trapdoorKey χ (gadget β : Blocks q r k))).adv (vsUniform (halfKey r k β χ)).adv
      1 1 (r * (4 * (r * k) + 2)) fun ε => ε :=
  .of_maps overwrite_program (overwrite_key β χ) overwrite_uniform

/-- Part (b): the system `(H E + C) z = u` is triangular, and is solved one row after another. -/
theorem finds_preimages (enough : q ≤ β ^ k) (extracts : ExtractsDigits B q β c) :
    FindsPreimages B q r k β m (r * (k * (3 * r + c + 2) + 2)) := by
  refine ⟨fun x => solveRows β x.1 x.2 r le_rfl, (solveRows_program extracts r le_rfl).le (by cost), fun H E W u => ?_⟩
  refine ⟨?_, solveRows_digits enough r le_rfl⟩
  rw [mulVec_mulVec, ← add_mulVec]
  exact funext fun row => solveRows_solves enough (triangular β (H * E) W) r le_rfl row row.2

end HalfKey

/-- **Theorem 7.2.** -/
theorem half_key : HalfKey := by
  intro B q r k β m _ _
  refine ⟨fun ρ n c c' χ power large size inv draws => ?_, fun c => HalfKey.finds_preimages⟩
  have key := GadgetTrapdoor.reduces (gadget β : HalfKey.Blocks q r k) power.local large size inv draws
  have half := key.trans (HalfKey.of_gadget_key χ)
  simp only [Fintype.card_prod, card_fin, Nat.mul_one, Nat.cast_mul] at half
  exact half.cost (by rw [size]; ring_nf; omega)

theorem half_key_sized : HalfKey.Sized := by
  intro B _ source
  obtain ⟨looksUniform, preimages⟩ := half_key B (2 ^ 16) 736 8 4 1584
  refine ⟨fun inv draws => ?_, fun extracts => ?_⟩
  · have error : Draws B source.error _ := Program.pi fun _ => draws
    refine (looksUniform 2 848 _ _ _ ⟨Nat.prime_two, 15, rfl⟩ (by omega) rfl inv error).round
      (by omega) (Decision.adv_nonneg _) (by norm_num) fun ε => ?_
    rw [← Nat.cast_mul]
    exact GadgetTrapdoor.bound_le (a := 800) (b := 48) (by norm_num) (by norm_num)
  · obtain ⟨solve, program, solves⟩ := preimages 64 (by norm_num) extracts
    exact ⟨solve, program.le (by norm_num), solves⟩

/-! ## A matrix that the key holder can multiply quickly

Start from `p 0` uniform rows. Round `i` appends `p (i + 1) - p i` rows, each a combination of `t i` earlier rows or unit
vectors. The inner product of such a row with `x` is the same combination of values that are already known
(`product_program`), and by the hardness of decoding the row looks uniform. -/

namespace FastProduct
variable {F : Type} [Field F] [Fintype F] [Arith B F] (inv : Inverts B F c)
include inv

/-- Given a uniform matrix `M`, one new row looks uniform. This is the systematic form of Remark 4.2, with `C = Mᵀ`. -/
theorem one_row {a : ℕ} (pos : 1 ≤ a) (χ : Law (Fin (a + n) → F)) :
    Reduces B (Plain F a (a + n) χ).adv
      (Decision.mk (joint (unif _) (newRow χ)) (joint (unif _) fun _ => unif _)).adv
      1 1 (SystematicForm.steps a n c + a * (n + 1)) fun ε => 7 / 2 * ε := by
  refine (SystematicForm.reduces (residue_field F) inv pos χ).thenMap (fun x : Samples F (Fin n) (Fin a) => pure (x.1ᵀ, x.2))
    (a * (n + 1)) (by prog; cost) (by omega) (Law.ext' fun G => ?_) (Law.ext' fun G => ?_)
  all_goals
    rw [← transpose_uniform (m := Fin n) (n := Fin a)]
    simp only [systematicSyndrome, joint, newRow, ex_bind', ex_map, ex_pure', ex_unif_pair, vecMul_withIdentity,
      transpose_transpose]

/-- So a round takes a uniform matrix to one that looks uniform: replace its new rows one at a time. -/
theorem one_round {a b : ℕ} {χ : Law (Fin (a + n) → F)} (pos : 1 ≤ a) (grows : a ≤ b) (draws : Draws B χ c') :
    Reduces B (Plain F a (a + n) χ).adv (vsUniform (unif _ >>= addRows b χ)).adv
      (b - a) 1 (SystematicForm.steps a n c + a * (n + 1) + roundSteps n a b c') fun ε => (b - a : ℕ) * (7 / 2 * ε) := by
  have uniformRow : Program B (fun _ : Matrix (Fin a) (Fin n) F => unif (Fin n → F)) (rowSteps n a c') :=
    Program.uniform.uniformArray.le (by unfold rowSteps; cost)
  have rows := (one_row inv pos χ).then (many_draws (Fin (b - a)) _ (newRow_program draws) uniformRow)
  rw [card_fin] at rows
  refine rows.thenMap (fun x => pure (of (extend b x.1 x.2))) b (extend_program (α := Fin n → F))
    (by unfold roundSteps; omega) (Law.ext' fun G => ?real) (Law.ext' fun G => ?random)
  case real => simp only [joint, addRows, ex_bind', ex_map, ex_pure']
  case random =>
    simp only [joint, ← unif_fun, ex_bind', ex_pure']
    exact extend_uniform grows G

/-- The hybrid argument, by induction on the rounds. Replace the matrix before the last round by a uniform one, and then
apply `one_round`. The source of round `j` has dimension `p j`, so later rounds can use sparser vectors. -/
theorem all_rounds {L : ℕ} {p t : ℕ → ℕ} [∀ i, NeZero (p i)] (grows : Monotone p) (fits : ∀ j < L, t j ≤ p j + n)
    (draws : ∀ j < L, Draws B (exactWeight F (Fin (p j + n)) (t j)) c') (i : ℕ) (reached : i ≤ L) :
    ReducesFrom B (fun j : Fin L => (Dec F (p j) (p j + n) (t j)).adv)
      (vsUniform ((key F n p t i).map (matrix F n p t i))).adv (p i - p 0) (p i * c' + 30 * i * (p L + n + c + 5) ^ 3)
      fun ε => 7 / 2 * ∑ j : Fin i, (p (j + 1) - p j) * ε (j.castLE reached) := by
  induction i with
  | zero =>
    rw [show (key F n p t 0).map (matrix F n p t 0) = unif _ from rfl]
    exact (ReducesFrom.same _).le (by omega) (by omega) (by simp)
  | succ i earlier =>
    have more : p i ≤ p (i + 1) := grows (by omega)
    have steps := steps_le (n := n) (c := c) (c' := c') more (grows reached)
    have total : p (i + 1) * c' + 30 * (i + 1) * (p L + n + c + 5) ^ 3 =
        p i * c' + 30 * i * (p L + n + c + 5) ^ 3 + ((p (i + 1) - p i) * c' + 30 * (p L + n + c + 5) ^ 3) := by
      obtain ⟨new, rows⟩ := Nat.exists_eq_add_of_le more
      rw [rows, Nat.add_sub_cancel_left]; generalize (p L + n + c + 5) ^ 3 = cube; ring
    have before := (earlier (by omega)).thenMap (addRows_program (b := p (i + 1)) (draws i reached))
    have last := ReducesFrom.single (P := fun j : Fin L => (Dec F (p j) (p j + n) (t j)).adv) ⟨i, reached⟩
      (one_round inv (Nat.pos_of_neZero _) more (draws i reached))
    rw [random_matrix_succ i (fits i reached)]
    refine (ReducesFrom.add (before.le rfl ?_ fun _ => le_rfl) (last.le rfl ?_ fun _ => le_rfl)).le ?_ le_rfl fun ε => ?_
    · omega
    · dsimp only; omega
    · have := grows i.zero_le; dsimp only; omega
    · rw [Fin.sum_univ_castSucc, mul_add, mul_left_comm, Nat.cast_sub more]
      exact le_rfl

end FastProduct

open FastProduct in
/-- **Theorem 7.4.** -/
theorem fast_product : FastProduct := by
  intro B F _ _ _ n L c c' c'' p t _ grows fits inv drawsVectors drawsLists
  exact ⟨key_cells L, key_program grows L drawsLists, product_program grows L,
    all_rounds inv grows fits drawsVectors L le_rfl⟩

theorem fast_product_sized : FastProduct.Sized := by
  intro B F _ _ _ n p t inv drawsVectors drawsLists
  obtain ⟨size, drawn, product, hidden⟩ := fast_product B F n 8 256 (2 ^ 30) 64 p t
    (fun i j h => Nat.pow_le_pow_right (by omega) (by omega)) (by decide) inv drawsVectors drawsLists
  refine ⟨size.trans_le (by decide +kernel), drawn.le (by decide +kernel), product.le (by decide +kernel),
    hidden.le (by decide +kernel) (by decide +kernel) fun ε => le_of_eq ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [p]; push_cast; ring

end
end Toolkit
