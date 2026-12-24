import AESIndependence.Blocks
import AESIndependence.Columns.Steps
import AESIndependence.Rounds.Layers

/-!
# From columns to the whole state

Lemma 9.3: the even permutations of the input columns and those of the output columns are at a wide angle. The steps of
a rook's tour lie inside the columns, and give such an angle in the affine group. Lemma 8.9 leads from there to all even
permutations.
-/

noncomputable section
namespace AESIndependence
open Equiv
open Fintype (card)

variable {W : Type} {m a : ℕ}

namespace Columns

/-- The side `true` of the column graph has the input columns, and the side `false` their images under `σ`. -/
def division (σ : Perm (Fin m × Fin a)) (s : Bool) : Perm (Fin m × Fin a) := bif s then 1 else σ

/-- The column graph: the input column and the output column that contain a position. -/
def graph (σ : Perm (Fin m × Fin a)) (s : Bool) (p : Fin m × Fin a) : Fin m := ((division σ s).symm p).1

theorem graph_regular (σ : Perm (Fin m × Fin a)) : IsRegular (graph σ) .univ a := fun s c => by
  rw [Finset.card_filter, ← Equiv.sum_comp (division σ s), Fintype.sum_prod_type_right]
  simp [graph]

theorem graph_linked {σ : Perm (Fin m × Fin a)} (connected : Connected σ) : Linked (graph σ) fun _ => True :=
  fun A uncut s s' p q start => by
    induction connected p q generalizing s' with
    | refl => exact uncut p trivial s s' start
    | @tail r q _ same ih =>
      obtain ⟨t, e⟩ : ∃ t, graph σ t r = graph σ t q := same.elim (⟨true, ·⟩) (⟨false, ·⟩)
      exact uncut q trivial t s' (e ▸ ih t)

variable [AddCommGroup W]

/-- A state is a word at each position. -/
def positions : (Fin m → Fin a → W) ≃+ (Fin m × Fin a → W) := ⟨(Equiv.curry _ _ _).symm, fun _ _ => rfl⟩

/-- The image under `τ` of the input column `c`. -/
def column (τ : Perm (Fin m × Fin a)) (c : Fin m) : Block (Fin m → Fin a → W) (Fin a → W) :=
  (Block.ofEquiv ⟨(moveWords τ).symm, fun _ _ => rfl⟩).comp (.word _ c)

theorem column_part (τ : Perm (Fin m × Fin a)) (c : Fin m) :
    (column (W := W) τ c).part = (Block.words positions {p | (τ.symm p).1 = c}).part := by
  refine AddMonoidHom.ext fun v => positions.injective (funext fun p => ?_)
  obtain ⟨⟨c', i⟩, rfl⟩ := τ.surjective p
  rw [Block.words_part]
  show Function.uncurry (Pi.single (M := fun _ => Fin a → W) c fun i => positions v (τ (c, i))) (τ.symm (τ (c', i))) = _
  by_cases h : c' = c <;> simp [h]

variable [Fintype W] [DecidableEq W]

variable (W) in
/-- The group that applies an even permutation to each column of the division `τ`. -/
def group (τ : Perm (Fin m × Fin a)) : Subgroup (Perm (Fin m → Fin a → W)) :=
  after (moveWords τ)⁻¹ (each (Fin m) (alternatingGroup (Fin a → W)))

omit [AddCommGroup W] in
theorem group_one : group W (1 : Perm (Fin m × Fin a)) = each (Fin m) (alternatingGroup (Fin a → W)) := rfl

omit [AddCommGroup W] in
theorem each_le_alternatingGroup : each (Fin m) (alternatingGroup W) ≤ alternatingGroup (Fin m → W) :=
  (each_eq_iSup _).trans_le (iSup_le fun _ => map_alternatingGroup_le _)

omit [AddCommGroup W] in
theorem group_le (τ : Perm (Fin m × Fin a)) : group W τ ≤ alternatingGroup _ := fun g hg => by
  simpa [mul_assoc] using alternatingGroup.normal.conj_mem _ (each_le_alternatingGroup (mem_after.1 hg)) (moveWords τ)

theorem column_le_group (τ : Perm (Fin m × Fin a)) (c : Fin m) :
    (alternatingGroup (Fin a → W)).map (column τ c).act ≤ group W τ := by
  rintro _ ⟨g, even, rfl⟩
  have slide : (moveWords τ)⁻¹ * (column τ c).act g = onPart c g * (moveWords τ)⁻¹ := Equiv.ext fun v => by
    rw [column, Block.comp_act, Block.word_act]
    exact Block.proj_act (.ofEquiv ⟨(moveWords τ).symm, _⟩) _ v
  rw [group, mem_after, slide, mul_inv_cancel_right]
  exact onPart_mem_each even c

/-- With one column, that group is all of the alternating group. -/
theorem alternatingGroup_le_each : alternatingGroup (Fin 1 → W) ≤ each (Fin 1) (alternatingGroup W) := fun g even => by
  let whole : Block W (Fin 1 → W) :=
    ⟨(Block.word W 0).proj, .mk' (fun w _ => w) fun _ _ => rfl,
      fun v => funext fun i => congrArg v (Subsingleton.elim _ _)⟩
  refine mem_each.2 ⟨fun _ => whole.act g, fun _ => map_alternatingGroup_le _ ⟨g, even, rfl⟩, Equiv.ext fun v => ?_⟩
  rw [← whole.proj_incl v]
  exact whole.proj_act g _

variable [Module (ZMod 2) W] {b : ℕ}

/-- Each step lies inside a column. -/
theorem steps_le_group (large : 8 ≤ card (Fin a → W)) {σ : Perm (Fin m × Fin a)} {d : ℕ} (visits : Visits (graph σ) d)
    (o : Orientation visits.ends) (s : Bool) : ⨆ u, o.step positions s u ≤ group W (division σ s) := iSup_le fun u => by
  obtain ⟨c, inside⟩ := visits.inside s u
  have sub (t : Bool) : o.edges s u t ⊆ {p | ((division σ s).symm p).1 = c} := by
    intro p hp
    exact inside p hp.1
  have within (t : Bool) := (Block.words_within (positions (W := W)) (sub t)).congr (column_part (division σ s) c).symm
  have ne : s ≠ !s := by simp
  exact (Block.affineShears_le_map (within s) (within !s) (Block.words_disjoint _ (o.edges_disjoint ne))).trans
    ((Subgroup.map_mono (affineGroup_le_alternatingGroup large)).trans (column_le_group _ c))

/-- Lemma 8.9 for one column, beside which there are at least two more words. -/
theorem cosLE_group_affineGroup (size : card W = 2 ^ b) (hb : 4 ≤ b) (hm : 2 ≤ m) (ha : 2 ≤ a)
    (τ : Perm (Fin m × Fin a)) : CosLE (alternatingGroup _) (group W τ) (affineGroup _) √(3 / (2 * card W)) := by
  obtain ⟨k, words⟩ : ∃ k, a * m = a + (2 + k) := ⟨a * m - a - 2, by have := Nat.mul_le_mul_left a hm; omega⟩
  have more : b ≤ b * (1 + k) := Nat.le_mul_of_pos_right _ (by omega)
  have sixteen : 16 ≤ 2 ^ b := Nat.pow_le_pow_right two_pos hb
  have large : (16 : ℝ) ≤ 2 ^ b := by exact_mod_cast sixteen
  have card_column : card (Fin a → W) = (2 ^ b) ^ a := by rw [Fintype.card_fun, size, Fintype.card_fin]
  have cosine := cosLE_block_affineGroup (column (W := W) τ ⟨0, by omega⟩) (l := b) (l' := b * (1 + k))
    (card_column ▸ sixteen.trans (Nat.le_self_pow (by omega) _)) (by omega) (by omega)
    (by rw [Fintype.card_fun, card_column, Fintype.card_fin, ← pow_mul (2 ^ b), words]; ring)
  refine (cosine.enlarge (column_le_group τ _) le_rfl (group_le τ) cosine.right_le).mono (Real.sqrt_le_sqrt ?_)
  rw [card_column, size]
  push_cast
  exact (etaSq_anti (by nlinarith) (by linarith) (by linarith) (pow_le_pow_right₀ (by linarith) ha) le_rfl
    (pow_le_pow_right₀ one_le_two more)).trans (etaSq_two_words large)

/-- Lemma 9.3 for two or more columns. -/
theorem cosLE_groups (size : card W = 2 ^ b) (hb : 4 ≤ b) (hm : 2 ≤ m) (ha : 2 ≤ a) {σ : Perm (Fin m × Fin a)}
    (connected : Connected σ) {c : ℝ} (hc : (2 + a % 2 : ℕ) * (√(card W))⁻¹ ≤ c) (le_one : c ≤ 1) :
    CosLE (alternatingGroup (Fin m → Fin a → W)) (group W 1) (group W σ) (c + (1 - c) * √(3 / (2 * card W)) ^ 2) := by
  have sixteen : 16 ≤ card W := size ▸ Nat.pow_le_pow_right two_pos hb
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  have : Nonempty (Fin m × Fin a) := ⟨⟨0, by omega⟩, 0, by omega⟩
  have large : 8 ≤ card (Fin a → W) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact (by omega : 8 ≤ card W).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨visits⟩ := (graph_regular σ).nonempty_visits ((graph_regular σ).bridgeless (graph_linked connected))
  obtain ⟨o⟩ := visits.bridgeless.nonempty_orientation
  have tour := (visits.cosLE_steps o (positions (W := W))).mono hc
  have input := steps_le_group large visits o true
  have output := steps_le_group large visits o false
  rw [show division σ true = 1 from rfl] at input
  rw [show division σ false = σ from rfl] at output
  exact tour.climb le_one input output
    (cosLE_group_affineGroup size hb hm ha 1) (cosLE_group_affineGroup size hb hm ha σ)

end Columns

open Columns in
/-- **Lemma 9.3.** The cosine `ν` between the input columns and the output columns satisfies
`1 - ν ≥ (1 - d / √q) (1 - 3 / 2q)`, where `d` is 2 if a column has an even number of words, and 3 otherwise. -/
theorem cosLE_columns [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W] {b : ℕ} (size : card W = 2 ^ b)
    (hb : 4 ≤ b) (hm : 1 ≤ m) (ha : 2 ≤ a) {σ : Perm (Fin m × Fin a)} (connected : Connected σ) :
    CosLE (alternatingGroup (Fin m → Fin a → W)) (each (Fin m) (alternatingGroup (Fin a → W)))
      (after (moveWords σ)⁻¹ (each (Fin m) (alternatingGroup (Fin a → W))))
      (1 - (1 - (2 + a % 2 : ℕ) / √(card W)) * (1 - 3 / (2 * card W))) := by
  have sixteen : 16 ≤ card W := size ▸ Nat.pow_le_pow_right two_pos hb
  have sixteen : (16 : ℝ) ≤ card W := by exact_mod_cast sixteen
  have four : 4 ≤ √(card W) := Real.le_sqrt_of_sq_le (by linarith)
  have few : ((2 + a % 2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : 2 + a % 2 ≤ 4)
  have le_one : (2 + a % 2 : ℕ) / √(card W) ≤ 1 := (div_le_one (by linarith)).2 (few.trans four)
  obtain rfl | hm : m = 1 ∨ 2 ≤ m := by omega
  · -- One column is the whole state, and then the cosine is zero.
    have nonneg : 0 ≤ (2 + a % 2 : ℕ) / √(card W) := by positivity
    have small := mul_nonneg (sub_nonneg.2 le_one) (by positivity : (0 : ℝ) ≤ 3 / (2 * card W))
    refine ⟨each_le_alternatingGroup, group_le σ, by linarith, fun ρ f g fixed _ zero => ?_⟩
    rw [(fixed.mono alternatingGroup_le_each).avg_eq] at zero
    simp [zero]
  · have cosine := cosLE_groups size hb hm ha connected (div_eq_mul_inv _ _).ge le_one
    rw [group_one, Real.sq_sqrt (by positivity)] at cosine
    exact cosine.mono (le_of_eq (by ring))

end AESIndependence
