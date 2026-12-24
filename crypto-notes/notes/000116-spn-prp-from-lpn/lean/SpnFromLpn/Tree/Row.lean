import SpnFromLpn.Tree.Columns
import SpnFromLpn.Tree.Grid

/-!
# A row of the table is the weak PRF

With ideal streams, a block of the table is a product of shuffles and inner products. The key of its row lists the shuffles
of the left deck. The secret `σ` is planted by cutting that deck in the `i`th step of each inner product if `σ i = 1`. This
negates the bit of the left stream, and leaves the key uniform. (This replaces Steps 4 to 6 of the proof of Lemma 8.9.)
-/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography Matrix

/-- The block `γ`, consulted after the shuffle `α` of the left deck. -/
def turn (α : Shuffle) (γ : Shuffles) : Shuffles := fun p => γ (α.val p.1, p.2)

@[simp] theorem turn_turn_inv (α : Shuffle) (γ : Shuffles) : turn α (turn α⁻¹ γ) = γ :=
  funext fun p => congrArg (fun u => γ (u, p.2)) (α.val.symm_apply_apply p.1)

@[simp] theorem turn_inv_turn (α : Shuffle) (γ : Shuffles) : turn α⁻¹ (turn α γ) = γ := turn_turn_inv α⁻¹ γ

/-- The cut by an inner product of the two streams. -/
def innerCut {N : ℕ} (α : Fin N → Shuffle) (B : Fin N → EvenFn × EvenFn) : Shuffles :=
  (List.ofFn fun i => turn (α i) (term (B i))).prod

/-- The block of the table in the row with the key `α` and the column with the input `β`. -/
def entry (m N : ℕ) (α : Fin m → Shuffle × (Fin N → Shuffle)) (β : Fin m → Shuffles × (Fin N → EvenFn × EvenFn)) :
    Shuffles :=
  (List.ofFn fun j => turn (α j).1 (β j).1 * innerCut (α j).2 (β j).2).prod

theorem innerCut_apply {N : ℕ} (α : Fin N → Shuffle) (B : Fin N → EvenFn × EvenFn) (p : Str 4 × Str 4) :
    innerCut α B p = cutIf (∑ i, ((α i).val p.1 0 * valueAt p.2 (B i).1 + valueAt p.2 (B i).2)) := by
  induction N with
  | zero => simp [innerCut]
  | succ N ih => rw [innerCut, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, cutIf_add, ← ih]; rfl

/-- Negating the left stream by `σ` adds a cut by parities of `σ`. -/
theorem innerCut_negate {N : ℕ} (σ : Str N) (α : Fin N → Shuffle) (X : Matrix Fifteen (Fin N) F2) (rest : Fin N → EvenFn) :
    innerCut (fun i => cutIf (σ i) * α i) (fun i => (fun d => X d i, rest i)) =
      innerCut α (fun i => (fun d => X d i, rest i)) * cuts (X *ᵥ σ) := by
  have columns : X *ᵥ σ = ∑ i, σ i • fun d => X d i := by
    funext d
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have negated (i u) : (cutIf (σ i) * α i).val u 0 = (α i).val u 0 + σ i := cutIf_apply _ _ 0
  funext p
  rw [Pi.mul_apply, innerCut_apply, innerCut_apply, cuts, ← cutIf_add, columns, map_sum, ← Finset.sum_add_distrib]
  refine congrArg cutIf (Finset.sum_congr rfl fun i _ => ?_)
  rw [negated, map_smul, smul_eq_mul]
  ring

/-! ## Circuits, from tables of constant size -/

theorem exists_table_size (X Y : Type) [Bits X] [Faithful X] [Finite X] [Bits Y] : ∃ c, ∀ f : X → Y, HasCirc f c :=
  have := Fintype.ofFinite X
  ⟨_, HasCirc.table⟩

theorem hasCirc_prod {X M : Type} [Bits X] [Bits M] [Monoid M] {c s n : ℕ} (mul : HasCirc (fun p : M × M => p.1 * p.2) c)
    {f : Fin n → X → M} (h : ∀ i, HasCirc (f i) s) : HasCirc (fun x => (List.ofFn fun i => f i x).prod) (n * (s + c)) := by
  induction n with
  | zero => simpa using (IsProj.const (1 : M)).hasCirc
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (HasCirc.comp₂ (φ := (· * ·)) mul (h 0) (ih fun i => h i.succ)).mono (le_of_eq (by ring))

/-- Any function of one block and one inner product has a circuit of linear size. -/
theorem exists_hasCirc_innerCut : ∃ c, ∀ {N : ℕ} (α : Fin N → Shuffle) (φ : Shuffles → Shuffles → Shuffles),
    HasCirc (fun β : Shuffles × (Fin N → EvenFn × EvenFn) => φ β.1 (innerCut α β.2)) (c * (N + 1)) := by
  obtain ⟨a, blocks⟩ := exists_table_size (Shuffles × Shuffles) Shuffles
  obtain ⟨b, terms⟩ := exists_table_size (EvenFn × EvenFn) Shuffles
  refine ⟨a + b, fun {N} α φ => ?_⟩
  have inner : HasCirc (innerCut α) (N * (b + a)) :=
    hasCirc_prod (blocks _) fun i => (terms fun B => turn (α i) (term B)).comp_proj (IsProj.apply i)
  exact (HasCirc.comp₂ (blocks fun p => φ p.1 p.2) (IsProj.id.fst.hasCirc (s := 0)) (inner.comp_proj IsProj.id.snd)).mono
    (by nlinarith)

/-- **The entries of a row are values of the weak PRF.** -/
theorem entry_weaklyPseudorandom : ∃ C, ∀ {m N q S : ℕ} {ε : ℝ},
    WeaklyPseudorandom (shuffleAndCut cuts N m) q (S + q * (m * (C * (N + 1)))) ε →
      WeaklyPseudorandom (entry m N) q S ε := by
  obtain ⟨C, circuit⟩ := exists_hasCirc_innerCut
  refine ⟨C, fun {m N q S ε} => ?_⟩
  let terms (rest : Fin N → EvenFn) (X : Matrix Fifteen (Fin N) F2) (i : Fin N) : EvenFn × EvenFn :=
    (fun d => X d i, rest i)
  -- The reduction knows the cut for `σ = 0`, and undoes it in the shuffle.
  refine weaklyPseudorandom_of_planted (J := Fin m → Fin N → EvenFn)
    (fun σ α j => ((α j).1, fun i => cutIf (σ i) * (α j).2 i))
    (fun α rest x j => (turn (α j).1⁻¹ ((x j).1 * (innerCut (α j).2 (terms (rest j) (x j).2))⁻¹), terms (rest j) (x j).2))
    (fun σ => ?_) (fun α => ?_) (fun α rest => ?_) fun σ α rest x => ?_
  · exact Function.bijective_iff_has_inverse.2 ⟨fun α j => ((α j).1, fun i => (cutIf (σ i))⁻¹ * (α j).2 i),
      fun α => by simp only [inv_mul_cancel_left], fun α => by simp only [mul_inv_cancel_left]⟩
  · refine Function.bijective_iff_has_inverse.2 ⟨fun β => (fun j i => ((β j).2 i).2,
      fun j => (turn (α j).1 (β j).1 * innerCut (α j).2 (β j).2, fun d i => ((β j).2 i).1 d)), fun p => ?_, fun β => ?_⟩
    · exact Prod.ext rfl (funext fun j => Prod.ext (by simp only [turn_turn_inv, inv_mul_cancel_right]) rfl)
    · exact funext fun j => Prod.ext ((congrArg _ (mul_inv_cancel_right _ _)).trans (turn_inv_turn _ _)) rfl
  · refine (HasCirc.pi_const (s := C * (N + 1) + 0) fun j => ?_).mono (by simp)
    have input := IsProj.apply (δ := fun _ : Fin m => Shuffles × Matrix Fifteen (Fin N) F2) j
    have free : IsProj (terms (rest j)) := .pi fun i =>
      .prodMk (.pi fun d => (IsProj.apply (δ := fun _ => F2) i).comp (IsProj.apply (δ := fun _ => Str N) d)) (.const _)
    exact ((circuit (α j).2 fun h v => turn (α j).1⁻¹ (h * v⁻¹)).comp_proj (input.fst.prodMk (free.comp input.snd))).prodMk
      (free.comp input.snd).hasCirc
  · simp only [entry, shuffleAndCut, terms, innerCut_negate, turn_turn_inv, mul_assoc, inv_mul_cancel_left]

/-- The table of a node with ideal streams looks uniform, if shuffling and cutting is a weak PRF. -/
theorem grid_entry_pseudorandom : ∃ C, ∀ {I : Type} [Finite I] {m N S : ℕ} {ε : ℝ},
    WeaklyPseudorandom (shuffleAndCut cuts N m) (Nat.card I) (S + C * (Nat.card I ^ 2 * (m * (N + 1)))) ε →
      grid I (entry m N) ≈[S, Nat.card I * ε] unif _ := by
  obtain ⟨a, blocks⟩ := exists_table_size (Shuffles × Shuffles) Shuffles
  obtain ⟨b, circuit⟩ := exists_hasCirc_innerCut
  obtain ⟨c, weak⟩ := entry_weaklyPseudorandom
  refine ⟨a + b + c, fun {I _ m N S ε} h => grid_pseudorandom (s := m * ((a + b) * (N + 1))) (fun α => ?_)
    (weak (Indist.mono h ?_ le_rfl))⟩
  · exact (hasCirc_prod (blocks _) fun j => (circuit (α j).2 fun h v => turn (α j).1 h * v).comp_proj (IsProj.apply j)).mono
      (Nat.mul_le_mul_left m (by nlinarith))
  · nlinarith [Nat.mul_le_mul_right (m * (c * (N + 1))) (Nat.le_mul_self (Nat.card I))]

end SpnFromLpn.Decks
