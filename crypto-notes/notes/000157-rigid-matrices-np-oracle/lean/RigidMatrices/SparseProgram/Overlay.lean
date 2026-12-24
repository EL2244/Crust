import RigidMatrices.SparseProgram.Agreement
import RigidMatrices.SparseProgram.ErasureCode
import RigidMatrices.SparseProgram.Iteration

/-!
# Storing many sparse matrices in fewer

Suppose that in `|Q|` matrices every nonzero entry lies where the row and the column agree in digit `i`. Shifting this
digit of the column by a different amount in each matrix makes their supports disjoint, so one matrix holds them all.

In a matrix of large agreement, the digits that agree depend on the entry. The erasure code stores each entry under
those digits. This is the step "one stage" of the paper's lemma.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset Matrix

variable {K Λ n Q R : Type} [Fintype n] [DecidableEq n] [DecidableEq Q] [CommRing R] {a d j j' m τ τ' size depth : ℕ}

/-- The operations of our programs permute and scale the rows and columns, in the same way throughout a family. -/
def rearrangements : Set ((Λ → Matrix n n R) → Λ → Matrix n n R) :=
  {f | ∃ M M' : Matrix n n R, Sparse 1 M ∧ Sparse 1 M' ∧ ∀ G ℓ, f G ℓ = M * G ℓ * M'}

theorem id_mem_rearrangements : id ∈ rearrangements (Λ := Λ) (n := n) (R := R) :=
  ⟨1, 1, .diagonal _, .diagonal _, by simp⟩

theorem mem_rearrangements (α β : n → R) (π : Equiv.Perm n) :
    (fun (G : Λ → Matrix n n R) ℓ => of fun u v => α u * G ℓ u (π v) * β v) ∈ rearrangements := by
  refine ⟨diagonal α, of fun w v => if w = π v then β v else 0, .diagonal α, ⟨fun w => ?_, fun v => ?_⟩, fun G ℓ => ?_⟩
  · exact ⟨{π.symm w}, by simp, fun v out => ite_eq_right fun h => out (by simp [h])⟩
  · exact ⟨{π v}, by simp, fun w out => ite_eq_right (by simpa using out)⟩
  · ext u v
    rw [Matrix.mul_apply]
    simp

theorem scalings_subset [Field K] [Algebra K R] : scalings K (Λ → Matrix n n R) ⊆ rearrangements := by
  rintro _ ⟨c, rfl⟩
  exact ⟨c • 1, 1, (Sparse.diagonal _).smul c, .diagonal _, by simp⟩

/-- The families with at most `τ` nonzero entries in each row. -/
def rowSparse (τ : ℕ) : Set (Λ → Matrix n n R) := {G | ∀ ℓ, RowSparse τ (G ℓ)}

omit [Fintype n] [DecidableEq n] in
theorem rowSparse_mono (le : τ ≤ τ') : (rowSparse τ : Set (Λ → Matrix n n R)) ⊆ rowSparse τ' :=
  fun _ h ℓ => (h ℓ).mono le

/-- Those that also have agreement at least `j`. -/
def agreeing (row column : n → Fin d → Q) (j τ : ℕ) : Set (Λ → Matrix n n R) :=
  {G | G ∈ rowSparse τ ∧ ∀ ℓ, HasAgreement row column j (G ℓ)}

/-- The erasure code computes `m` families from `d a` families, each of which agrees throughout in one digit. -/
theorem split_by_digits [Field K] [Algebra K R] {row column : n → Fin d → Q} {E : Matrix (Fin m) (Fin d × Fin a) K}
    (circuit : HasCircuit E size depth) (tolerates : ToleratesErasures E j) (le : j ≤ j')
    (G : Fin m → Λ → Matrix n n R) (agree : ∀ w, G w ∈ agreeing row column j' τ) :
    ∃ Y : Fin d × Fin a → Λ → Matrix n n R, (∀ p, Y p ∈ agreeing row column j' (m * τ)) ∧
      (∀ p ℓ u v, Y p ℓ u v ≠ 0 → row u p.1 = column v p.1) ∧
      Computes rearrangements (rowSparse (m * τ)) (Set.range Y) (Set.range G) size depth := by
  classical
  -- Everything stays within the union of the supports.
  let U : Submodule K (Λ → Matrix n n R) :=
    { carrier := {Y | ∀ ℓ u v, (∀ w, G w ℓ u v = 0) → Y ℓ u v = 0}
      zero_mem' := fun _ _ _ _ => rfl
      add_mem' := fun h h' ℓ u v zero => by simp [h ℓ u v zero, h' ℓ u v zero]
      smul_mem' := fun c _ h ℓ u v zero => by simp [h ℓ u v zero] }
  have low {ℓ u v} (h : ¬ j' ≤ #{i | row u i = column v i}) (w) : G w ℓ u v = 0 :=
    not_not.1 fun entry => h ((agree w).2 ℓ u v entry)
  have regular {Y} (mem : Y ∈ U) : Y ∈ agreeing row column j' (m * τ) := by
    refine ⟨fun ℓ u => ?_, fun ℓ u v entry => not_not.1 fun h => entry (mem ℓ u v (low h))⟩
    choose support card zero using fun w => (agree w).1 ℓ u
    exact ⟨univ.biUnion support, (card_biUnion_le_card_mul _ _ τ fun w _ => card w).trans_eq (by simp),
      fun v out => mem ℓ u v fun w => zero w v fun h => out (mem_biUnion.2 ⟨w, mem_univ w, h⟩)⟩
  have solve (I : Finset (Fin d)) :
      ∃ D : Matrix (Fin d × Fin a) (Fin m) K, (j ≤ #I → E * D = 1) ∧ ∀ p w, p.1 ∉ I → D p w = 0 :=
    if h : j ≤ #I then (tolerates I h).imp fun _ h => ⟨fun _ => h.1, h.2⟩ else ⟨0, (absurd · h), fun _ _ _ => rfl⟩
  choose D inverse outside using solve
  let Y (p : Fin d × Fin a) (ℓ : Λ) : Matrix n n R := of fun u v => ∑ w, D {i | row u i = column v i} p w • G w ℓ u v
  have mem (p) : Y p ∈ U := fun ℓ u v zero => by simp [Y, zero]
  refine ⟨Y, fun p => regular (mem p), fun p ℓ u v entry => not_not.1 fun h => entry ?_,
    (circuit U Y mem).relax scalings_subset (fun _ h => (regular h).1) subset_rfl
      (Set.range_subset_iff.2 fun w => ⟨w, ?_⟩)⟩
  · simp only [Y, of_apply, outside {i | row u i = column v i} p _ (by simpa using h), zero_smul, sum_const_zero]
  ext ℓ u v
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, Y, of_apply]
  by_cases high : j' ≤ #{i | row u i = column v i}
  · simp only [smul_sum, ← mul_smul]
    rw [sum_comm]
    simp only [← sum_smul, ← Matrix.mul_apply, inverse _ (le.trans high)]
    simp [Matrix.one_apply, ite_smul]
  · simp [low high]

variable [AddCommGroup Q] (L : Columns n d Q) {row : n → Fin d → Q} {i : Fin d} {Y : Q → Λ → Matrix n n R}

variable (row i Y) in
/-- The families `Y ξ` laid over each other, with `ξ` added to digit `i` of their columns. -/
def overlay (ℓ : Λ) : Matrix n n R :=
  of fun u v => Y (L.label v i - row u i) ℓ u ((L.shift (Pi.single i (L.label v i - row u i))).symm v)

variable [Fintype Q]

omit [Fintype n] in
/-- The overlay has lost at most one agreeing digit. -/
theorem overlay_agreeing (agree : ∀ ξ, Y ξ ∈ agreeing row L.label (j + 1) τ) :
    overlay L row i Y ∈ agreeing row L.label j (Fintype.card Q * τ) := by
  refine ⟨fun ℓ u => ?_, fun ℓ u v entry => Nat.le_of_succ_le_succ (((agree _).2 ℓ u _ entry).trans ?_)⟩
  · choose support card zero using fun ξ => (agree ξ).1 ℓ u
    refine ⟨univ.biUnion fun ξ => (support ξ).image (L.shift (Pi.single i ξ)),
      card_biUnion_le_card_mul _ _ τ fun ξ _ => card_image_le.trans (card ξ), fun v out => zero _ _ fun h => ?_⟩
    exact out (mem_biUnion.2 ⟨_, mem_univ _, mem_image.2 ⟨_, h, Equiv.apply_symm_apply ..⟩⟩)
  · refine (card_le_card fun i' hi' => ?_).trans (card_insert_le i _)
    generalize L.label v i - row u i = ξ at hi'
    obtain ⟨v, rfl⟩ := (L.shift (Pi.single i ξ)).surjective v
    by_cases same : i' = i
    · simp [same]
    · simpa [L.label_shift, same] using hi'

/-- `|Q|` families that agree in digit `i` are computed from their overlay. -/
theorem computes_of_overlay (sparse : ∀ ξ, Y ξ ∈ rowSparse τ)
    (digit : ∀ ξ ℓ u v, Y ξ ℓ u v ≠ 0 → row u i = L.label v i) :
    Computes rearrangements (rowSparse τ) {overlay L row i Y} (Set.range Y)
      (Fintype.card Q * (2 * Fintype.card Q - 1)) (Fintype.card Q + 1) := by
  refine .range fun ξ => ?_
  -- Shift back, cut out the positions where both digits are `η`, and add over `η`.
  let cut (η : Q) (G : Λ → Matrix n n R) (ℓ : Λ) : Matrix n n R := of fun u v =>
    (if row u i = η then 1 else 0) * G ℓ u (L.shift (Pi.single i ξ) v) * if L.label v i = η then 1 else 0
  have partial_sum (I : Finset Q) (ℓ u v) :
      (∑ η ∈ I, cut η (overlay L row i Y)) ℓ u v = if row u i ∈ I then Y ξ ℓ u v else 0 := by
    rw [Finset.sum_apply, Matrix.sum_apply, ← sum_ite_eq I (row u i) fun _ => Y ξ ℓ u v]
    refine sum_congr rfl fun η _ => ?_
    by_cases hu : row u i = η
    · by_cases hv : L.label v i = η
      · simp [cut, overlay, L.label_shift, hu, hv]
      · simp [cut, hv, not_not.1 fun entry => hv ((digit ξ ℓ u v entry).symm.trans hu)]
    · simp [cut, hu]
  have total : ∑ η, cut η (overlay L row i Y) = Y ξ := by
    ext ℓ u v
    rw [partial_sum, ite_eq_left (mem_univ _)]
  rw [← total]
  refine Computes.sum (A := {overlay L row i Y}) (U := rowSparse τ) id_mem_rearrangements (f := cut)
    (x := fun _ => overlay L row i Y) (fun η => mem_rearrangements ..) (fun _ => rfl) (fun I ℓ => ?_) _ univ
    Nat.lt_two_pow_self.le
  exact (sparse ξ ℓ).of_support fun u v zero => by rw [partial_sum, zero, ite_self]

/-- **One batch.** Any `|Q| m` families of large agreement are computed from `d a`, which agree in one digit fewer. -/
theorem shrinks_batch [Field K] [Algebra K R] {E : Matrix (Fin m) (Fin d × Fin a) K} (circuit : HasCircuit E size depth)
    (tolerates : ToleratesErasures E j) (le : j ≤ j' + 1) (allowed : m * τ ≤ τ') :
    Shrinks (V := Λ → Matrix n n R) rearrangements (rowSparse τ') (agreeing row L.label (j' + 1) τ) (Fintype.card Q * m)
      (agreeing row L.label j' (Fintype.card Q * (m * τ))) (d * a)
      (d * a * (Fintype.card Q * (2 * Fintype.card Q - 1)) + Fintype.card Q * size) (Fintype.card Q + 1 + depth) := by
  classical
  intro outputs card agree
  -- Arrange the families in `|Q|` rows of `m`, filling up with zeros.
  obtain ⟨place, distinct⟩ :=
    Function.Embedding.nonempty_of_card_le (α := outputs) (β := Q × Fin m) (by simpa using card)
  let G : Q × Fin m → Λ → Matrix n n R := Function.extend place Subtype.val 0
  have regular (p) : G p ∈ agreeing row L.label (j' + 1) τ := by
    by_cases used : ∃ x, place x = p
    · obtain ⟨x, rfl⟩ := used
      simpa only [G, distinct.extend_apply] using agree _ x.2
    · simp only [G, Function.extend_apply' _ _ _ used]
      exact ⟨fun _ => .zero, fun _ _ _ h => absurd rfl h⟩
  choose Y agreeY digit encoded using fun ξ =>
    split_by_digits circuit tolerates le (fun w => G (ξ, w)) fun w => regular _
  let Z (p : Fin d × Fin a) := overlay L row p.1 (Y · p)
  have agreeZ (p) := overlay_agreeing L (i := Prod.fst p) (agreeY · p)
  have overlaid (p) := computes_of_overlay L (fun ξ => (agreeY ξ p).1) (digit · p)
  refine ⟨univ.image Z, card_image_le.trans (by simp), forall_mem_image.2 fun p _ => agreeZ p, ?_⟩
  have first := Computes.parallel (A := (univ.image Z : Finset _)) (B := {x | ∃ ξ p, Y ξ p = x})
    (fun p => (overlaid p).relax subset_rfl (rowSparse_mono allowed)
      (Set.singleton_subset_iff.2 (mem_coe.2 (mem_image_of_mem Z (mem_univ p)))) subset_rfl)
    fun _ ⟨ξ, p, h⟩ => ⟨p, ξ, h⟩
  have second := Computes.parallel (A := {x | ∃ ξ p, Y ξ p = x}) (B := outputs)
    (fun ξ => (encoded ξ).relax subset_rfl (rowSparse_mono allowed) (fun _ h => ⟨ξ, h⟩) subset_rfl)
    fun x hx => ⟨(place ⟨x, hx⟩).1, (place ⟨x, hx⟩).2, distinct.extend_apply ..⟩
  exact (first.trans second).mono (by simp) le_rfl

end RigidMatrices.SparseProgram
