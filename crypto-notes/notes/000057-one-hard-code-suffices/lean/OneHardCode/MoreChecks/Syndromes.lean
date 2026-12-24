import OneHardCode.MoreChecks.Tensors
import OneHardCode.Objects.Code

/-!
# The given code makes a tensor sparse

The `d` factors of a tensor are uniform, so they may be replaced by `d` pieces of one syndrome. The tensor is then a public
linear function of the monomials of degree at most `d` in the error. There are hardly more of these monomials than the tensor
has entries, and very few of them are 1. Apart from MinRank, this is the only use of the given code in Steps 3 and 4.
-/

noncomputable section
namespace OneHardCode
open Complexity Cryptography Matrix Fintype Function

variable {Y R Γ B Q κ : Type} [Fintype Y] [Fintype R] [Fintype Γ] [Fintype B] [Fintype Q] [Fintype κ]
  {ε : ℝ} {d n r w h N : ℕ}

namespace Tensors

/-- The product of at most `d` variables, as a monomial. -/
def monomial (f : Fin d → Option (Fin n)) : Small (Fin n) d :=
  ⟨Finset.univ.biUnion fun j => (f j).toFinset,
    (Finset.card_biUnion_le_card_mul _ _ 1 fun j _ => by cases f j <;> simp).trans (by simp)⟩

theorem value_monomial (f : Fin d → Option (Fin n)) (e : Str n) :
    tensorOf d (Fin n) (fun _ => e) f = monomialsOf _ d e (monomial f) := by
  simp only [tensorOf, monomialsOf, monomial]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert j S new ih =>
    rw [Finset.prod_insert new, Finset.biUnion_insert, F2.prod_union, ih]
    cases f j <;> simp

/-- Few monomials of a sparse vector are 1. -/
theorem sparse_monomials (few : ∀ A : Finset (Fin n), A.card ≤ w → card (Small A d) ≤ h) {e : Str n} (sparse : hammingNorm e ≤ w)
    {T : Matrix B Q F2} (clean : ZeroOrActive T) : BlockSparse h fun S => monomialsOf _ d e S • T := by
  let A : Finset (Fin n) := Finset.univ.filter (e · ≠ 0)
  refine ⟨fun S => ?_, Finset.univ.image fun S : Small A d => ⟨S.1.map (.subtype _), (Finset.card_map _).trans_le S.2⟩,
    Finset.card_image_le.trans (few A sparse), fun S => not_imp_comm.1 fun ne => ?_⟩
  · rcases F2.eq_zero_or_one (monomialsOf _ d e S) with h | h <;> simp only [h, zero_smul, one_smul]
    exacts [.inl rfl, clean]
  · have inside (x) (hx : x ∈ S.1) : x ∈ A :=
      Finset.mem_filter.2 ⟨by simp, fun zero => ne (by simp [monomialsOf, Finset.prod_eq_zero hx zero])⟩
    exact Finset.mem_image.2 ⟨⟨S.1.subtype (· ∈ A), by grw [Finset.card_subtype, Finset.card_filter_le, S.2]⟩, by simp,
      Subtype.ext (Finset.subtype_map_of_mem inside)⟩

variable (row : Fin d × κ → Fin r)

/-- The `d` pieces of a syndrome. -/
def pieces (s : Str r) (j : Fin d) (y : κ) : F2 := s (row (j, y))

/-- The rows of `G` for piece `j`, bordered so that they take `(1, e)` to `(1, piece)`. -/
def bordered (G : Fin n → Str r) (j : Fin d) (o : Option κ) (c : Option (Fin n)) : F2 :=
  o.elim (c.elim 1 fun _ => 0) fun y => c.elim 0 fun c => G c (row (j, y))

/-- The Kronecker product of these `d` matrices. -/
def table (G : Fin n → Str r) (f : Fin d → Option (Fin n)) (x : Fin d → Option κ) : F2 := ∏ j, bordered row G j (x j) (f j)

/-- The structured matrix: the uniform matrix `Λ` times the table, with one block for each monomial. -/
def blocks (Λ : Γ × (Fin d → Option κ) → Matrix R B F2) (table : (Fin d → Option (Fin n)) → (Fin d → Option κ) → F2)
    (z : Γ × Small (Fin n) d) : Matrix R B F2 :=
  ∑ f with monomial f = z.2, codeword (fun x => Λ (z.1, x)) (table f)

/-- The tensor of the pieces of `G e` is a linear function of the tensor power of `e`. -/
theorem tensor_pieces (G : Fin n → Str r) (e : Str n) (x) :
    tensorOf d κ (pieces row (codeword G e)) x = ∑ f, tensorOf d (Fin n) (fun _ => e) f * table row G f x := by
  simp only [tensorOf, table, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j (c : Option (Fin n)) => c.elim 1 e * bordered row G j (x j) c]
  exact Finset.prod_congr rfl fun j _ => by cases x j <;> simp [bordered, pieces, codeword_def, Finset.sum_apply]

/-- The old error: in each group a block, times the tensor of the pieces of a string. -/
def tensorError (s : Γ → Str r) (T : Γ → Matrix B Q F2) (x : Γ × (Fin d → Option κ)) : Matrix B Q F2 :=
  tensorOf d κ (pieces row (s x.1)) x.2 • T x.1

/-- The new error: in each group a block, times the monomials of an error of the given code. -/
def monomialError (d : ℕ) (e : Γ → Str n) (T : Γ → Matrix B Q F2) (z : Γ × Small (Fin n) d) : Matrix B Q F2 :=
  monomialsOf _ d (e z.1) z.2 • T z.1

/-- So the syndrome of the tensors is a syndrome of the structured matrix. -/
theorem dot_blocks (G : Fin n → Str r) (Λ : Γ × (Fin d → Option κ) → Matrix R B F2) (T : Γ → Matrix B Q F2) (e : Γ → Str n) :
    dot Λ (tensorError row (fun i => codeword G (e i)) T) = dot (blocks Λ (table row G)) (monomialError d e T) := by
  unfold tensorError monomialError
  rw [dot, dot, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [tensor_pieces, Finset.sum_smul, Matrix.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_fiberwise _ monomial]
  simp only [blocks, codeword_def, Matrix.sum_mul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun x _ => ?_
  rw [value_monomial, (Finset.mem_filter.1 hf).2, mul_comm, mul_smul, Matrix.mul_smul]

/-- A small circuit computes the table from the code, the monomials from errors, and the tensors from syndromes. -/
theorem ands_tensors (hΓ : card Γ ≤ N) (hd : d ≤ N) (hκ : card κ ≤ n) (hn : (n + 1) ^ d ≤ N) (hS : card (Small (Fin n) d) ≤ N) :
    Ands (fun p : (Fin n → Str r) × (Γ → Str n) × (Γ → Str r) =>
      (table row p.1, fun i => monomialsOf _ d (p.2.1 i), fun i => tensorOf d κ (pieces row (p.2.2 i)))) (3 * N ^ 3) := by
  refine (Ands.pair (.pi fun f => .pi fun x => .prod (n := 0) _ fun j => .of_affine ?_)
    (.pair (.pi fun i => .pi fun S => .mono (m := d) (.prod (n := 0) _ fun j => .of_affine ?_) (by simpa using S.2))
      (.pi fun i => .pi fun x => .prod (n := 0) _ fun j => .of_affine ?_))).mono ?_
  · cases x j <;> cases f j <;> simp only [bordered, Option.elim] <;> affine
  · affine
  · cases x j <;> simp only [pieces, Option.elim] <;> affine
  · have : (card κ + 1) ^ d ≤ N := le_trans (by gcongr) hn
    simp only [card_fun, card_option, card_fin, Finset.card_univ]
    calc _ ≤ N * (N * (N * (0 + 1))) + (N * (N * N) + N * (N * (N * (0 + 1)))) := by gcongr
      _ = _ := by ring

variable (Λ : Γ × (Fin d → Option κ) → Matrix R B F2) (T : Y → Γ → Matrix B Q F2)

/-- The structured matrix with its list of errors. Each takes one error of the given code for each group. -/
def withErrors (p : (Fin n → Str r) × (Y × Γ → Str n)) :=
  (blocks Λ (table row p.1), fun y => monomialError d (fun i => p.2 (y, i)) (T y))

/-- The reduction, applied to what an attacker sees of the given code. -/
def reduction (opened : Y → Bool) (x : (Fin n → Str r) × (Y × Γ → Str n) × (Y × Γ → Str r)) :=
  (blocks Λ (table row x.1), fun y => if opened y then monomialError d (fun i => x.2.1 (y, i)) (T y) else 0,
    fun y => dot Λ (tensorError row (fun i => x.2.2 (y, i)) (T y)))

theorem reduction_opening (opened : Y → Bool) (p : (Fin n → Str r) × (Y × Γ → Str n)) (U : Y × Γ → Str r) :
    reduction row Λ T opened (opening codeword (fun x => opened x.1) p U) =
      opening dot opened (withErrors row Λ T p) fun y => dot Λ (tensorError row (fun i => U (y, i)) (T y)) := by
  refine congrArg (Prod.mk _) (Prod.ext (funext fun y => ?_) (funext fun y => ?_)) <;>
    by_cases open' : opened y <;> simp only [opening, withErrors, open', ite_true, ite_false, Bool.false_eq_true, dot_blocks]

end Tensors

open Tensors

/-- With uniform strings in place of the syndromes of the given code, many syndromes of tensors look uniform. -/
theorem HardSums.many_syndromes (hard : HardSums R Γ B Q (tensorOf d κ) ε) (row : Fin d × κ ↪ Fin r) (Y : Type) [Fintype Y] :
    ∃ τ : Law (Γ → Matrix B Q F2), (∀ T ∈ τ.support, ∀ i, ZeroOrActive (T i)) ∧
      Pseudorandom (card Y * ε) ((unif (Γ × (Fin d → Option κ) → Matrix R B F2)).prod ((τ.prod (unif (Γ → Str r))).iid Y))
        (fun p => p.1) fun p y => dot p.1 (tensorError row (p.2 y).2 (p.2 y).1) := by
  obtain ⟨τ, clean, hard⟩ := hard.uniform_points
  have uniform : (law fun (U : Γ → Str r) i => pieces row (U i)) = unif _ :=
    law_onto (fun s => ⟨fun i => extend row (uncurry (s i)) 0, by
      funext i j y; exact row.injective.extend_apply (uncurry (s i)) 0 (j, y)⟩) (by unfold pieces; affine)
  refine ⟨τ, clean, .iid (σ := fun Λ => Λ) (Y := fun Λ (c : (Γ → Matrix B Q F2) × _) => dot Λ (tensorError row c.2 c.1))
    (Near.congr hard ?_ (by reorder)) Y (by affine [add_dot])⟩
  unfold law
  rw [← uniform]
  reorder

/-- **A sparse error from short syndromes** (Lemma 17.6). -/
theorem HardSums.structured (hard : HardSums R Γ B Q (tensorOf d κ) ε) (code : HardCode n r w ε) (rows : d * card κ ≤ r)
    (few : ∀ A : Finset (Fin n), A.card ≤ w → card (Small A d) ≤ h) (hε : 0 ≤ ε) (hY : card Y ≤ N) (hΓ : card (Y × Γ) ≤ N)
    (hd : d ≤ N) (hκ : card κ ≤ n) (hn : (n + 1) ^ d ≤ N) (hS : card (Small (Fin n) d) ≤ N) :
    StructuredDecoding Y R (Γ × Small (Fin n) d) B Q (card Γ * h) ((3 * N ^ 3 + 1) * (N ^ 3 * ε) + N * ε) := by
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d × κ) (β := Fin r) (by simpa using rows)
  obtain ⟨τ, clean, many⟩ := hard.many_syndromes row Y
  obtain ⟨μ, sparse, code⟩ := code (Y × Γ)
  refine ⟨(μ.prod ((unif _).prod (τ.iid Y))).map fun x => withErrors row x.2.1 x.2.2 x.1, fun _ drawn y => ?_, fun opened => ?_⟩
  · rw [Law.mem_support_map] at drawn
    obtain ⟨x, hx, rfl⟩ := drawn
    simp only [Law.mem_support_prod, Law.mem_support_pi] at hx
    exact BlockSparse.of_groups fun i => sparse_monomials few (sparse _ hx.1 (y, i)) (clean _ (hx.2.2 y) i)
  -- First the unopened syndromes of the given code become uniform, and then the syndromes of their tensors do.
  have circuit (Λ : Γ × (Fin d → Option κ) → Matrix R B F2) (T : Y → Γ → Matrix B Q F2) : Ands (reduction row Λ T opened) _ :=
    (ands_tensors row hΓ hd hκ hn hS).post (fun x => (blocks Λ x.1,
      fun y => if opened y then fun z : Γ × Small (Fin n) d => x.2.1 (y, z.1) z.2 • T y z.1 else 0,
      fun y => ∑ z, Λ z * (x.2.2 (y, z.1) z.2 • T y z.1))) (by unfold blocks; affine)
  have first := Near.bind ((unif _).prod (τ.iid Y)) fun c _ =>
    ((code fun x => opened x.1).mono (ε' := N ^ 3 * ε) (by gcongr)).map_ands (circuit c.1 c.2)
  have second := Near.bind μ fun p _ => (many.mono (ε' := N * ε) (by gcongr)).opening
    (value := fun Λ (c : (Γ → Matrix B Q F2) × _) => dot Λ (tensorError row c.2 c.1)) dot opened (blocks · (table row p.1))
    (fun _ y c => monomialError d (fun i => p.2 (y, i)) c.1) fun c => .affine _ (by unfold blocks; affine [add_dot])
  refine (Near.trans (first.congr ?_ ?_) (second.congr rfl (by rw [Law.iid, Law.pi_prod]; reorder))).mono (by simp)
  · reorder using exact (reduction_opening ..).trans (congrArg _ (funext fun y => dot_blocks ..))
  · rw [Law.iid.eq_def (τ.prod _), Law.pi_prod, ← unif_pi,
      ← law_onto (f := fun (U : Y × Γ → Str r) y i => U (y, i)) fun U => ⟨uncurry U, rfl⟩]
    reorder using exact reduction_opening ..

end OneHardCode
