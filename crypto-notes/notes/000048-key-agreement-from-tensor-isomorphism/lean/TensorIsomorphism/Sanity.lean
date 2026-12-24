import TensorIsomorphism.Codes
import TensorIsomorphism.Sanity.Features
import TensorIsomorphism.Sanity.FewGates
import TensorIsomorphism.Sanity.Forms

/-!
# The definitions mean what they should

More tests are in `Sanity/Forms`, where the coefficients of a `Form` describe the usual matrices and quadratic forms,
and in `Sanity/Features`, where broken masks, ladders and protocols fail the definitions.
-/

noncomputable section
namespace TensorIsomorphism.Sanity
open Complexity Cryptography Filter Shared.Quantum

/-! ## The conclusions -/

/-- For classical eavesdroppers, the conclusion of Theorem 1.1 is the library's notion of key agreement. -/
theorem keyAgreement_classical (R : ℕ → ℕ) : KeyAgreement .classical R ↔ KeyAgreementIn R Polynomially := Iff.rfl

/-- For eavesdroppers of any kind it implies that notion. -/
theorem keyAgreement_implies_classical {𝒜 : Adversaries} {R : ℕ → ℕ} (h : KeyAgreement 𝒜 R) :
    KeyAgreementIn R Polynomially :=
  let ⟨a, b, m, P, efficient, few, secure⟩ := h
  ⟨a, b, m, P, efficient, few, secure.of_reduces (.linear ((monotonic_le _).and monotonic_cannotTell) (by monotonic)
    (polyBounded_of_pbound (.const 9)) (polyBounded_of_pbound (.const 2)) (polyBounded_of_pbound (.const 1))
    (.of_forall fun _ _ _ _ h => by simpa using ⟨h.1, Adversaries.CannotTell.indist h.2 le_rfl⟩))⟩

/-- The usual quantum adversaries are covered. -/
example : Adversaries := .quantum standardGates Set.subset_union_left .quantum

/-- Adversaries of every kind can do whatever Boolean circuits can. -/
theorem adversaries_include_circuits {X : Type} [Bits X] {𝒜 : Adversaries} {S : ℕ} {ε : ℝ} {μ ν : Law X}
    (h : μ ≈[𝒜, 9 * S + 2, ε] ν) : Indist S ε μ ν :=
  h.indist le_rfl

/-- Security bounds the probability that Eve guesses the key, which is how the paper measures her advantage. -/
theorem guess_le_of_secure {A B M : Type} [Bits M] {𝒜 : Adversaries} {P : Protocol A B M F2} {S : ℕ} {ε : ℝ}
    (secure : Secure 𝒜 P (S + 𝒜.cost 1 (2 * len ((Fin P.messages → M) × F2))) ε) {Eve : List M → Law F2}
    (small : 𝒜.Computes (fun messages : Fin P.messages → M => Eve (List.ofFn messages)) S) :
    success P Eve ≤ 1 / 2 + ε :=
  sub_le_iff_le_add'.1 (abs_le.1 (secure.abs_success_le small le_rfl)).2

/-- The bits that Eve is given determine the message, if the same holds for objects and coins. -/
theorem message_faithful (𝓛 : Ladder) (_ : ∀ j, Faithful (𝓛.X j)) (_ : ∀ j, Faithful (𝓛.move j).Coins) :
    Faithful 𝓛.Message :=
  ⟨fun ⟨y, e, b⟩ ⟨y', e', b'⟩ h => by cases Faithful.inj (a₁ := (y, e, b)) (a₂ := (y', e', b')) h; rfl⟩

/-- Eve sees everything that is sent on the three ladders. -/
theorem eve_sees_everything (F : GF) (τ : FormType) (k n : ℕ) : Faithful (codeLadder F k n).Message ∧
    Faithful (tensorLadder F n).Message ∧ Faithful (formLadder F τ n).Message := by
  have either {φ X W : Type} {Y V : φ → Type} {c : Prop} [Decidable c] {s t : Σ f, Move X W (Y f) (V f)}
      (hs : Faithful s.2.Coins) (ht : Faithful t.2.Coins) : Faithful (if c then s else t).2.Coins := by
    cases ‹Decidable c›
    exacts [ht, hs]
  refine ⟨message_faithful _ (fun _ => ?_) fun _ => ?_,
    message_faithful _ (fun _ => ?_) fun _ => either ?_ (either ?_ ?_),
    message_faithful _ (fun _ => ?_) fun _ => either ?_ (either ?_ ?_)⟩
  all_goals
    dsimp +instances only [codeLadder, tensorLadder, formLadder, replaceColumn, Move.andThen, cut, row, col, drop,
      newVariable, restrict, grow]
    infer_instance

/-! ## The moves -/

/-- For a position in range, the operations on columns are the usual ones. -/
theorem columns_in_range {F : GF} {m n : ℕ} (M : Mat F m (n + 1)) (u : Fin (n + 1)) :
    unitVector u = (Pi.single u 1 : Fin (n + 1) → F) ∧ column M u = M.col u ∧
      deleteColumn M u = M.submatrix id u.succAbove := by
  refine ⟨unitVector_val u, funext fun i => orZero_val (M i) u, Matrix.ext fun i j => ?_⟩
  exact (congrArg (orZero (M i)) (apply_ite Fin.val (j.castSucc < u) j.castSucc j.succ).symm).trans (orZero_val ..)

theorem replaceColumn_child {F : GF} {k n : ℕ} (M : Mat F k (n + 1)) (u : Fin (n + 1)) (p f₁ f₂) :
    (replaceColumn F k (n + 1)).child (u, p) M (f₁, f₂) = M.updateCol u (combine p f₁ f₂) := by
  ext i j
  simp [replaceColumn, Matrix.updateCol_apply, Fin.val_inj]

/-! ## Boolean circuits with far fewer gates than there are slices do not refute the assumptions -/

section
open Matrix
variable (F : GF) (S : ℕ)

theorem tensors_hide (f : Format) : DTI .classical F f S (4 * F.q ^ (4 * S + 2) / F.q ^ f.n₁) :=
  lists_hide_from_few_gates (fun g : GLn F f.n₂ × GLn F f.n₃ => sandwich g.1.val g.2.val)
    (fun (P, Q) M => ⟨P⁻¹.val * M * Q⁻¹.val, by
      rw [sandwich_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc,
        Units.inv_mul, Matrix.mul_one]⟩) f.n₁ S

theorem forms_hide (τ : FormType) (k v : ℕ) : DFI .classical F τ k v S (4 * F.q ^ (4 * S + 2) / F.q ^ k) :=
  lists_hide_from_few_gates (fun Q : GLn F v => Form.substₗ (τ := τ) Q.val)
    (fun Q f => ⟨f.subst Q⁻¹.val, by rw [Form.substₗ_apply, Form.subst_subst, Units.mul_inv, Form.subst_one]⟩) k S

/-- For codes this is shown on generator matrices, which are lists of rows. -/
theorem matrices_hide (k n : ℕ) :
    MasksHide .classical (unif (Mat F k n)) maskMatrix S (4 * F.q ^ (4 * S + 2) / F.q ^ k) := by
  have rows : (maskMatrix : _ → Mat F k n → _) = maskList fun Q : Monomial F n => Q.matrix.vecMulLinear := by
    funext g M i j
    show _ = (∑ r, g.1.val i r • (M r ᵥ* g.2.matrix)) j
    rw [maskMatrix_eq, Matrix.mul_assoc, Finset.sum_apply]
    rfl
  rw [rows]
  exact lists_hide_from_few_gates (fun Q : Monomial F n => Q.matrix.vecMulLinear)
    (fun Q => Finite.surjective_of_injective Q.vecMul_injective) k S

end

/-! ## The other hypotheses can be met -/

/-- Every finite field can be given by tables. -/
theorem exists_tables (K : Type) [Field K] [Finite K] : ∃ F : GF, F.q = Nat.card K ∧ Nonempty (F ≃+* K) := by
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  let F : GF := ⟨q, fun x y => e (e.symm x + e.symm y), fun x y => e (e.symm x * e.symm y), e.symm.field, rfl, rfl⟩
  exact ⟨F, F.natCard.symm.trans (Nat.card_congr e.symm), ⟨⟨e.symm,
    fun x y => (congrArg e.symm (F.mul_eq x y)).trans (e.symm_apply_apply _),
    fun x y => (congrArg e.symm (F.add_eq x y)).trans (e.symm_apply_apply _)⟩⟩⟩

/-- `Written` speaks of Turing machines: they list the positions, read a bit, and recover an element from its bits. -/
theorem written_iff {α : Type} [Coded α] {X : α → Type} [∀ a, Coded (X a)] [∀ a, Bits (X a)] :
    Written X ↔ ∃ _ : ∀ a, Coded (Idx (X a)), (PolyTime fun a => allOf (Idx (X a))) ∧
      (Efficient fun a (p : X a × Idx (X a)) => bit p.2 p.1) ∧
      ∃ (M : TuringMachine) (c : ℕ), ∀ a (x : X a),
        let input : Σ a, Idx (X a) → F2 := ⟨a, bits x⟩
        M.Outputs (encode input) (encode x) ((codeLength input + 1) ^ c) := by
  refine exists_congr fun _ => ⟨fun ⟨idx, read, t, s, hs, ev⟩ => ⟨PTime.polyTime idx, efficient_iff.2 read, ?_⟩,
    fun ⟨idx, read, M, c, h⟩ => ⟨idx.ptime, efficient_iff.1 read, ?_⟩⟩
  · obtain ⟨M, h⟩ := t.exists_machine_word
    obtain ⟨c, hc⟩ := (PBound.const 200).mul ((PBound.size.add hs).pow 2)
    exact ⟨M, c, fun a x => (h _ _ _ (ev ⟨a, x⟩)).mono (by rw [codeLength_eq]; exact hc ⟨a, x⟩)⟩
  · have input : PTime (fun p : Σ a, X a => .node (enc p.1) (enc (bits p.2)))
        fun p => (⟨p.1, bits p.2⟩ : Σ a, Idx (X a) → F2) := PTree.self
    exact .of_encode
      (TuringMachine.ptime_of_outputs input.encode (input.codeLength.succ.pbound.pow c) fun p => h p.1 p.2)

/-- The action of a finite group erases history, so the ladders here include those of Definition 7.1. -/
theorem erases_of_group {G X : Type} [Group G] [Finite G] [MulAction G X] (h : G) (x : X) :
    (law fun g : G => g • h • x) = law fun g : G => g • x :=
  erases_of_product (mask := (· • ·)) (· * h) (mul_left_injective h) fun g => smul_smul g h x

/-- Codes of rate one half over a fixed field meet the side conditions of `KeysFromCodes`. -/
theorem codes_of_rate_half (𝒜 : Adversaries) (F : GF) (hard : Polynomially fun n => DCE 𝒜 F (n / 2) n) :
    KeyAgreement 𝒜 fun n => n + 4 := by
  have rare : Negligible fun n => 1 / (F.q : ℝ) ^ (n - n / 2) :=
    F.negligible.comp (c := 2) ((eventually_ge_atTop 4).mono fun n four => by
      rw [sq]
      exact le_trans (by omega) (Nat.mul_le_mul_right (n - n / 2) (show 2 ≤ n - n / 2 by omega)))
  exact (keys_from_codes 𝒜 (fun _ => F) (· / 2) (by polytime) (by polytime)
    ((eventually_ge_atTop 2).mono fun n _ => by omega) rare hard).mono fun n => by omega

end TensorIsomorphism.Sanity
