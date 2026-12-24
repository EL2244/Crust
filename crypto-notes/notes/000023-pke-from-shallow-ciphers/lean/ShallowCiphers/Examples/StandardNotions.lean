import ShallowCiphers.Background.Depth
import ShallowCiphers.Prediction.ChosenPlaintexts
import Shared.Complexity.Boolean.Depth
import Shared.Complexity.Circuit.Bool

/-! # Our hypotheses and the usual notions

Depth is that of ordinary circuits, by which the library defines NC¹. And a pseudorandom permutation in the library's sense,
with an attacker who has an oracle, is pseudorandom in ours. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

theorem hasDepth_iff_inDepth {ι : Type} [Finite ι] {f : (ι → F2) → F2} {d : ℕ} :
    HasDepth f d ↔ InDepth (fun x => F2.toBool (f fun i => F2.ofBool (x i))) d := by
  constructor
  · intro formula
    induction formula with
    | leaf wire =>
      rcases wire with ⟨i, rfl⟩ | ⟨c, rfl⟩
      exacts [(InDepth.input i.1).congr fun x => F2.toBool_ofBool _, .const _]
    | gate op _ _ left right =>
      exact (InDepth.op (fun a b => F2.toBool (op (F2.ofBool a) (F2.ofBool b))) left right).congr (by simp)
  · rintro ⟨_, circuit⟩
    simpa using circuit.binary_induction
      (P := fun d g => HasDepth (fun x : ι → F2 => F2.ofBool (g fun i => F2.toBool (x i))) d)
      (fun _ i => .of_proj (by fun_prop)) (fun _ _ => .const _) fun _ op _ _ left right =>
        (HasDepth.gate (fun a b => F2.ofBool (op (F2.toBool a) (F2.toBool b))) left right).congr (by simp)

/-- An attacker with an oracle can ask for the few ciphertexts that a circuit reads from the codebook. -/
theorem indist_of_oracleIndist {n S Z : ℕ} {ε : ℝ} {real ideal : Law (Str n → Str n)} (h : OracleIndist S ε real ideal)
    (fits : Z + (2 * Z + 1) * n ≤ S) : real ≈[Z, ε] ideal := by
  intro test size
  obtain ⟨T, few, reads⟩ := exists_readsOnly size
  let X : Finset (Str n) := T.image (·.1)
  have same (f : Str n → Str n) : test (Function.extend Subtype.val (fun x : X => f x) 0) = test f :=
    reads _ _ fun i read => congrArg (bit i.2) <|
      Subtype.val_injective.extend_apply (fun x : X => f x) 0 ⟨i.1, Finset.mem_image_of_mem _ read⟩
  have cheap : X.card * n ≤ (2 * Z + 1) * n := Nat.mul_le_mul_right n (Finset.card_image_le.trans (by simpa using few))
  have answers := h.values (S' := Z) (Subtype.val : X → Str n) (by simp; omega)
  simpa only [Law.pr_map, same] using
    answers _ (size.comp_proj (IsProj.extend (Subtype.val : X → Str n) .id (.const 0)))

/-- The round keys are derived from a uniform key by any key schedule. -/
theorem pseudorandom_of_prp {E : CipherFamily} {s s' : ℝ} (pos : 0 < s') (lt : s' < s)
    (secure : ∀ᶠ n in atTop, n ∈ E.lengths →
      ∃ (l : ℕ) (schedule : Str l → Str (E.keyLength n)) (π : Str l → Equiv.Perm (Str n)),
        (∀ k, E.encrypt n (schedule k) = π k) ∧ PRP π (expSize s n) (1 / 3)) : E.Pseudorandom s' := by
  have fits : ∀ᶠ n in atTop, expSize s' n + (2 * expSize s' n + 1) * n ≤ expSize s n := by growth
  filter_upwards [secure, fits] with n secure fits allowed
  obtain ⟨l, schedule, π, same, secure⟩ := secure allowed
  exact ⟨law schedule, by simpa only [law_map, same, randomPermutation] using indist_of_oracleIndist secure fits⟩

end ShallowCiphers
