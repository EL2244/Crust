import LogDepthKeys.Affine.Statement
import LogDepthKeys.Affine.Encoder
import LogDepthKeys.Affine.Decoders
import LogDepthKeys.Circuits.Bridge
import Shared.Probability.Basic

/-!
# One encoded message after another

If each plain message has a private replacement by labels of the earlier encoded messages, then the whole conversation
has an encoding in the sense of Theorem 7.8. This is where the coins and the probabilities come back: in any given
history, a change of the sender's input that keeps the plain message is made up for by a shift of her coins.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix Function

variable {Y ι : Type} [Fintype ι] {M n coins : ℕ} {S S' : Set (Y → F2)} {decodes : Set (Y → F2) → (Y → ι → F2) → Prop}

/-! ## One message -/

/-- Parts (a) and (b) of Theorem 7.8, for one message. It consists of labels of `S`, whose pairs are linear in the
sender's input `(A, b)` and coins. At each state, it is distributed as if the input were `(0, A v + b)`. -/
def IsEncodedMessage (S : Set (Y → F2)) (v : Y → ι → F2) (sender : Y → AffineInput ι × Str coins)
    (message : Y → Str n) : Prop :=
  ∃ (φ : Fin n → Y → F2) (pairs : AffineInput ι × Str coins →ₗ[F2] Fin n → F2 × F2),
    (∀ l, φ l ∈ insert 0 S) ∧ (∀ y l, message y l = labelMap φ (pairs (sender y)) l y) ∧
    ∀ y (x : AffineInput ι), (law fun r l => labelMap φ (pairs (x, r)) l y) =
      law fun r l => labelMap φ (pairs ((0, x.1 *ᵥ v y + x.2), r)) l y

theorem IsEncodedMessage.mono {v : Y → ι → F2} {sender : Y → AffineInput ι × Str coins} {message : Y → Str n}
    (h : IsEncodedMessage S v sender message) (hS : S ⊆ S') : IsEncodedMessage S' v sender message :=
  let ⟨φ, pairs, mem, rest⟩ := h
  ⟨φ, pairs, fun l => Set.insert_subset_insert hS (mem l), rest⟩

/-- Labels of `S` see nothing of the state but `S`. -/
theorem labelMap_congr {κ : Type} {φ : κ → Y → F2} (mem : ∀ l, φ l ∈ insert 0 S) {y y' : Y}
    (same : ∀ f ∈ S, f y = f y') (pairs : κ → F2 × F2) (l : κ) : labelMap φ pairs l y = labelMap φ pairs l y' := by
  rw [labelMap_apply, labelMap_apply, Set.forall_mem_insert (P := fun f => f y = f y').2 ⟨rfl, same⟩ _ (mem l)]

omit [Fintype ι] in
/-- The list of new labels can be padded to the full length, with labels of the constant 0. -/
theorem ReplacedBy.exists_padded {A : ι → Submodule F2 (Y → F2)} (h : ReplacedBy A (formulas S 0) n decodes) :
    ∃ (φ : Fin n → Y → F2) (R : Replacement A fun l => label (φ l)),
      (∀ l, φ l ∈ insert 0 S) ∧ ∀ a b, (∀ y, R.rel (a y) (b y)) → decodes (bitsOf (sent b)) (sent a) := by
  obtain ⟨κ, _, φ, R, few, mem, decode⟩ := h
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin n) := Embedding.nonempty_of_card_le (by simpa using few)
  have source {f} (hf : HasDepth S 0 f) : ∃ g : (insert 0 S : Set (Y → F2)), label f ≤ label g.1 := by
    cases hf with
    | input hf => exact ⟨⟨f, .inr hf⟩, le_rfl⟩
    | const c =>
      exact ⟨⟨0, .inl rfl⟩,
        Submodule.span_le.2 (Set.pair_subset (mem_label.2 ⟨0, c, by simp⟩) (Submodule.subset_span (.inr rfl)))⟩
  choose g hg using fun j => source (mem j)
  let φ' := extend e g fun _ => ⟨0, .inl rfl⟩
  have padded (j) : label (φ j) ≤ label (φ' (e j)).1 := (hg j).trans_eq (by simp only [φ', e.injective.extend_apply])
  refine ⟨fun l => φ' l, R.trans (.pad e padded), fun l => (φ' l).2, fun a c (hac : ∀ y, ∃ b, _ ∧ _) => ?_⟩
  choose b hab hbc using hac
  exact decode a b _ hab fun j => ⟨e j, by rw [sent_of_pad hbc]⟩

/-- A private replacement of the bits of a plain message gives an encoded message. -/
theorem ReplacedBy.exists_message {v : Y → ι → F2}
    (h : ReplacedBy (fun _ : ι => affineForms fun i y => v y i) (formulas S 0) n decodes)
    (sender : Y → AffineInput ι × Str (n * 2)) : ∃ message : Y → Str n, IsEncodedMessage S v sender message ∧
      decodes (bitsOf message) fun y => (sender y).1.1 *ᵥ v y + (sender y).1.2 := by
  obtain ⟨φ, R, mem, decode⟩ := h.exists_padded
  let old : AffineInput ι →ₗ[F2] ι → Y → F2 :=
    F2.linearMap <| .mk' (fun x i y => (x.1 *ᵥ v y + x.2) i) fun _ _ => by
      simp only [Prod.fst_add, Prod.snd_add, add_mulVec, add_add_add_comm (_ *ᵥ _) (_ *ᵥ _)]
      rfl
  have affine (x i) : old x i ∈ affineForms fun i y => v y i := mem_affineForms.2 ⟨x.1 i, x.2 i, fun _ => rfl⟩
  obtain ⟨E, hE⟩ := R.exists_encoder old affine
  have e : Str (n * 2) ≃ₗ[F2] (Fin n → F2 × F2) :=
    .ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype, Module.finrank_prod])
  refine ⟨_, ⟨φ, E ∘ₗ .prodMap .id e.toLinearMap, mem, fun _ _ => rfl, fun y x => ?_⟩,
    decode _ _ fun y => hE.rel (sender y).1 (e (sender y).2)⟩
  have hidden := hE.law_eq (x := x) (x' := (0, x.1 *ᵥ v y + x.2)) (y := y) fun i => by simp [old]
  exact (law_equiv e.toEquiv _).trans (hidden.trans (law_equiv e.toEquiv _).symm)

/-! ## The conversation -/

/-- All inputs and coins of a conversation. -/
abbrev Execution (ι : Type) (M coins : ℕ) : Type := (ℕ → AffineInput ι) × (Fin M → Str coins)

/-- The bits of the first `j` messages. -/
def sentBefore (send : Y → Fin M × Fin n → F2) (j : ℕ) : Set (Y → F2) := (fun b y => send y b) '' {b | b.1.val < j}

/-- Each message is an encoded message, with labels of the earlier ones. -/
def AreEncodedMessages (send : Execution ι M coins → Fin M × Fin n → F2) : Prop :=
  ∀ j : Fin M,
    IsEncodedMessage (sentBefore send j) (fun y => plain y.1 j) (fun y => (y.1 j, y.2 j)) fun y l => send y (j, l)

namespace AreEncodedMessages

variable {send : Execution ι M coins → Fin M × Fin n → F2} {x x' : ℕ → AffineInput ι} {r r' : Fin M → Str coins}

/-- The coins of a message do not affect the earlier ones. -/
theorem send_update (h : AreEncodedMessages send) {j : Fin M} (s : Str coins) (b : Fin M × Fin n) (hb : b.1 < j) :
    send (x, update r j s) b = send (x, r) b := by
  obtain ⟨φ, pairs, mem, labels, -⟩ := h b.1
  refine (labels _ b.2).trans (Eq.trans ?_ (labels _ b.2).symm)
  simp only [update_of_ne hb.ne]
  exact labelMap_congr mem (Set.forall_mem_image.2 fun b' (hb' : b'.1 < b.1) => send_update h s b' (hb'.trans hb)) _ _
termination_by b.1.val

/-- Theorem 7.8 (b). Both sides are distributed as the message of a sender whose input is `(0, v)`. -/
theorem hides_input (h : AreEncodedMessages send) (j : Fin M) (same : plain x (j + 1) = plain x' (j + 1))
    (history : ∀ b, b.1 < j → send (x, r) b = send (x', r') b) :
    (law fun s l => send (x, update r j s) (j, l)) = law fun s l => send (x', update r' j s) (j, l) := by
  obtain ⟨φ, pairs, mem, labels, hides⟩ := h j
  have simulated (x r) : (law fun s l => send (x, update r j s) (j, l)) =
      law fun s l => labelMap φ (pairs ((0, plain x (j + 1)), s)) l (x, r) := by
    refine Eq.trans (law_congr fun s => funext fun l => (labels _ l).trans ?_) (hides (x, r) (x j))
    simp only [update_self]
    exact labelMap_congr mem (Set.forall_mem_image.2 fun b hb => h.send_update s b hb) _ _
  rw [simulated, simulated, same]
  exact law_congr fun s => funext (labelMap_congr mem (Set.forall_mem_image.2 fun b hb => history b hb) _)

def toAffineEncoding (h : AreEncodedMessages send) : AffineEncoding ι M where
  coins := coins
  length := n
  send x r := send (x, r)
  hides_input j _ _ _ _ := h.hides_input j
  is_label b := by
    obtain ⟨φ, pairs, mem, labels, -⟩ := h b.1
    let pair := LinearMap.proj b.2 ∘ₗ pairs
    obtain zero | ⟨b', earlier, heard⟩ := mem b.2
    · exact ⟨0, .snd F2 F2 F2 ∘ₗ pair, b, .inr rfl, fun x r =>
        (labels (x, r) b.2).trans (by simp [labelMap_apply, zero, pair])⟩
    · exact ⟨.fst F2 F2 F2 ∘ₗ pair, .snd F2 F2 F2 ∘ₗ pair, b', .inl earlier, fun x r =>
        (labels (x, r) b.2).trans (by simp [labelMap_apply, ← heard, pair])⟩

end AreEncodedMessages

/-- The induction over the messages. `Readable j S v` says that the `j`th plain message `v` can be decoded from the bits
`S` in such a way that the conversation can go on. -/
theorem exists_affineEncoding_of_step {size depth : ℕ}
    (Readable : ℕ → Set (Execution ι M (n * 2) → F2) → (Execution ι M (n * 2) → ι → F2) → Prop)
    (start : Readable 0 ∅ fun _ => 0)
    (step : ∀ j < M, ∀ S v, Readable j S v →
      ReplacedBy (fun _ : ι => affineForms fun i y => v y i) (formulas S 0) n fun new => Readable (j + 1) (S ∪ new))
    (decode : ∀ j ≤ M, ∀ S v, Readable j S v → Circ S size depth (bitsOf v)) :
    ∃ E : AffineEncoding ι M, E.length = n ∧ E.coins = n * 2 ∧ E.Decodable (M * n + size) depth := by
  choose! next encoded readable using fun (j : Fin M) S (h : Readable j S fun y => plain y.1 j) =>
    (step j j.2 S _ h).exists_message fun y => (y.1 j, y.2 j)
  let heard : Fin (M + 1) → Set (Execution ι M (n * 2) → F2) := Fin.induction ∅ fun j S => S ∪ bitsOf (next j S)
  let send (y) (b : Fin M × Fin n) := next b.1 (heard b.1.castSucc) y b.2
  have invariant (j : Fin (M + 1)) : Readable j (heard j) (fun y => plain y.1 j) ∧ heard j ⊆ sentBefore send j := by
    induction j using Fin.induction with
    | zero => exact ⟨start, Set.empty_subset _⟩
    | succ j ih =>
      refine ⟨readable j _ ih.1, Set.union_subset (ih.2.trans (Set.image_mono fun _ => Nat.lt_succ_of_lt)) ?_⟩
      exact Set.range_subset_iff.2 fun l => ⟨(j, l), j.val.lt_succ_self, rfl⟩
  have messages : AreEncodedMessages send := fun j =>
    (encoded j _ (invariant j.castSucc).1).mono (invariant j.castSucc).2
  refine ⟨messages.toAffineEncoding, rfl, rfl, fun j hj i => ?_⟩
  obtain ⟨circuit, inputs⟩ := invariant ⟨j, Nat.lt_succ_of_le hj⟩
  obtain ⟨E, hE, correct⟩ := ((decode j hj _ _ circuit).mono_inputs (S' := bitsOf send)
    (inputs.trans (Set.image_subset_range _ _))).exists_hasCircuit (mem_bitsOf _ i)
  exact ⟨E, hE.mono (by simp) le_rfl, fun x r => correct (x, r)⟩

end LogDepthKeys
