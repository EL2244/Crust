import Superlinear.Routing.Tools
import Superlinear.Oracles.Selection

/-! # Sparse send-receive in one array (Lemma 17.4)

One pass over a whole array is too expensive. But if only a few senders and receivers are flagged, signed selections
gather them into short lists, and one pass over these lists is affordable.

The paper's function rejects if too many items are flagged, or if the senders are inconsistent. Here the number of
flagged items is a promise, and words for the same receiver are added up. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {ι R α β γ A J : Type} [Fintype ι] [Fintype R] [Fintype A] [DecidableEq A] [Fintype J]
  {N t size c s k κ w v : ℕ}

/-- The input of send-receive: letters at the locations `J`, and a flag for each position in `A` that asks for its
inbox. -/
abbrev Post (J A : Type) (v : ℕ) : Type := (J → Letter A v) × (A → Bool)

/-- The output of send-receive: each position that asks obtains its inbox. -/
def mail (x : Post J A v) (p : A) : Word v := if x.2 p then bin v (inbox x.1 p) else bin v 0

/-- The number of flagged senders and receivers. -/
def traffic (x : Post J A v) : ℕ := (univ.filter fun j => (x.1 j).1).card + (univ.filter fun p => x.2 p).card

/-- A list with gaps holds the same items after they have been gathered. -/
theorem Selection.total_gathered (S : Selection ι R t size) {x : ι → Bool × α} {guess : S.Guess}
    (valid : S.sign (fun i => (x i).1, guess) ≠ 0) (dummy : α) (φ : α → ℕ) :
    total (fun r => (S.source guess r).elim (false, dummy) x) φ = total x φ := by
  refine Eq.trans (sum_congr (s₁ := (univ : Finset R)) rfl fun r _ => ?_) (S.sum_source valid fun i => φ (x i).2)
  obtain empty | ⟨i, holds⟩ := (S.source guess r).eq_none_or_eq_some
  · simp [empty]
  · simp [holds, ((S.source_iff _ _ valid r i).1 holds).1]

variable [Strings α] [Strings β] [Strings γ] [Strings A]

/-- To evaluate `f common` at a few flagged items, gather them into the slots `R`, evaluate it at all slots, and send
the answers back. The other items get the answer `idle`. -/
theorem Selection.pointwise (S : Selection ι R t size) (f : γ → α → β) (idle : β)
    (tool : Computes O N (fun (x : γ × (R → α)) r => f x.1 (x.2 r)) c) :
    ComputesOn O N (fun ((_, flagged, _) : γ × (ι → Bool) × (ι → α)) => (univ.filter fun i => flagged i).card ≤ t)
      (fun (common, flagged, item) i => if flagged i then f common (item i) else idle)
      (c + size * (len α + len β + O.guessPrice + 4) + 6 * (Fintype.card ι * len β) + 4) := by
  let Few (x : γ × (ι → Bool) × (ι → α)) : Prop := (univ.filter fun i => x.2.1 i).card ≤ t
  have atSlots := tool.on (s := size * (len α + 1)) (fun z : _ × S.Guess => Few z.1)
    (fun ((common, _, item), guess) => (common, fun r => (S.source guess r).elim (blank α) item))
    (circuit := by gates [S.gather (blank α)])
  have wiring : HasCirc (fun z : ((γ × (ι → Bool) × (ι → α)) × S.Guess) × (R → β) => (z.1.2, z.2)) 0 := by gates
  have masked : HasCirc (fun (((((_, flagged, _), _), _), answer) :
      (((γ × (ι → Bool) × (ι → α)) × S.Guess) × (R → β)) × (ι → β)) i => if flagged i then answer i else idle)
    (Fintype.card ι * (3 * len β)) := by gates
  have atItems := atSlots.map _ (((S.scatter β).comp wiring).share masked)
  refine (S.computes (P := Few) atItems (fun x => x.2.1) (fun _ few => few) fun x guess valid => ?value).le ?cost
  case value =>
    refine funext fun i => ite_congr rfl (fun flagged => ?_) fun _ => rfl
    dsimp only
    rw [(S.source_iff _ _ valid _ i).2 ⟨flagged, rfl⟩]
    rfl
  case cost => lengths; linarith

/-- **Lemma 17.4.** If the traffic in an array of `2 ^ (k + s)` positions is a small fraction of `2 ^ s`, send-receive
takes one pass over only `2 ^ s` senders and as many receivers, a constant number of gates for each bit, and a constant
number of guessed bits for each position. -/
theorem light_mail (M : Multiprefix O N (s + 1) κ w) (length : len A = k + s)
    (senders : Fintype.card J ≤ 4 * 2 ^ (k + s)) (keys : k ≤ s) (large : 2 ≤ s) (few : sparsity * t ≤ 2 ^ s)
    (wide : w ≤ v) :
    ComputesOn O N (fun x : Post J A v => traffic x ≤ t) mail
      (2 ^ 26 * (κ * 2 ^ s * v + 2 ^ (k + s) * (v + O.guessPrice))) := by
  have four : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right two_pos large
  have positions : Fintype.card A = 2 ^ k * 2 ^ s := by rw [card_strings, length, Nat.pow_add]
  rw [Nat.pow_add 2 k s] at senders ⊢
  obtain ⟨size, small, ⟨receivers⟩⟩ := Selection.exists_gathering four few k A (by omega)
  obtain ⟨size', small', ⟨S⟩⟩ := Selection.exists_gathering four few (k + 1) J (by rw [Nat.pow_succ]; linarith)
  -- For a short list of letters, gather the receivers and make one pass.
  have fromShortList := receivers.pointwise (fun (letters : Fin (2 ^ s) → Letter A v) p => bin v (inbox letters p))
    (bin v 0) (M.deliver (wide := wide))
  -- Before that, gather the letters.
  have gathered := fromShortList.on (s := size' * (len (Letter A v) + 1))
    (fun z : Post J A v × S.Guess => traffic z.1 ≤ t)
    (fun ((letters, asks), guess) =>
      (fun r => (S.source guess r).elim (false, blank (A × Word v)) letters, asks, fun p => p))
    (fun _ light => Nat.le_of_add_left_le light) (by gates [S.gather (false, blank (A × Word v))])
  refine (S.computes (P := fun x => traffic x ≤ t) gathered (fun x j => (x.1 j).1)
    (fun _ light => Nat.le_of_add_right_le light) fun x guess valid => ?value).le ?cost
  case value => exact funext fun p => if_congr Iff.rfl (congrArg (bin v) (S.total_gathered valid _ _)) rfl
  case cost =>
    have item : len A + v + O.guessPrice + 4 ≤ 3 * v + O.guessPrice := by have := M.wide; omega
    lengths
    rw [Nat.pow_succ 2 k] at small'
    rw [positions, Nat.pow_succ 2 s]
    linarith [Nat.mul_le_mul small item, Nat.mul_le_mul small' item, Nat.zero_le (κ * 2 ^ s * v),
      Nat.zero_le (2 ^ k * 2 ^ s * O.guessPrice), Nat.mul_pos (by positivity : 0 < 2 ^ k * 2 ^ s) (by omega : 0 < v)]

end Superlinear.Recursion
