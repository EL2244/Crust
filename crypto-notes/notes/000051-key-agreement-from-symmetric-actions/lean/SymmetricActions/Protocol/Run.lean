import SymmetricActions.Protocol.Program
import SymmetricActions.Protocol.Exchange
import Shared.Probability.Fourier.Cube

/-! # One run, and the cancellation (Lemma 8.12, Step 1)

Alice uses one secret bit in all the gadgets. Once in a while Bob goes to the end, reads her bit and guesses it correctly. At
all other times he picks a gadget, and either stops just before or just after it and guesses 1, or relays there and guesses 0.
When the transcripts are weighted by the sign of his guess, everything cancels except the run that stops after gadget 0. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n m : ℕ} {I X : Type} [MulAction (Perm (Fin n)) X] [Fintype I] [DecidableEq I] [Coded I]

/-- Bob goes to the end (`none`), or he is real up to gadget `j` and chooses `some (j, relays, u)`. In the next gadget he
then relays or sends a request of kind `u`, and all his later requests are empty. -/
abbrev Strategy (m : ℕ) : Type := Option (Fin m × F2 × F2)

/-- Bob's guess, if the bit that he would read at the end is `a`. -/
def guess (st : Strategy m) (a : F2) : F2 := st.elim a fun s => 1 + s.2.1

/-- The request and the reply of each gadget. -/
abbrev Transcript (n : ℕ) (I : Type) (m : ℕ) (X : Type) : Type := Fin (m + 1) → Pairs n I X × Pairs n I X

/-- The coins of both parties for each gadget. -/
abbrev GadgetCoins (n : ℕ) (I : Type) (m : ℕ) : Type := Fin (m + 1) → RequestCoins n I × ReplyCoins n I

/-- The requests are real up to gadget `k`, and empty after it. -/
def upTo (k : ℕ) (i : Fin (m + 1)) : F2 := if i.1 ≤ k then 1 else 0

theorem update_upTo (j : Fin m) (u : F2) : Function.update (upTo j) j.succ u = upTo (if u = 0 then j else j + 1) := by
  funext i
  obtain rfl | rfl := F2.eq_zero_or_one u <;>
    simp only [Function.update_apply, upTo, Fin.ext_iff, Fin.val_succ, one_ne_zero, ite_true, ite_false] <;>
    split_ifs <;> first | rfl | omega

namespace Program
variable (P : Program n I m) (x : X) (a : F2)

/-- The run in which Bob deals every request himself, with the kinds `u`. -/
def dealt (u : Fin (m + 1) → F2) (ω : GadgetCoins n I m) : Transcript n I m X := fun i =>
  let request := (P.gadget i).request x (u i) (ω i).1
  (request, (P.gadget i).reply a request (ω i).2)

/-- The same, except that request `i` is made from a given deck. -/
def relayed (u : Fin (m + 1) → F2) (i : Fin (m + 1)) (deck : Deck n I X) (ω : GadgetCoins n I m) : Transcript n I m X :=
  let request := (P.gadget i).relay x deck (ω i).1
  Function.update (P.dealt x a u ω) i (request, (P.gadget i).reply a request (ω i).2)

/-- What Bob holds after a real request in gadget `i`. -/
def held (i : Fin (m + 1)) (ω : GadgetCoins n I m) : Deck n I X :=
  (P.gadget i).hold (ω i).1 ((P.gadget i).reply a ((P.gadget i).request x 1 (ω i).1) (ω i).2)

/-- The transcript of a run. -/
def run (st : Strategy m) (ω : GadgetCoins n I m) : Transcript n I m X :=
  st.elim (P.dealt x a (upTo m) ω) fun s =>
    if s.2.1 = 0 then P.dealt x a (Function.update (upTo s.1) s.1.succ s.2.2) ω
    else P.relayed x a (upTo s.1) s.1.succ (P.held x a s.1.castSucc ω) ω

/-- In a run, a deck that is independent of the coins of its gadget can be replaced by one that gives the same requests. -/
theorem ex_relayed_congr {u : Fin (m + 1) → F2} {i : Fin (m + 1)} {deck : GadgetCoins n I m → Deck n I X} {deck' : Deck n I X}
    (independent : ∀ ω o, deck (Function.update ω i o) = deck ω)
    (same : ∀ ω (φ : Pairs n I X → ℝ), ((unif _).ex fun β => φ ((P.gadget i).relay x (deck ω) β)) =
      (unif _).ex fun β => φ ((P.gadget i).relay x deck' β)) (f : Transcript n I m X → ℝ) :
    ((unif _).ex fun ω => f (P.relayed x a u i (deck ω) ω)) = (unif _).ex fun ω => f (P.relayed x a u i deck' ω) := by
  have others (ω o t) : Function.update (P.dealt x a u (Function.update ω i o)) i t = Function.update (P.dealt x a u ω) i t :=
    funext fun k => by by_cases h : k = i <;> simp [h, dealt]
  rw [unif_pi, Law.ex_pi_update _ i, eq_comm, Law.ex_pi_update _ i]
  refine Law.ex_congr _ fun ω => ?_
  rw [ex_unif_pair, eq_comm, ex_unif_pair]
  simp only [relayed, others, independent, Function.update_self]
  exact same ω fun request => (unif _).ex fun α =>
    f (Function.update (P.dealt x a u ω) i (request, (P.gadget i).reply a request α))

variable {P} (valid : P.Valid)
include valid

/-- A relay of the value `v` looks exactly like a request of kind `v`. -/
theorem Valid.ex_relayed {u : Fin (m + 1) → F2} {i : Fin (m + 1)} {v : F2} {deck : GadgetCoins n I m → Deck n I X}
    (independent : ∀ ω o, deck (Function.update ω i o) = deck ω) (holds : ∀ ω, (P.gadget i).source.Holds x v (deck ω))
    (f : Transcript n I m X → ℝ) :
    ((unif _).ex fun ω => f (P.relayed x a u i (deck ω) ω)) =
      (unif _).ex fun ω => f (P.dealt x a (Function.update u i v) ω) := by
  rw [P.ex_relayed_congr x a independent fun ω => (P.gadget i).ex_relay (valid.one i) (holds ω)]
  refine Law.ex_congr _ fun ω => congrArg f (funext fun k => ?_)
  by_cases h : k = i <;> simp [h, relayed, dealt, Gadget.request]

/-- If all requests are empty, the transcript does not depend on Alice's secret. -/
theorem Valid.ex_dealt_zero (f : Transcript n I m X → ℝ) :
    ((unif _).ex fun ω => f (P.dealt x a 0 ω)) = (unif _).ex fun ω => f (P.dealt x 0 0 ω) := by
  let exchange (a i) (o : RequestCoins n I × ReplyCoins n I) := P.dealt x a 0 (fun _ => o) i
  have each (i) : law (exchange a i) = law (exchange 0 i) := Law.ext' fun φ => by
    rw [ex_law, ex_law, ex_unif_pair, eq_comm, ex_unif_pair]
    exact Law.ex_congr _ fun β => ((valid.gadget i).ex_reply_empty (valid.one i) x a β fun r =>
      φ ((P.gadget i).request x 0 β, r)).symm
  have all := (law_pi_eq_pi (exchange a)).trans ((congrArg Law.pi (funext each)).trans (law_pi_eq_pi (exchange 0)).symm)
  exact congrArg (Law.ex · f) all

/-- If the conclusion is false, then the card that Bob holds at the end shows him Alice's secret. -/
theorem Valid.alike_result_iff (refuted : ¬P.conclusion.TrueIn (MulAction.stabilizer (Perm (Fin n)) x)) (ω : GadgetCoins n I m) :
    Alike (P.held x a (Fin.last m) ω (P.result, 0)) (face x P.conclusion 0) ↔ a = 0 := by
  obtain ⟨c, hc, alike⟩ := (valid.gadget (Fin.last m)).holds (valid.one _) x a (ω _).1 (ω (Fin.last m)).2
  have shows : Alike (P.held x a (Fin.last m) ω (P.result, 0)) (face x P.conclusion a) := by
    simpa [Line.deal, valid.result a c hc, held, conclusion] using alike (P.result, 0)
  obtain rfl | rfl := F2.eq_zero_or_one a
  · exact iff_of_true shows rfl
  · exact iff_of_false (fun h => refuted ((alike_face_iff ..).1 (shows.symm.trans h))) one_ne_zero

end Program

/-- The telescoping sum. Here `p k` belongs to the run that stops after gadget `k`, and a relay has the kind `a`. -/
theorem ex_strategy (a : F2) (p : ℕ → ℝ) :
    ((unif (Strategy m)).ex fun st => bitSign (guess st a) *
      p (st.elim m fun s => if (if s.2.1 = 0 then s.2.2 else a) = 0 then s.1 else s.1 + 1)) = bitSign a * p 0 / (4 * m + 1) := by
  have card : (Fintype.card (Strategy m) : ℝ) = 4 * m + 1 := by simp; ring
  rw [ex_unif, card, Fintype.sum_option, Fintype.sum_prod_type,
    Finset.sum_congr rfl (g := fun j : Fin m => bitSign a * (p j - p (j + 1))), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range fun j => p j - p (j + 1), Finset.sum_range_sub']
  · simp only [guess, Option.elim_none]
    ring
  · intro j _
    obtain rfl | rfl := F2.eq_zero_or_one a <;>
      simp [Fintype.sum_prod_type, F2.sum_univ, guess, CharTwo.add_self_eq_zero] <;> ring

/-- Bob keeps his lead over chance (equation (8.3)). -/
theorem pr_guess_eq (a : F2) : (unif (Strategy m)).pr (guess · a = a) = 1 / 2 + 1 / (2 * (4 * m + 1)) := by
  have correlation := ex_strategy (m := m) a fun _ => bitSign a / 2
  have indicator (b : F2) : (if b = a then 1 else 0 : ℝ) = 1 / 2 + bitSign b * (bitSign a / 2) := by
    rw [← mul_div_assoc, bitSign_mul_bitSign]
    split_ifs <;> norm_num
  have square : bitSign a * (bitSign a / 2) = 1 / 2 := by rw [← mul_div_assoc, bitSign_mul_self]
  simp only [Law.pr_eq, indicator, Law.ex_add, Law.ex_const, correlation, square, div_div]

/-- **The cancellation** (equation (8.4)). Eve can predict Bob's guess only as far as she can find Alice's secret when he
stops after gadget 0. -/
theorem Program.Valid.cancellation {P : Program n I m} (valid : P.Valid) (x : X) (a : F2) (f : Transcript n I m X → ℝ) :
    ((unif (Strategy m)).ex fun st => bitSign (guess st a) * (unif _).ex fun ω => f (P.run x a st ω)) =
      bitSign a * ((unif _).ex fun ω => f (P.dealt x a (upTo 0) ω)) / (4 * m + 1) := by
  rw [← ex_strategy a fun k => (unif _).ex fun ω => f (P.dealt x a (upTo k) ω)]
  refine Law.ex_congr _ fun st => congrArg _ ?_
  rcases st with _ | ⟨j, relays, u⟩
  · rfl
  by_cases h : relays = 0 <;> simp only [Program.run, Option.elim_some, h, ite_true, ite_false, ← update_upTo]
  exact valid.ex_relayed x a (fun ω o => by simp only [Program.held, Function.update_of_ne Fin.castSucc_lt_succ.ne])
    (fun ω => valid.linked j ▸ (valid.gadget _).holds (valid.one _) ..) f

end SymmetricActions.Cards
