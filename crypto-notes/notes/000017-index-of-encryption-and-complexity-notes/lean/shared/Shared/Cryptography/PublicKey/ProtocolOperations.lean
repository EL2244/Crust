import Shared.Cryptography.Definitions.KeyAgreement
import Shared.Cryptography.Efficient
import Shared.Cryptography.PublicKey.Transcripts

/-! # Running copies of a protocol side by side, and adding a last message -/

noncomputable section
namespace Cryptography.Protocol
open Complexity

section
variable {A B M M' K K' R : Type} (P : Protocol A B M K)

/-! ## Copies -/

section
variable {ι : Type} [Finite ι] (join : (ι → K) → K')

/-- Independent copies run side by side, and each party combines its keys with `join`. -/
@[reducible] def copies : Protocol (ι → A) (ι → B) (ι → M) K' where
  secretA := P.secretA.iid ι
  secretB := P.secretB.iid ι
  messages := P.messages
  sayA a t i := P.sayA (a i) (t.map fun m => m i)
  sayB b t i := P.sayB (b i) (t.map fun m => m i)
  keyA a t := join fun i => P.keyA (a i) (t.map fun m => m i)
  keyB b t := join fun i => P.keyB (b i) (t.map fun m => m i)

theorem next_copies (a b t) (i : ι) : (P.copies join).next a b t i = P.next (a i) (b i) (t.map fun m => m i) := by
  simp only [next, List.length_map]
  split_ifs <;> rfl

theorem history_copies (a b) (i : ι) (n : ℕ) :
    (((P.copies join).history a b n).map fun m => m i) = P.history (a i) (b i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history, List.map_append, List.map_singleton, next_copies, ih]

theorem outcome_copies : (P.copies join).outcome = (P.outcome.iid ι).map fun r =>
    (fun j i => (r i).1 j, join fun i => (r i).2.1, join fun i => (r i).2.2) := by
  have view (a b) : (P.copies join).view a b = fun j i => P.view (a i) (b i) j := by
    funext j i
    simp only [view, next_copies, history_copies]
  simp only [outcome, view, transcript, history_copies, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

end

/-! ## One more message -/

variable [Zero M] [Zero M'] (coins : Law R) (say : R → K → M') (outA : R → K → K') (outB : M' → K → K')

/-- After `P`, Alice draws `r` from `coins` and sends `say r k`, where `k` is her key. If it is not her turn, Bob first
sends zero. The new keys are computed by `outA` and `outB`. -/
@[reducible] def thenSend : Protocol (A × R) B (M × M') K' where
  secretA := P.secretA.prod coins
  secretB := P.secretB
  messages := P.messages + P.messages % 2 + 1
  sayA a t := if t.length < P.messages then (P.sayA a.1 (t.map fun m => m.1), 0)
    else (0, say a.2 (P.keyA a.1 ((t.take P.messages).map fun m => m.1)))
  sayB b t := (if t.length < P.messages then P.sayB b (t.map fun m => m.1) else 0, 0)
  keyA a t := outA a.2 (P.keyA a.1 ((t.take P.messages).map fun m => m.1))
  keyB b t := outB (t.getD (P.messages + P.messages % 2) (0, 0)).2 (P.keyB b ((t.take P.messages).map fun m => m.1))

/-- The messages of `thenSend`, given the old messages `v` and the new one `y`. -/
def extendView (v : Fin P.messages → M) (y : M') (i : ℕ) : M × M' :=
  if h : i < P.messages then (v ⟨i, h⟩, 0) else (0, if i % 2 = 0 then y else 0)

theorem outcome_thenSend : (P.thenSend coins say outA outB).outcome = coins.bind fun ρ => P.outcome.map fun r =>
    (fun i => P.extendView r.1 (say ρ r.2.1) i.val, outA ρ r.2.1, outB (say ρ r.2.1) r.2.2) := by
  have early (a b t) (h : t.length < P.messages) :
      (P.thenSend coins say outA outB).next a b t = (P.next a.1 b (t.map fun m => m.1), 0) := by
    simp only [next, List.length_map, h, ite_true]
    split_ifs <;> rfl
  have start (a b) (n : ℕ) (h : n ≤ P.messages) :
      (((P.thenSend coins say outA outB).history a b n).map fun m => m.1) = P.history a.1 b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [history, early _ _ _ (by rwa [history_length]), List.map_append, ih (by omega)]
      rfl
  have old (a b) (n : ℕ) (h : P.messages ≤ n) :
      ((((P.thenSend coins say outA outB).history a b n).take P.messages).map fun m => m.1) = P.transcript a.1 b := by
    rw [history_take _ _ _ h, start a b _ le_rfl, transcript]
  have message (a b) (i : ℕ) : (P.thenSend coins say outA outB).next a b ((P.thenSend coins say outA outB).history a b i) =
      P.extendView (P.view a.1 b) (say a.2 (P.keyA a.1 (P.transcript a.1 b))) i := by
    by_cases h : i < P.messages
    · rw [early _ _ _ (by rwa [history_length]), start a b i h.le, extendView, dite_eq_left h, view]
    · simp only [next, extendView, history_length, h, ite_false, dite_false, old a b i (not_lt.1 h)]
      split_ifs <;> rfl
  have last (a b) : (((P.thenSend coins say outA outB).transcript a b).getD (P.messages + P.messages % 2) (0, 0)).2 =
      say a.2 (P.keyA a.1 (P.transcript a.1 b)) := by
    rw [← ofFn_view, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_self _), Option.getD_some, view,
      message, extendView, dite_eq_right (by simp), ite_eq_left (by simp only; omega)]
  refine Law.ext' fun φ => ?_
  simp only [outcome, Law.ex_bind, Law.ex_map, Law.ex_prod']
  refine coins.ex_congr fun ρ => P.secretA.ex_congr fun a => P.secretB.ex_congr fun b => congrArg φ ?_
  refine Prod.ext (funext fun i => message (a, ρ) b i.val) (Prod.ext ?_ ?_)
  · exact congrArg (fun t => outA ρ (P.keyA a t)) (old (a, ρ) b _ (by simp only; omega))
  · exact congrArg₂ (fun y t => outB y (P.keyB b t)) (last (a, ρ) b) (old (a, ρ) b _ (by simp only; omega))

end

/-! ## Running time -/

variable {A B M M' K K' R : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)] [∀ n, Coded (M' n)]
  [∀ n, Coded (K n)] [∀ n, Coded (K' n)] [∀ n, Coded (R n)] {P : ∀ n, Protocol (A n) (B n) (M n) (K n)}

theorem short_iff_bounded : (∃ c, ∀ n (m : M n), codeLength m ≤ n ^ c + c) ↔ Bounded enc M := by
  simp only [codeLength_eq]
  exact ⟨fun ⟨c, h⟩ => ⟨_, pbound_of_polyBounded ⟨c, fun _ => le_rfl⟩, h⟩,
    fun ⟨_, hb, le⟩ => (polyBounded_of_pbound hb).imp fun _ h n m => (le n m).trans (h n)⟩

theorem IsEfficient.copies (h : IsEfficient P) {r : ℕ → ℕ} (hr : PTime enc r) {join : ∀ n, (Fin (r n) → K n) → K' n}
    (hjoin : Efficient join) : IsEfficient fun n => (P n).copies (join n) := by
  have short := short_iff_bounded.1 h.short
  refine ⟨?_, ?_, h.messages, short_iff_bounded.2 (by ptime), ?_, ?_, ?_, ?_⟩ <;>
    efficient [h.secretA.call, h.secretB.call, h.sayA.call₂, h.sayB.call₂, h.keyA.call₂, h.keyB.call₂, hjoin.call]

theorem IsEfficient.thenSend [∀ n, Zero (M n)] [∀ n, Zero (M' n)] (h : IsEfficient P) {coins : ∀ n, Law (R n)}
    {say : ∀ n, R n → K n → M' n} {outA : ∀ n, R n → K n → K' n} {outB : ∀ n, M' n → K n → K' n}
    (hcoins : Samplable coins) (hsay : Efficient fun n => Function.uncurry (say n))
    (hA : Efficient fun n => Function.uncurry (outA n)) (hB : Efficient fun n => Function.uncurry (outB n))
    (zero : PTime enc fun n => (0 : M n)) (zero' : PTime enc fun n => (0 : M' n)) (short : Bounded enc M') :
    IsEfficient fun n => (P n).thenSend (coins n) (say n) (outA n) (outB n) := by
  have messages := h.messages.ptime
  refine ⟨?_, h.secretB, ?_, short_iff_bounded.2 ((short_iff_bounded.1 h.short).prod short), ?_, ?_, ?_, ?_⟩ <;>
    efficient [h.secretA.call, hcoins.call, h.sayA.call₂, h.sayB.call₂, h.keyA.call₂, h.keyB.call₂, hsay.call₂, hA.call₂,
      hB.call₂]

end Cryptography.Protocol
