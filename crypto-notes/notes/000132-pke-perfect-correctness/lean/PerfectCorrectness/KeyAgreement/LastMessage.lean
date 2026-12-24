import PerfectCorrectness.KeyAgreement.Runs
import Shared.Cryptography.PublicKey.Guessing
import Shared.Cryptography.PublicKey.Voting

/-!
# Adding to the last message

The last speaker knows its key before it speaks, so it can use the key in the same message. In particular it can send a bit
under each of many keys, and leave the listener to take the majority. This is Remark 7.5(b).
-/

noncomputable section
namespace PerfectCorrectness.KeyAgreement
open Complexity Cryptography Filter Shared Finset

section OneLength
variable {A B M M' K K' R : Type} [Zero M']

/-- The messages `v`, with `y` attached to the last of them. -/
def attach {μ : ℕ} (v : Fin μ → M) (y : M') (i : Fin μ) : M × M' := (v i, if i.val + 1 = μ then y else 0)

section
variable (P : Protocol A B M K) (coins : Law R) (say : R → K → M') (speaker : R → K → K') (listener : M' → K → K')

/-- The last speaker draws `ρ` from `coins` and attaches `y = say ρ k` to its last message, where `k` is its key. Its new key
is `speaker ρ k`. The listener, whose key was `k'`, takes `listener y k'`. -/
@[reducible] def postscript : Protocol (A × R) (B × R) (M × M') K' where
  secretA := P.secretA.prod coins
  secretB := P.secretB.prod coins
  messages := P.messages
  sayA a t :=
    let old := t.map fun m => m.1
    (P.sayA a.1 old, if t.length + 1 = P.messages then say a.2 (P.keyA a.1 (old ++ [P.sayA a.1 old])) else 0)
  sayB b t :=
    let old := t.map fun m => m.1
    (P.sayB b.1 old, if t.length + 1 = P.messages then say b.2 (P.keyB b.1 (old ++ [P.sayB b.1 old])) else 0)
  keyA a t :=
    let k := P.keyA a.1 (t.map fun m => m.1)
    if P.messages % 2 = 1 then speaker a.2 k else listener ((t.map fun m => m.2).getD (P.messages - 1) 0) k
  keyB b t :=
    let k := P.keyB b.1 (t.map fun m => m.1)
    if P.messages % 2 = 1 then listener ((t.map fun m => m.2).getD (P.messages - 1) 0) k else speaker b.2 k

theorem history_postscript (a b i) :
    (((postscript P coins say speaker listener).history a b i).map fun m => m.1) = P.history a.1 b.1 i :=
  history_map (fun t => by simp only [Protocol.next, List.length_map]; split_ifs <;> rfl) i

theorem view_postscript (a b) : (postscript P coins say speaker listener).view a b =
    attach (P.view a.1 b.1) (say (if P.messages % 2 = 1 then a.2 else b.2) (speakerKey P a.1 b.1)) := by
  funext ⟨i, _⟩
  simp only [Protocol.view, attach, speakerKey, Protocol.transcript]
  by_cases last : i + 1 = P.messages
  · have whole : P.history a.1 b.1 P.messages = P.history a.1 b.1 (i + 1) := by rw [last]
    have turn : P.messages % 2 = 1 ↔ i % 2 = 0 := by omega
    simp only [whole, turn, Protocol.history, Protocol.next, Protocol.history_length, history_postscript, ite_eq_left last]
    split_ifs <;> rfl
  · simp only [Protocol.next, Protocol.history_length, history_postscript, ite_eq_right last]
    split_ifs <;> rfl

theorem runs_postscript (pos : 0 < P.messages) : runs (postscript P coins say speaker listener) =
    coins.bind fun ρ => (runs P).map fun r =>
      (attach r.1 (say ρ r.2.1), speaker ρ r.2.1, listener (say ρ r.2.1) r.2.2) := by
  have old (a b) : (((postscript P coins say speaker listener).transcript a b).map fun m => m.1) = P.transcript a.1 b.1 :=
    history_postscript ..
  have heard (a b) : (((postscript P coins say speaker listener).transcript a b).map fun m => m.2).getD (P.messages - 1) 0 =
      say (if P.messages % 2 = 1 then a.2 else b.2) (speakerKey P a.1 b.1) := by
    rw [← Protocol.ofFn_view, view_postscript]
    simp [attach, pos, Nat.sub_add_cancel pos]
  refine Law.ext' fun φ => ?_
  simp only [runs, view_postscript, speakerKey, listenerKey, old, heard, Law.ex_bind, Law.ex_map, Law.ex_prod']
  split_ifs <;> simp only [Law.ex_const]
  exact Law.ex_comm ..

end

/-! ## A majority vote -/

variable {ι : Type} [Fintype ι] (P : Protocol A B M (ι → F2))

/-- The parties have many key bits. The last speaker chooses a fresh bit `x` and sends it masked by each of them. The
listener removes its own masks and takes the majority. -/
abbrev vote : Protocol (A × F2) (B × F2) (M × (ι → F2)) F2 :=
  postscript P (unif F2) (fun x k i => k i + x) (fun x _ => x) fun y k => majority fun i => y i + k i

/-- The vote fails only if at least half of the key bits differ. -/
theorem error_vote (pos : 0 < P.messages) :
    (vote P).error ≤ (runs P).pr fun r => Fintype.card ι ≤ 2 * #{i | r.2.1 i ≠ r.2.2 i} := by
  rw [error_eq_runs, runs_postscript _ _ _ _ _ pos, Law.pr_bind]
  refine Law.ex_le_const _ fun x => (runs P).pr_mono fun r wrong => ?_
  have cancel (a b x : F2) : a + x + b = x ↔ a = b := by decide +revert
  have outvoted := card_le_of_majority_ne (Ne.symm wrong)
  have total := card_filter_add_card_filter_not (s := univ) fun i => r.2.1 i = r.2.2 i
  simp only [cancel, card_univ, ne_eq] at outvoted total ⊢
  omega

variable {P} in
/-- The masks are a one-time pad. -/
theorem KeyHidden.vote [Bits M] {S : ℕ} {ε : ℝ} (h : KeyHidden P S ε) (pos : 0 < P.messages) :
    KeyHidden (vote P) S (ε + ε) := by
  let ideal := (((lastSession P).map Prod.fst).prod (unif (ι → F2))).map fun r => attach r.1 r.2
  refine Indist.pseudorandomGiven (μ := ideal) ?_
  rw [lastSession_eq_runs, runs_postscript _ _ _ _ _ pos, Law.bind_map,
    show ideal.prod (unif F2) = _ from ideal.bind_comm (unif F2) fun v x => .pure (v, x)]
  exact Indist.bind (unif F2) fun x => (PseudorandomGiven.one_time_pad h fun _ => x).map_proj
    (f := fun r => (attach r.1 r.2, x)) (by unfold attach; fun_prop)

end OneLength

/-! ## Families of protocols -/

variable {A B M M' K K' R : ℕ → Type} {N : ℕ → ℕ}

theorem keyHidden_vote [∀ n, Bits (M n)] {P : ∀ n, Protocol (A n) (B n) (M n) (Str (N n))}
    (h : Polynomially fun n => KeyHidden (P n)) (pos : ∀ᶠ n in atTop, 0 < (P n).messages) :
    Polynomially fun n => KeyHidden (vote (P n)) :=
  h.of_reduces <| .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) <|
    pos.mono fun _ pos _ _ _ h => (KeyHidden.vote h pos).mono (by omega) (by simp [two_mul])

variable [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)] [∀ n, Coded (M' n)] [∀ n, Coded (K n)]
  [∀ n, Coded (K' n)] [∀ n, Coded (R n)]

theorem isEfficient_postscript [∀ n, Zero (M' n)] {P : ∀ n, Protocol (A n) (B n) (M n) (K n)} (h : Protocol.IsEfficient P)
    {coins : ∀ n, Law (R n)} {say : ∀ n, R n → K n → M' n} {speaker : ∀ n, R n → K n → K' n}
    {listener : ∀ n, M' n → K n → K' n} (hcoins : Samplable coins) (hsay : Efficient fun n => Function.uncurry (say n))
    (hspeaker : Efficient fun n => Function.uncurry (speaker n))
    (hlistener : Efficient fun n => Function.uncurry (listener n)) (zero : PTime enc fun n => (0 : M' n))
    (short : Bounded enc M') :
    Protocol.IsEfficient fun n => postscript (P n) (coins n) (say n) (speaker n) (listener n) := by
  have messages := h.messages.ptime
  refine ⟨?_, ?_, h.messages, Protocol.short_iff_bounded.2 ((Protocol.short_iff_bounded.1 h.short).prod short),
    ?_, ?_, ?_, ?_⟩ <;>
    efficient [h.secretA.call, h.secretB.call, hcoins.call, h.sayA.call₂, h.sayB.call₂, h.keyA.call₂, h.keyB.call₂,
      hsay.call₂, hspeaker.call₂, hlistener.call₂]

theorem isEfficient_vote {P : ∀ n, Protocol (A n) (B n) (M n) (Str (N n))} (h : Protocol.IsEfficient P)
    (hN : PTime enc N) : Protocol.IsEfficient fun n => vote (P n) :=
  isEfficient_postscript h (by efficient) (by efficient) (by efficient) (by dsimp only [majority]; efficient) (by ptime)
    (by ptime)

end PerfectCorrectness.KeyAgreement
