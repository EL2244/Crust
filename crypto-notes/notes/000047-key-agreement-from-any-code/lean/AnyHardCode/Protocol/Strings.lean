import AnyHardCode.Protocol.Lengths
import AnyHardCode.Protocol.Sessions
import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Efficient

/-! # From messages of any type to bit strings

The parties write their messages as bit strings, and fall silent if the transcript would exceed a given length. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

namespace OnStrings
variable {I A B M : Type} [Coded I] [Coded A] [Coded B] [Coded M]

/-- The code of the triple of input, secret and messages, put together from the codes of its parts. -/
def join (x : I) (secret : Word) (t : List Word) : Word :=
  true :: (encode x ++ true :: (secret ++ (t.flatMap (fun w => true :: w) ++ [false])))

theorem encode_list (t : List M) : encode t = (t.map encode).flatMap (fun w => true :: w) ++ [false] := by
  induction t with
  | nil => rfl
  | cons m t ih =>
    show true :: (encode m ++ encode t) = _
    simp [ih]

/-- A party that runs in polynomial time on well-formed secrets and messages can be made to do so on all strings. -/
theorem exists_party {A M Y : I → Type} [∀ x, Coded (A x)] [∀ x, Coded (M x)] [∀ x, Coded (Y x)]
    (f : ∀ x, A x → List (M x) → Y x) (hf : PTime (ext enc fun x => A x × List (M x)) fun p => f p.1 p.2.1 p.2.2) :
    ∃ g : Word → Word, PolyTime g ∧ ∀ x a t, g (join x (encode a) (t.map encode)) = encode (f x a t) := by
  obtain ⟨g, time, agrees⟩ :=
    PolyTime.exists_total (f := fun p : Σ x, A x × List (M x) => f p.1 p.2.1 p.2.2) (PTime.polyTime hf)
  refine ⟨g, time, fun x a t => ?_⟩
  rw [join, ← encode_list]
  exact agrees ⟨x, a, t⟩

/-- The message `w`, unless it would take the transcript `t` over `W` bits. -/
def cut (W : ℕ) (t : List Word) (w : Word) : Word := if codeLength (t ++ [w]) ≤ W then w else []

/-- The protocol `P` with a limit on the length of the transcript. -/
def limit (P : BitAgreement) (W : ℕ) : BitAgreement :=
  { P with sayA := fun a t => cut W t (P.sayA a t), sayB := fun b t => cut W t (P.sayB b t) }

theorem limit_next (P : BitAgreement) (W : ℕ) (a b t) : (limit P W).next a b t = cut W t (P.next a b t) :=
  (apply_ite (cut W t) ..).symm

theorem limit_short (P : BitAgreement) (W : ℕ) (a b : Word) :
    ∀ i, codeLength ((limit P W).history a b i) ≤ W + 2 * i + 1
  | 0 => by rw [Protocol.history, Length.nil]; omega
  | i + 1 => by
    have := limit_short P W a b i
    rw [Protocol.history, limit_next, cut]
    split_ifs
    · omega
    · rw [Length.concat, Length.nil]; omega

/-- The limit changes nothing while the transcript is short. -/
theorem limit_history {P : BitAgreement} {Q : Protocol A B M F2} {W : ℕ} {a : A} {b : B}
    (alice : ∀ t, P.sayA (encode a) (t.map encode) = encode (Q.sayA a t))
    (bob : ∀ t, P.sayB (encode b) (t.map encode) = encode (Q.sayB b t)) :
    ∀ i, codeLength (Q.history a b i) ≤ W →
      (limit P (4 * W)).history (encode a) (encode b) i = (Q.history a b i).map encode
  | 0, _ => rfl
  | i + 1, short => by
    have next (t) : P.next (encode a) (encode b) (t.map encode) = encode (Q.next a b t) := by
      simp only [Protocol.next, List.length_map, alice, bob, apply_ite encode]
    have fits := Length.map_encode (Q.history a b (i + 1))
    simp only [Protocol.history, List.map_append, List.map_cons, List.map_nil] at short fits ⊢
    rw [limit_history alice bob i (by rw [Length.concat] at short; omega), limit_next, next, cut, ite_eq_left (by omega)]

end OnStrings

variable {I : Type} [Coded I] {A B M : I → Type} [∀ x, Coded (A x)] [∀ x, Coded (B x)] [∀ x, Coded (M x)]

/-- The parties draw their secrets from fair coins, and each of their turns takes polynomial time. -/
structure EfficientParties (Q : ∀ x, Protocol (A x) (B x) (M x) F2) : Prop where
  secretA : PSample enc fun x => (Q x).secretA
  secretB : PSample enc fun x => (Q x).secretB
  messages : PTime enc fun x => (Q x).messages
  sayA : PTime (ext enc fun x => A x × List (M x)) fun p => (Q p.1).sayA p.2.1 p.2.2
  sayB : PTime (ext enc fun x => B x × List (M x)) fun p => (Q p.1).sayB p.2.1 p.2.2
  keyA : PTime (ext enc fun x => A x × List (M x)) fun p => (Q p.1).keyA p.2.1 p.2.2
  keyB : PTime (ext enc fun x => B x × List (M x)) fun p => (Q p.1).keyB p.2.1 p.2.2

theorem SendsAtMost.mono {P : BitAgreement} {w w' : ℝ} (h : SendsAtMost P w) (le : w ≤ w') : SendsAtMost P w' :=
  fun a ha b hb => (h a ha b hb).trans le

open OnStrings in
/-- Efficient parties give a uniform bit agreement. If their sessions are close to a law `μ` with transcripts of at most
`W` bits, then so are its sessions. -/
theorem EfficientParties.exists_bitAgreement {Q : ∀ x, Protocol (A x) (B x) (M x) F2} (hQ : EfficientParties Q)
    {W : I → ℕ} (hW : PTime enc W) :
    ∃ P : I → BitAgreement, IsUniform P ∧ ∀ x, (P x).messages = (Q x).messages ∧
      SendsAtMost (P x) (4 * W x + 2 * (Q x).messages + 1 : ℕ) ∧
      ∀ μ ε, Close ε (sessions (Q x)) μ → (∀ o ∈ μ.support, codeLength o.1 ≤ W x) →
        Close (2 * ε) (sessions (P x)) (μ.map Session.written) := by
  obtain ⟨sayA, timeA, alice⟩ := exists_party (fun x => (Q x).sayA) hQ.sayA
  obtain ⟨sayB, timeB, bob⟩ := exists_party (fun x => (Q x).sayB) hQ.sayB
  obtain ⟨keyA, timeA', aliceKey⟩ := exists_party (fun x => (Q x).keyA) hQ.keyA
  obtain ⟨keyB, timeB', bobKey⟩ := exists_party (fun x => (Q x).keyB) hQ.keyB
  obtain ⟨secretA, secretB, messages, -, -, -, -⟩ := hQ
  let P (x : I) : BitAgreement :=
    { secretA := (Q x).secretA.map encode, secretB := (Q x).secretB.map encode, messages := (Q x).messages
      sayA := fun a t => sayA (join x a t), sayB := fun b t => sayB (join x b t)
      keyA := fun a t => if keyA (join x a t) = encode (1 : F2) then 1 else 0
      keyB := fun b t => if keyB (join x b t) = encode (1 : F2) then 1 else 0 }
  have short (x) : SendsAtMost (limit (P x) (4 * W x)) (4 * W x + 2 * (Q x).messages + 1 : ℕ) :=
    fun a _ b _ => Nat.cast_le.2 (limit_short _ _ a b _)
  refine ⟨fun x => limit (P x) (4 * W x), ?_, fun x => ⟨rfl, short x, fun μ ε close fits => ?_⟩⟩
  · obtain ⟨c, hc⟩ := PTime.pbound (e := enc) (n := fun x => 4 * W x + 2 * (Q x).messages + 1) (by polytime)
    refine ⟨samplable_iff.2 (secretA.map (f := fun _ => encode) PTime.var.encode),
      samplable_iff.2 (secretB.map (f := fun _ => encode) PTime.var.encode), messages.polyTime,
      efficient_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_,
      c, fun x => (short x).mono (by rw [codeLength_eq]; exact_mod_cast hc x)⟩ <;>
    · dsimp only [limit, P, Function.uncurry]
      polytime
  · -- The two protocols differ only if the transcript is long, which under `μ` it never is.
    have same (a b) (h : codeLength ((Q x).transcript a b) ≤ W x) :
        (limit (P x) (4 * W x)).transcript (encode a) (encode b) = ((Q x).transcript a b).map encode :=
      limit_history (P := P x) (alice x a) (bob x b) _ h
    have long := close.pr_le fun o => ¬codeLength o.1 ≤ W x
    rw [Law.pr_eq_zero_iff.2 fun o ho => not_not.2 (fits o ho), zero_add] at long
    rw [two_mul]
    refine Close.trans (Close.mono ?_ long) (close.map _)
    refine Close.of_bad ((Q x).secretA.prod (Q x).secretB) (bad := fun s => ¬codeLength ((Q x).transcript s.1 s.2) ≤ W x)
      (f := fun s => let t := (limit (P x) (4 * W x)).transcript (encode s.1) (encode s.2)
        .pure (t, (P x).keyA (encode s.1) t, (P x).keyB (encode s.2) t))
      (g := fun s => let t := (Q x).transcript s.1 s.2
        .pure (t.map encode, (Q x).keyA s.1 t, (Q x).keyB s.2 t)) fun s hs => ?_
    dsimp only
    rw [same _ _ (not_not.1 hs)]
    simp only [P, aliceKey, bobKey, encode_injective.eq_iff, ← F2.eq_ite]

end AnyHardCode
