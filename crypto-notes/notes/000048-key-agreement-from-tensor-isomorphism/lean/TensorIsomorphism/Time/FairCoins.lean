import TensorIsomorphism.Basic.Adversaries
import TensorIsomorphism.Basic.Efficiency

/-!
# Fair coins and bit strings

The walk draws exactly from finite sets and sends structured messages. This file turns any such protocol into one
between machines that have only fair coins and send strings. The draws are rounded to within `2 ^ (-n)`.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter

/-! ## One protocol that imitates another -/

section
variable {A B M A' B' M' : Type}

/-- The parties of `P'` act as those of `P` do on the secrets `f a` and `g b`, and they write their messages with
`write`. -/
structure Imitates (P' : Protocol A' B' M' F2) (P : Protocol A B M F2) (f : A' → A) (g : B' → B) (write : M → M') :
    Prop where
  messages : P'.messages = P.messages
  sayA : ∀ a t, P'.sayA a (t.map write) = write (P.sayA (f a) t)
  sayB : ∀ b t, P'.sayB b (t.map write) = write (P.sayB (g b) t)
  keyA : ∀ a t, P'.keyA a (t.map write) = P.keyA (f a) t
  keyB : ∀ b t, P'.keyB b (t.map write) = P.keyB (g b) t

namespace Imitates
variable {P' : Protocol A' B' M' F2} {P : Protocol A B M F2} {f : A' → A} {g : B' → B} {write : M → M'} {δ ε : ℝ}
  (h : Imitates P' P f g write)
include h

theorem next (a b t) : P'.next a b (t.map write) = write (P.next (f a) (g b) t) := by
  simp only [Protocol.next, List.length_map, h.sayA, h.sayB, apply_ite write]

theorem history (a b i) : P'.history a b i = (P.history (f a) (g b) i).map write := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Protocol.history, ih, h.next, List.map_append, List.map_singleton]

theorem transcript (a b) : P'.transcript a b = (P.transcript (f a) (g b)).map write := by
  rw [Protocol.transcript, h.history, h.messages, Protocol.transcript]

variable (close : Close δ ((P'.secretA.map f).prod (P'.secretB.map g)) (P.secretA.prod P.secretB))
include close

theorem error_le : P'.error ≤ P.error + δ := by
  simp only [Protocol.error, h.transcript, h.keyA, h.keyB]
  exact close.pr_le fun p => P.keyA p.1 (P.transcript p.1 p.2) ≠ P.keyB p.2 (P.transcript p.1 p.2)

theorem secure [Bits M] [Bits M'] (wiring : IsProj write) {𝒜 : Adversaries} {S : ℕ}
    (secure : Secure 𝒜 P (S + 4 * len ((Fin P'.messages → M') × F2)) ε) : Secure 𝒜 P' S (δ + ε + δ) := by
  let session : Law ((Fin P.messages → M) × F2) :=
    ((P'.secretA.map f).prod (P'.secretB.map g)).map fun p => (P.view p.1 p.2, P.keyA p.1 (P.transcript p.1 p.2))
  have near : Close δ session P.session := close.map _
  have ideal : Close δ ((P.session.map Prod.fst).prod (unif F2)) ((session.map Prod.fst).prod (unif F2)) :=
    (near.symm.map Prod.fst).bind_left _
  have written : P'.session = session.map fun v => (fun i => write (v.1 (i.cast h.messages)), v.2) := by
    refine P'.secretA.bind_congr fun a => P'.secretB.map_congr fun b => Prod.ext (funext fun i => ?_) ?_
    · exact (congrArg _ (h.history a b i)).trans (h.next ..)
    · exact (congrArg _ (h.transcript a b)).trans (h.keyA ..)
  rw [Secure, written]
  exact (((Adversaries.CannotTell.of_close near).trans secure).trans (.of_close ideal)).map (t := 0)
    ((IsProj.pi fun i : Fin P'.messages => wiring.comp ((IsProj.apply (i.cast h.messages)).comp IsProj.id.fst)).prodMk
      IsProj.id.snd).hasCirc (by omega)

end Imitates
end

/-! ## Families of protocols -/

theorem RunsInPolyTime.comp {α β : Type} [Coded α] [Coded β] {A B M : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)]
    [∀ a, Coded (M a)] {P : ∀ a, Protocol (A a) (B a) (M a) F2} (h : RunsInPolyTime P) (φ : β → α) (hφ : PTime enc φ) :
    RunsInPolyTime fun b => P (φ b) where
  secretA := nearlySamplable_iff.2 ((nearlySamplable_iff.1 h.secretA).pull φ hφ)
  secretB := nearlySamplable_iff.2 ((nearlySamplable_iff.1 h.secretB).pull φ hφ)
  messages := (h.messages.call hφ).polyTime
  short := short_iff.2 ((short_iff.1 h.short).pull φ hφ)
  sayA := efficient_iff.2 (h.sayA.call hφ.weaken .var)
  sayB := efficient_iff.2 (h.sayB.call hφ.weaken .var)
  keyA := efficient_iff.2 (h.keyA.call hφ.weaken .var)
  keyB := efficient_iff.2 (h.keyB.call hφ.weaken .var)

variable {A B M : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)] [∀ n, Bits (M n)]
  {P : ∀ n, Protocol (A n) (B n) (M n) F2} {𝒜 : Adversaries}

/-- Machines on strings imitate the protocol. Their secrets are the coins from which the old secrets are drawn. -/
theorem RunsInPolyTime.exists_imitation (h : RunsInPolyTime P) (written : Written M) :
    ∃ (a b m : ℕ → ℕ) (P' : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2),
      Protocol.IsEfficient P' ∧ PTime enc m ∧ ∀ n, ∃ f g write, Imitates (P' n) (P n) f g write ∧ IsProj write ∧
        Close (1 / 2 ^ n + 1 / 2 ^ n) (((P' n).secretA.map f).prod ((P' n).secretB.map g))
          ((P n).secretA.prod (P n).secretB) := by
  obtain ⟨_, space⟩ := written
  obtain ⟨W⟩ := exists_writing space
  obtain ⟨_, ⟨a, f, ha, hf, lawA⟩, closeA⟩ := (nearlySamplable_iff.1 h.secretA).exists_sample .self
  obtain ⟨_, ⟨b, g, hb, hg, lawB⟩, closeB⟩ := (nearlySamplable_iff.1 h.secretB).exists_sample .self
  have hW := W.ptime_write
  have hm := W.ptime_length
  have read (r : ℕ → ℕ) : Readable fun n (p : Str (r n) × List (M n)) => (p.1, p.2.map (W.write n)) :=
    (Readable.id (X := fun n => Str (r n))).prod W.readable.list
  obtain ⟨sayA, timeA, saysA⟩ := (read a).extend hm (f := fun n p => W.write n ((P n).sayA (f n p.1) p.2))
    (by efficient [h.sayA.call₂])
  obtain ⟨sayB, timeB, saysB⟩ := (read b).extend hm (f := fun n p => W.write n ((P n).sayB (g n p.1) p.2))
    (by efficient [h.sayB.call₂])
  obtain ⟨keyA, fastA, keysA⟩ :=
    (read a).extend_bit (f := fun n p => (P n).keyA (f n p.1) p.2) (by efficient [h.keyA.call₂])
  obtain ⟨keyB, fastB, keysB⟩ :=
    (read b).extend_bit (f := fun n p => (P n).keyB (g n p.1) p.2) (by efficient [h.keyB.call₂])
  obtain ⟨bound, hbound, le⟩ : Bounded enc fun n => Str (W.length n) := by ptime
  obtain ⟨c, hc⟩ := polyBounded_of_pbound hbound
  refine ⟨a, b, W.length,
    fun n => ⟨unif _, unif _, (P n).messages, (sayA n).curry, (sayB n).curry, (keyA n).curry, (keyB n).curry⟩,
    ⟨by dsimp only; efficient, by dsimp only; efficient, h.messages,
      ⟨c, fun n m => (codeLength_eq m).trans_le ((le n m).trans (hc n))⟩, timeA, timeB, fastA, fastB⟩, hm, fun n => ?_⟩
  have closeA : Close _ (law (f n)) _ := lawA n ▸ closeA n
  have closeB : Close _ (law (g n)) _ := lawB n ▸ closeB n
  refine ⟨f n, g n, W.write n, ?_, W.isProj n, closeA.prod closeB⟩
  exact ⟨rfl, fun x t => saysA n (x, t), fun x t => saysB n (x, t), fun x t => keysA n (x, t),
    fun x t => keysB n (x, t)⟩

/-- A correct and secure protocol that runs in polynomial time gives key agreement with fair coins and strings. -/
theorem RunsInPolyTime.keyAgreement (h : RunsInPolyTime P) (written : Written M)
    (correct : Polynomially fun n _ ε => (P n).error ≤ ε) (secure : Polynomially fun n => Secure 𝒜 (P n)) :
    KeyAgreement 𝒜 fun n => (P n).messages := by
  obtain ⟨a, b, m, P', efficient, hm, imitates⟩ := h.exists_imitation written
  choose f g write imitates wiring close using imitates
  have messages := efficient.messages.ptime
  refine ⟨a, b, m, P', efficient, fun n => (imitates n).messages.le, ?_⟩
  refine polynomially_of_loss (correct.and secure) ((monotonic_le _).and monotonic_cannotTell)
    ((monotonic_le _).and monotonic_cannotTell)
    (W := fun n => 4 * len ((Fin (P' n).messages → Str (m n)) × F2)) (by polytime)
    (.const 4) .inv_two_pow (.of_forall fun n S ε nonneg ⟨correct, secure⟩ => ?_)
  have small : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  exact ⟨((imitates n).error_le (close n)).trans (by push_cast; linarith),
    ((imitates n).secure (close n) (wiring n) secure).mono le_rfl (by push_cast; linarith)⟩

end TensorIsomorphism
