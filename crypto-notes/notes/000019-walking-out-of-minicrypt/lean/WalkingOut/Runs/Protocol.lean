import WalkingOut.Statements
import WalkingOut.Runs.Branching
import WalkingOut.Runs.Messages
import WalkingOut.Runs.Strings
import Shared.Cryptography.OneWay.Counting
import Shared.LinearAlgebra.Growth

/-!
# A walk of `r` rounds is a protocol with `2r + 1` messages

The protocol is that of `Runs/Messages`. A message takes one step of each of the `N` runs, and Alice's key takes a
majority vote, so the size is polynomial. It remains to write the messages as strings (`Runs/Strings`).
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
open scoped Finset
variable {r N m T T' : ℕ} {A B I Q R X : Type} [Bits A] [Bits B] [Bits I] [Bits Q] [Bits R] [Bits X] {O : GateSet}

/-- Reading the last message takes no gates. -/
theorem isProj_lastPacket (j : ℕ) (i : Fin N) :
    IsProj fun x : X × (Fin j → Fin N → Packet I Q R) => lastPacket (.ofFn x.2) i := by
  cases j with
  | zero => simpa [lastPacket] using .const _
  | succ j =>
    simp only [lastPacket, List.ofFn_succ_last, List.getLast?_concat, Option.elim]
    fun_prop

namespace Conversation
variable {C : Conversation r A B I Q R}

/-- As `Conversation.Sized`, for circuits with the extra gates `O`. -/
structure SizedWith (C : Conversation r A B I Q R) (O : GateSet) (T : ℕ) : Prop where
  short : len A + len B + len I + len Q + len R ≤ T
  opening : HasCircWith O C.opening T
  request : ∀ t, HasCircWith O (C.request t) T
  answer : ∀ t, HasCircWith O (C.answer t) T
  guess : HasCircWith O C.guess T

theorem Sized.with (h : C.Sized T) (O : GateSet) : C.SizedWith O T :=
  ⟨h.short, h.opening.with, fun t => (h.request t).with, fun t => (h.answer t).with, h.guess.with⟩

theorem sizedWith_noGates : C.SizedWith noGates T ↔ C.Sized T :=
  ⟨fun h => ⟨h.short, by simpa using h.opening, by simpa using h.request, by simpa using h.answer,
    by simpa using h.guess⟩, fun h => h.with _⟩

/-- In one run, Bob computes the opening and a request, or else his guess and one more gate. -/
theorem SizedWith.bobSends (h : C.SizedWith O T) (t : ℕ) :
    HasCircWith O (fun x : Bool × B × Option R => C.bobSends t x.1 x.2.1 x.2.2) (2 * T + 1) := by
  unfold Conversation.bobSends
  split_ifs with lt
  · have both := (h.opening.comp_proj IsProj.id.fst).prodMk (h.request ⟨t, lt⟩)
    exact ((both.comp_proj IsProj.id.snd).proj_comp (g := fun y => ((some y, none, false) : Packet I Q R))
      (by fun_prop)).mono (by omega)
  · have gate : HasCirc (fun x : Bool × Bool => x.1 ^^ x.2) 1 :=
      .boolOp xor (IsProj.id.fst.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0))
    have bit := gate.with.comp ((IsProj.id.fst.with (s := 0)).prodMk (h.guess.comp_proj IsProj.id.snd))
    exact (bit.proj_comp (g := fun b => ((none, none, b) : Packet I Q R)) (by fun_prop)).mono (by omega)

/-- In one run, Alice computes an answer if there is a request. -/
theorem SizedWith.aliceSends (h : C.SizedWith O T) (t : ℕ) :
    HasCircWith O (fun x : (Bool × A) × Option (I × Q) => C.aliceSends t x.1 x.2) (4 * T + 3) := by
  unfold Conversation.aliceSends
  split_ifs with lt
  · have answer := circuit_on_option (f := fun a y => some (C.answer ⟨t, lt⟩ (a, y)))
      ((h.answer ⟨t, lt⟩).proj_comp (by fun_prop)) none
    have sent := answer.proj_comp (g := fun e => ((none, e, false) : Packet I Q R)) (by fun_prop)
    have := h.short
    exact (sent.congr fun (_, request) => by cases request <;> rfl).mono (by rw [len_prod, len_option]; omega)
  · exact (IsProj.const _).with

/-- Room for the number of messages, for one step of every run, and for the vote. -/
abbrev protocolSize (r N T : ℕ) : ℕ := 2 * r + 1 + N * (4 * T + 3) + (N + (N + 2) ^ 3)

variable [Finite A] [Nonempty A] [Finite B] [Nonempty B]

/-- Bob's message is `N` such circuits, each wired to his key bit, the coins of one run and its last answer. -/
theorem SizedWith.bobs_message (h : C.SizedWith O T) (j : ℕ) :
    HasCircWith O (fun x : _ × (Fin j → _) => (C.protocol N).sayA x.1 (.ofFn x.2)) (N * (2 * T + 1)) := by
  have each (i : Fin N) := (h.bobSends (j / 2)).comp_proj <| (IsProj.id (α := (Bool × (Fin N → B)) × _)).fst.fst.prodMk
    (((IsProj.apply i).comp IsProj.id.fst.snd).prodMk (isProj_lastPacket (I := I) (Q := Q) j i).snd.fst)
  simpa [protocol] using HasCircWith.pi_const each

/-- Alice's message is `N` such circuits, each wired to the coins of one run and its last request. -/
theorem SizedWith.alices_message (h : C.SizedWith O T) (j : ℕ) :
    HasCircWith O (fun x : _ × (Fin j → _) => (C.protocol N).sayB x.1 (.ofFn x.2)) (N * (4 * T + 3)) := by
  have each (i : Fin N) := (h.aliceSends (j / 2)).comp_proj <|
    ((IsProj.apply i).comp (IsProj.id (α := (Fin N → Bool × A) × _)).fst).prodMk (isProj_lastPacket (R := R) j i).fst
  simpa [protocol] using HasCircWith.pi_const each

omit [Bits B] in
variable (C) in
/-- Alice's key takes one gate for each vote, and a majority. -/
theorem alices_key (j : ℕ) :
    HasCirc (fun x : _ × (Fin j → _) => (C.protocol N).keyB x.1 (.ofFn x.2)) (N + (N + 2) ^ 3) := by
  have vote (i : Fin N) : HasCirc (fun x : (Fin N → Bool × A) × (Fin j → Fin N → Packet I Q R) =>
      (lastPacket (.ofFn x.2) i).2.2 ^^ (x.1 i).1) 1 :=
    .boolOp (s := 0) (t := 0) xor (isProj_lastPacket j i).snd.snd.hasCirc (IsProj.hasCirc (by fun_prop))
  simpa [protocol, majority, F2.ofBool] using hasCirc_majority_of (fun i => (vote i).ofBool) (Fintype.card_fin N).le

/-- **The size of the protocol.** -/
theorem SizedWith.protocol (h : C.SizedWith O T) (N : ℕ) : HasSize O (C.protocol N) (protocolSize r N T) :=
  have fits {s : ℕ} (le : s ≤ 4 * T + 3) : N * s < protocolSize r N T := by
    have := Nat.mul_le_mul_left N le
    unfold protocolSize
    omega
  { uniform := ⟨rfl, rfl⟩
    messages := by simp only [Conversation.protocol, protocolSize]; omega
    short := by
      have := h.short
      simp only [len_prod, len_fun, len_bool, len_option, Fintype.card_fin]
      exact ⟨Nat.one_add_le_iff.2 (fits (by omega)), (fits (by omega)).le, (fits (by omega)).le⟩
    sayA j _ _ := (h.bobs_message j).mono (fits (by omega)).le
    sayB j _ _ := (h.alices_message j).mono (fits (by omega)).le
    keyA := IsProj.id.fst.fst.ofBool.with
    keyB := (C.alices_key _).with.mono le_add_self }

theorem RunsAsProtocol.mono (h : C.RunsAsProtocol N m T) (le : T ≤ T') : C.RunsAsProtocol N m T' :=
  let ⟨w, P, messages, size, implements⟩ := h
  ⟨w, P, messages, size.mono le, implements⟩

/-- Write the messages as strings, and leave the secrets as they are. -/
theorem Sized.runsAsProtocol (h : C.Sized T) (rounds : 1 ≤ r) (N : ℕ) :
    C.RunsAsProtocol N (2 * r + 1) (protocolSize r N T) := by
  have size := (h.with noGates).protocol N
  obtain ⟨P, messages, size, implements⟩ := size.on_strings (U := 0) IsProj.id.with IsProj.id.with (.refl _) (.refl _)
    le_rfl ⟨size.short.1, size.short.2.1⟩
  exact ⟨_, P, messages, size, (implements.trans (C.protocol_implements rounds N)).mono (by simp)⟩

end Conversation

/-- **Walks are protocols.** -/
theorem walks_are_protocols : Statements.WalksAreProtocols := by
  obtain ⟨c, bound⟩ := Shared.PolyBounded.exists_le_pow (f := fun x => Conversation.protocolSize x x x) (by fun_prop)
  refine ⟨c, fun r N T A B I Q R _ _ _ _ _ _ _ _ _ C rounds sized => (sized.runsAsProtocol rounds N).mono ?_⟩
  refine le_trans ?_ (bound (r + N + T + 1) (by omega))
  unfold Conversation.protocolSize
  generalize sum : r + N + T + 1 = x
  gcongr <;> omega

end WalkingOut
