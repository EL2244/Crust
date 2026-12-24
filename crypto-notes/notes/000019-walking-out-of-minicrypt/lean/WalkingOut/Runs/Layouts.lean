import WalkingOut.Runs.Implements
import Shared.Complexity.Bits.Renaming
import Shared.Cryptography.PublicKey.Transcripts

/-!
# One protocol in another notation

It is easiest to describe a protocol with secrets and messages of whatever types are natural. Parties who toss fair
coins and send strings can *simulate* it: they draw its secrets from their coins, and write its messages as strings.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
variable {U V W A B M A' B' M' : Type} {δ δ' : ℝ}

section
variable [Bits U] [Bits V] [Bits W]

@[fun_prop] theorem isProj_optionSome {f : U → V} (h : IsProj f) : IsProj fun u => some (f u)
  | .inl _ => const_mem_inputs 1
  | .inr j => h j

/-- `f` only lays out the bits of its argument. It consists of wires and constants (`IsProj f`), and every bit has a
place in the result. -/
structure IsLayout (f : V → W) : Prop where
  wires : IsProj f
  places : ∀ i, ∃ j, ∀ v, bit j (f v) = bit i v

/-- Anything can be laid out in a string that is long enough. -/
theorem exists_layout {w : ℕ} (room : len V ≤ w) : ∃ write : V → Str w, IsLayout write := by
  obtain ⟨place⟩ : Nonempty (Idx V ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa [card_idx])
  exact ⟨fun v => Function.extend place (bits v) 0, .extend place IsProj.id.bits (.const 0),
    fun i => ⟨⟨place i, ()⟩, fun v => place.injective.extend_apply (bits v) 0 i⟩⟩

protected theorem IsLayout.id : IsLayout fun v : V => v := ⟨.id, fun i => ⟨i, fun _ => rfl⟩⟩

/-- Laying out both halves of a pair. -/
theorem IsLayout.prodMap {U' : Type} [Bits U'] {f : U → U'} {g : V → W} (left : IsLayout f) (right : IsLayout g) :
    IsLayout (Prod.map f g) where
  wires := left.wires.prodMap right.wires
  places
    | .inl i => let ⟨j, same⟩ := left.places i; ⟨.inl j, fun x => same x.1⟩
    | .inr i => let ⟨j, same⟩ := right.places i; ⟨.inr j, fun x => same x.2⟩

/-- Laying out each entry of a table. -/
theorem IsLayout.entries {f : V → W} (h : IsLayout f) (ι : Type) [Finite ι] :
    IsLayout fun (table : ι → V) k => f (table k) where
  wires := .pi fun k => h.wires.comp (.apply k)
  places := fun ⟨k, i⟩ => let ⟨j, same⟩ := h.places i; ⟨⟨k, j⟩, fun table => same (table k)⟩

/-- A circuit can take the bits of its input from their places in a layout, at no cost. It then runs on all of `W`, so
every string of bits has to be a valid output (`LinearBits U`). -/
theorem IsLayout.exists_circuit [AddCommGroup U] [LinearBits U] {write : V → W} (h : IsLayout write) {f : V → U}
    {O : GateSet} {T : ℕ} (size : HasCircWith O f T) : ∃ g : W → U, HasCircWith O g T ∧ ∀ v, g (write v) = f v := by
  choose place same using h.places
  obtain ⟨circuit, small, computes⟩ := size.exists_on_bits
  have read : IsProj fun (w : W) i => bit (place i) w := by fun_prop
  refine ⟨_, (small.comp_proj read).proj_comp (isProj_ofBits id), fun v => ?_⟩
  simp only [same]
  exact (bitsEquiv U).symm_apply_eq.2 (computes v)

/-- The usual way to prove `Implements`. -/
theorem IsLayout.implements {f : V → W} (h : IsLayout f) {Q : Law (Outcome W)} {P : Law (Outcome V)}
    (close : Close δ Q (P.map fun o => ⟨f o.view, o.alice, o.bob⟩)) : Implements Q P δ :=
  ⟨f, h.wires.hasCirc, h.places, close⟩

theorem Implements.trans {R : Law (Outcome W)} {Q : Law (Outcome V)} {P : Law (Outcome U)} :
    Implements R Q δ → Implements Q P δ' → Implements R P (δ + δ') := by
  rintro ⟨g, wires_g, places_g, close_g⟩ ⟨f, wires_f, places_f, close_f⟩
  refine ⟨fun u => g (f u), wires_g.comp wires_f, fun i => ?_, close_g.trans (close_f.map _)⟩
  obtain ⟨j, first⟩ := places_f i
  obtain ⟨k, second⟩ := places_g j
  exact ⟨k, fun u => (second _).trans (first u)⟩

end

/-- The parties of `P'` behave as those of `P` do with the secrets `f a` and `g b`, except that all messages are passed
through `write`. -/
structure Simulates (P' : Protocol A' B' M' F2) (P : Protocol A B M F2) (f : A' → A) (g : B' → B) (write : M → M') :
    Prop where
  messages : P'.messages = P.messages
  sayA : ∀ a t, t.length < P.messages ∧ Even t.length → P'.sayA a (t.map write) = write (P.sayA (f a) t)
  sayB : ∀ b t, t.length < P.messages ∧ Odd t.length → P'.sayB b (t.map write) = write (P.sayB (g b) t)
  keyA : ∀ a t, t.length = P.messages → P'.keyA a (t.map write) = P.keyA (f a) t
  keyB : ∀ b t, t.length = P.messages → P'.keyB b (t.map write) = P.keyB (g b) t

namespace Simulates
variable {P' : Protocol A' B' M' F2} {P : Protocol A B M F2} {f : A' → A} {g : B' → B} {write : M → M'}
  (h : Simulates P' P f g write)
include h

theorem next (a : A') (b : B') {t : List M} (early : t.length < P.messages) :
    P'.next a b (t.map write) = write (P.next (f a) (g b) t) := by
  simp only [Protocol.next, List.length_map, ← Nat.even_iff]
  split_ifs with even
  · exact h.sayA a t ⟨early, even⟩
  · exact h.sayB b t ⟨early, Nat.not_even_iff_odd.1 even⟩

theorem history (a : A') (b : B') {i : ℕ} (le : i ≤ P.messages) :
    P'.history a b i = (P.history (f a) (g b) i).map write := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Protocol.history, ih (by omega), h.next a b (by simpa), Protocol.history, List.map_append, List.map_singleton]

theorem transcript (a : A') (b : B') : P'.transcript a b = (P.transcript (f a) (g b)).map write := by
  rw [Protocol.transcript, h.messages, h.history a b le_rfl, Protocol.transcript]

theorem view (a : A') (b : B') : P'.view a b = fun i => write (P.view (f a) (g b) (i.cast h.messages)) := by
  funext i
  have early := (i.cast h.messages).isLt
  rw [Protocol.view, h.history a b (i := i) early.le]
  exact h.next a b (by rwa [Protocol.history_length])

/-- **A simulation is an implementation,** up to the errors with which the two secrets are drawn. -/
theorem implements [Bits M] [Bits M'] (layout : IsLayout write) (drawA : Close δ (P'.secretA.map f) P.secretA)
    (drawB : Close δ' (P'.secretB.map g) P.secretB) : Implements (execution P') (execution P) (δ + δ') := by
  let writeAll {m m' : ℕ} (same : m' = m) (t : Fin m → M) (i : Fin m') : M' := write (t (i.cast same))
  have layoutAll {m m' : ℕ} (same : m' = m) : IsLayout (writeAll same) := by
    subst same
    exact layout.entries _
  -- On both sides, the outcome is this function of the secrets of `P`.
  let outcome (a : A) (b : B) : Outcome (Fin P'.messages → M') :=
    ⟨writeAll h.messages (P.view a b), P.keyB b (P.transcript a b) = 1, P.keyA a (P.transcript a b) = 1⟩
  have complete (a : A) (b : B) : (P.transcript a b).length = P.messages := P.history_length ..
  refine (layoutAll h.messages).implements ?_
  simp only [execution, h.view, h.transcript, h.keyA, h.keyB, complete]
  exact drawA.bind_bind fun a => drawB.map (outcome a)

end Simulates
end WalkingOut
