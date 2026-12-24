import OneWayToHiding.Line.Actions
import Shared.Quantum.Circuits.Control

/-! # One circuit for a family of actions

A family is programmable if one circuit performs any of its members, according to a program that it finds in further qubits.
The point is `Programmable.select`. To apply one of two members under the control of a qubit, it is enough to change the program
under that control. The circuit runs only once. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function
variable {a b h p p' s s' : ℕ} {Q Q' K K' κ : Type}

/-- With `c` in its second register, `W` performs `U` on the first. -/
def Runs (W : Action a b (Q ⊕ K)) (c : K → Bool) (U : Action a b Q) : Prop := ∀ o Ψ, slice (W o Ψ) c = U o (slice Ψ c)

theorem Runs.andThen {W W' : Action a b (Q ⊕ K)} {c : K → Bool} {U U' : Action a b Q} (H : Runs W c U) (H' : Runs W' c U') :
    Runs (W ⨾ W') c (U ⨾ U') := fun o Ψ => (H' o _).trans (congrArg _ (H o Ψ))

theorem Runs.place {W : Action a b (Q ⊕ K)} {U : Action a b Q} (e : Q ↪ Q') (k : K ↪ K') (c : K' → Bool)
    (H : Runs W (c ∘ k) U) : Runs (placed (e.sumMap k) W) c (placed e U) := fun o Ψ => funext fun y => by
  have read : Sum.elim y c ∘ e.sumMap k = Sum.elim (y ∘ e) (c ∘ k) := by ext (_ | _) <;> rfl
  simp only [slice, placed, read]
  refine (congrFun (H o _) (y ∘ e)).trans (congrArg (U o · (y ∘ e)) (funext fun v => ?_))
  simp only [slice, overwrite_sumMap, overwrite_self]

variable [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] {𝓕 𝓖 : Set (Action a b Q)}

/-- One circuit of cost `s` performs every member of `𝓕`, given a program of `p` bits. -/
def Programmable (h : ℕ) (𝓕 : Set (Action a b Q)) (p s : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (W : Action a b (Q ⊕ K)),
    Fintype.card K ≤ p ∧ HasCircuit h W s ∧ ∀ U ∈ 𝓕, ∃ c, Runs W c U

theorem programmable_idle (H : ∀ U ∈ 𝓕, U = idle) : Programmable h 𝓕 p s :=
  ⟨Fin 0, inferInstance, inferInstance, idle, by simp, hasCircuit_idle, fun U hU => ⟨Fin.elim0, fun _ _ => by rw [H U hU]; rfl⟩⟩

namespace Programmable

theorem mono (H : Programmable h 𝓕 p s) (sub : 𝓖 ⊆ 𝓕) (hp : p ≤ p') (hs : s ≤ s') : Programmable h 𝓖 p' s' := by
  obtain ⟨K, _, _, W, bits, cost, runs⟩ := H
  exact ⟨K, inferInstance, inferInstance, W, bits.trans hp, cost.mono hs, fun U hU => runs U (sub hU)⟩

theorem andThen (H : Programmable h 𝓕 p s) (H' : Programmable h 𝓖 p' s') :
    Programmable h (Set.image2 (· ⨾ ·) 𝓕 𝓖) (p + p') (s + s') := by
  obtain ⟨K, _, _, W, bits, cost, runs⟩ := H
  obtain ⟨K', _, _, W', bits', cost', runs'⟩ := H'
  refine ⟨K ⊕ K', inferInstance, inferInstance, _, by rw [Fintype.card_sum]; omega,
    (cost.place ((Embedding.refl Q).sumMap Embedding.inl)).andThen (cost'.place ((Embedding.refl Q).sumMap Embedding.inr)), ?_⟩
  rintro _ ⟨U, hU, V, hV, rfl⟩
  obtain ⟨c, hc⟩ := runs U hU
  obtain ⟨c', hc'⟩ := runs' V hV
  have both := (Runs.place (Embedding.refl Q) Embedding.inl (Sum.elim c c') hc).andThen
    (Runs.place (Embedding.refl Q) Embedding.inr (Sum.elim c c') hc')
  rw [placed_refl, placed_refl] at both
  exact ⟨_, both⟩

/-- Repeating an action needs no longer program. -/
theorem iterate (H : Programmable h 𝓕 p s) (k : ℕ) :
    Programmable h ((fun (U : Action a b Q) o => (U o)^[k]) '' 𝓕) p (k * s) := by
  obtain ⟨K, _, _, W, bits, cost, runs⟩ := H
  refine ⟨K, inferInstance, inferInstance, fun o => (W o)^[k], bits, ?_, ?_⟩
  · induction k with
    | zero => exact hasCircuit_idle
    | succ k ih => rw [Nat.succ_mul, add_comm (k * s)]; exact cost.andThen ih
  · rintro _ ⟨U, hU, rfl⟩
    refine (runs U hU).imp fun c hc => ?_
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => exact hc.andThen ih

theorem place (H : Programmable h 𝓕 p s) (e : Q ↪ Q') : Programmable h (placed e '' 𝓕) p s := by
  obtain ⟨K, _, _, W, bits, cost, runs⟩ := H
  refine ⟨K, inferInstance, inferInstance, _, bits, cost.place (e.sumMap (Embedding.refl K)), ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  exact (runs U hU).imp fun c => Runs.place e (Embedding.refl K) c

/-- Ancillas can be counted with the program. -/
theorem hide [Fintype κ] [DecidableEq κ] {𝓕 : Set (Action a b (Q ⊕ κ))} (H : Programmable h 𝓕 p s)
    (sub : ∀ U ∈ 𝓖, ∃ V ∈ 𝓕, ∃ c, Runs V c U) : Programmable h 𝓖 (Fintype.card κ + p) s := by
  obtain ⟨K, _, _, W, bits, cost, runs⟩ := H
  refine ⟨κ ⊕ K, inferInstance, inferInstance, _, by rw [Fintype.card_sum]; omega,
    cost.place (Equiv.sumAssoc Q κ K).toEmbedding, fun U hU => ?_⟩
  obtain ⟨V, hV, c, inner⟩ := sub U hU
  obtain ⟨c', outer⟩ := runs V hV
  exact ⟨Sum.elim c c', fun o Ψ => by rw [slice_regroup, outer, inner, slice_slice]⟩

/-- The new program is the first program and the difference of the two. Under the control, add the one to the other. -/
theorem select (H : Programmable h 𝓕 p s) :
    Programmable h (selected '' {V : (Unit → Bool) → Action a b Q | ∀ c, V c ∈ 𝓕}) (2 * p) (s + 2 * p) := by
  obtain ⟨K, _, _, W, bits, cost, runs⟩ := H
  let f (y : (Q ⊕ Unit) ⊕ K ⊕ K → Bool) : (Q ⊕ Unit) ⊕ K ⊕ K → Bool := Sum.elim (y ∘ Sum.inl) <|
    Sum.elim (fun k => xor (y (.inr (.inl k))) (y (.inl (.inr ())) && y (.inr (.inr k)))) fun k => y (.inr (.inr k))
  have add : HasCircuit h (permute f : Action a b _) (Fintype.card K) :=
    hasCircuit_flips (fun k => .inr (.inl k)) (fun _ _ => by simp) (fun k y => y (.inl (.inr ())) && y (.inr (.inr k)))
      (fun k => [.inl (.inr ()), .inr (.inr k)]) (by simp) (by simp)
      (fun k y y' same => by rw [same _ (.head _), same _ (.tail _ (.head _))]) (fun _ _ => rfl)
      (by rintro y (_ | k | _) ne; exacts [rfl, (ne k rfl).elim, rfl])
  refine ⟨K ⊕ K, inferInstance, inferInstance, _, by rw [Fintype.card_sum]; omega,
    ((add.andThen (cost.place (Embedding.inl.sumMap Embedding.inl))).andThen add).mono (by omega), ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  choose c hc using fun bit : Bool => runs _ (hV fun _ => bit)
  let program (bit : Bool) : K ⊕ K → Bool := Sum.elim (c bit) fun k => xor (c false k) (c true k)
  have load (y : Q ⊕ Unit → Bool) (bit : Bool) : f (Sum.elim y (program bit)) = Sum.elim y (program (xor bit (y (.inr ())))) := by
    ext (_ | k | _)
    exacts [rfl, by cases bit <;> cases e : y (.inr ()) <;> cases e' : c true k <;> simp [f, program, e, e'], rfl]
  refine ⟨program false, fun o Ψ => funext fun y => ?_⟩
  have inner := congrFun (Runs.place Embedding.inl Embedding.inl (program (y (.inr ()))) (hc _) o (permute f o Ψ)) y
  rw [placed_inl] at inner
  show placed _ W o (permute f o Ψ) (f (Sum.elim y (program false))) = _
  rw [load, Bool.false_xor]
  refine inner.trans (congrArg (V (y ∘ Sum.inr) o · (y ∘ Sum.inl)) (funext fun z => congrArg Ψ ?_))
  simp [load]

end Programmable

/-! ## Doing something or nothing -/

/-- A gate on two qubits, controlled by one bit of the program. -/
theorem programmable_gate (few : Fintype.card Q ≤ 2) {M : Op (Q → Bool)} (unitary : IsUnitary M) :
    Programmable h {idle, (ofMatrix M : Action a b Q)} 1 1 := by
  have gate : IsGate (withControl M) := onWires_refl (withControl M) ▸
    isGate_onWires (by simp; omega) _ (isUnitary_selectedBy fun c => by split_ifs; exacts [unitary, isUnitary_one])
  let W : Action a b (Q ⊕ Unit) := placed (Equiv.sumComm Unit Q).toEmbedding (ofMatrix (withControl M))
  have runs (bit : Bool) : Runs W (fun _ => bit) (ofMatrix (if bit then M else 1)) := fun o Ψ => funext fun z => by
    simp only [W, placed_equiv]
    refine (selectedBy_mulVec ..).trans (congrArg (fun φ => ((if bit then M else 1) *ᵥ φ) z) (funext fun x => congrArg Ψ ?_))
    ext (_ | _) <;> rfl
  refine ⟨Unit, inferInstance, inferInstance, W, by simp, (hasCircuit_gate gate fun _ _ => rfl).place _, ?_⟩
  rintro _ (rfl | rfl)
  exacts [⟨_, fun o Ψ => (runs false o Ψ).trans (one_mulVec _)⟩, ⟨_, runs true⟩]

/-- A call to an oracle. It is made into ancillas and then undone, and the program says whether to copy the answer. -/
theorem programmable_call [Fintype κ] [DecidableEq κ] {f : Oracles a b → Bits a → κ → Bool}
    (H : HasCircuit h (call (Embedding.refl _) f) h) :
    Programmable h {idle, call (Embedding.refl _) f} (Fintype.card κ + 1) (h + Fintype.card κ + h) := by
  let w : Fin a ⊕ κ ↪ (Fin a ⊕ κ) ⊕ κ ⊕ Unit := Embedding.inl.sumMap Embedding.inl
  let copy (y : (Fin a ⊕ κ) ⊕ κ ⊕ Unit → Bool) : (Fin a ⊕ κ) ⊕ κ ⊕ Unit → Bool := Sum.elim
    (Sum.elim (fun i => y (.inl (.inl i))) fun k => xor (y (.inl (.inr k))) (y (.inr (.inr ())) && y (.inr (.inl k)))) (y ∘ Sum.inr)
  have ask : HasCircuit h (call w f) h := placed_call w f ▸ H.place w
  have copies : HasCircuit h (permute copy : Action a b _) (Fintype.card κ) :=
    hasCircuit_flips (fun k => .inl (.inr k)) (fun _ _ => by simp) (fun k y => y (.inr (.inr ())) && y (.inr (.inl k)))
      (fun k => [.inr (.inr ()), .inr (.inl k)]) (by simp) (by simp)
      (fun k y y' same => by rw [same _ (.head _), same _ (.tail _ (.head _))]) (fun _ _ => rfl)
      (by rintro y ((_ | k) | _) ne; exacts [rfl, (ne k rfl).elim, rfl])
  have asked (g : Bits a → κ → Bool) (y : Fin a ⊕ κ → Bool) (c : κ → Bool) (bit : Unit → Bool) :
      answer w g (Sum.elim y (Sum.elim c bit)) = Sum.elim y (Sum.elim (fun k => xor (c k) (g (y ∘ Sum.inl) k)) bit) := by
    rw [answer, overwrite_sumMap, overwrite_inl, overwrite_inl]
    ext ((_ | _) | _ | _) <;> rfl
  have run (bit : Bool) : Runs (call w f ⨾ permute copy ⨾ call w f) (Sum.elim (fun _ => false) fun _ => bit) fun o ψ y =>
      ψ (Sum.elim (y ∘ Sum.inl) fun k => xor (y (.inr k)) (bit && f o (y ∘ Sum.inl) k)) := fun o Ψ => by
    funext y; simp only [slice, Line.andThen, call, permute, asked, copy, Sum.elim_comp_inr, Sum.elim_comp_inl]
    simp [comp_def]
  refine ⟨κ ⊕ Unit, inferInstance, inferInstance, _, by simp, (ask.andThen copies).andThen ask, ?_⟩
  rintro _ (rfl | rfl)
  · exact ⟨_, fun o Ψ => (run false o Ψ).trans (funext fun y => congrArg _ (by ext (_ | _) <;> simp))⟩
  · exact ⟨_, fun o Ψ => (run true o Ψ).trans (funext fun y => congrArg _ (overwrite_equiv (Equiv.refl _) _ y).symm)⟩

end OneWayToHiding.Line
