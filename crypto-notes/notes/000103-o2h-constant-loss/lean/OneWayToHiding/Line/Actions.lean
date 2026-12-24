import OneWayToHiding.Circuits.Gates

/-! # What a circuit without memory can do

An action is a map on states that may depend on the oracles. We describe it by the amplitudes of its result. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function
variable {a b h s s' : ℕ} {Q Q' Q'' K K' κ : Type}

/-- The three oracles of an extractor. -/
structure Oracles (a b : ℕ) where
  (O side : Oracle a b)
  S : Set (Bits a)

abbrev Action (a b : ℕ) (Q : Type) : Type := Oracles a b → Ket (Q → Bool) → Ket (Q → Bool)

def idle : Action a b Q := fun _ ψ => ψ

/-- First `U`, then `V`. -/
def andThen (U V : Action a b Q) : Action a b Q := fun o ψ => V o (U o ψ)

@[inherit_doc] scoped infixl:65 " ⨾ " => andThen

/-- The new amplitude of `y` is the old amplitude of `f y`. -/
def permute (f : (Q → Bool) → Q → Bool) : Action a b Q := fun _ ψ y => ψ (f y)

def ofMatrix [Fintype Q] [DecidableEq Q] (M : Op (Q → Bool)) : Action a b Q := fun _ ψ => M *ᵥ ψ

/-- A query, on the wires `w`, to a function that depends on the oracles. -/
def call (w : Fin a ⊕ κ ↪ Q) (f : Oracles a b → Bits a → κ → Bool) : Action a b Q := fun o ψ y => ψ (answer w (f o) y)

/-- `U` on the wires `f`. -/
def placed (f : Q ↪ Q') (U : Action a b Q) : Action a b Q' := fun o ψ y => U o (fun v => ψ (overwrite f v y)) (y ∘ f)

/-- The part of a state in which the second register holds `c`. -/
def slice (ψ : Ket (Q ⊕ K → Bool)) (c : K → Bool) : Ket (Q → Bool) := fun z => ψ (Sum.elim z c)

/-- `V c` on the first register, where `c` is the content of the second. -/
def selected (V : (K → Bool) → Action a b Q) : Action a b (Q ⊕ K) := fun o ψ y =>
  V (y ∘ Sum.inr) o (slice ψ (y ∘ Sum.inr)) (y ∘ Sum.inl)

/-! ## Placing -/

theorem overwrite_trans (u : Q ↪ Q') (w : Q' ↪ Q'') (v : Q → Bool) (y : Q'' → Bool) :
    overwrite (u.trans w) v y = overwrite w (overwrite u v (y ∘ w)) y := u.injective.extend_comp w.injective v y

theorem overwrite_equiv (e : Q ≃ Q') (v : Q → Bool) (y : Q' → Bool) : overwrite e.toEmbedding v y = v ∘ e.symm :=
  funext <| e.surjective.forall.2 fun q => (overwrite_apply e.toEmbedding v y q).trans (by simp)

theorem overwrite_sumMap (e : Q ↪ Q') (k : K ↪ K') (x : Q → Bool) (c : K → Bool) (y : Q' → Bool) (c' : K' → Bool) :
    overwrite (e.sumMap k) (Sum.elim x c) (Sum.elim y c') = Sum.elim (overwrite e x y) (overwrite k c c') := by
  funext i
  by_cases hi : i ∈ Set.range (e.sumMap k)
  · obtain ⟨q, rfl⟩ := hi
    rw [overwrite_apply]
    rcases q with q | q
    exacts [(overwrite_apply e x y q).symm, (overwrite_apply k c c' q).symm]
  · rw [overwrite_of_notMem _ _ _ hi]
    rcases i with i | i
    · exact (overwrite_of_notMem e x y fun ⟨q, hq⟩ => hi ⟨Sum.inl q, congrArg Sum.inl hq⟩).symm
    · exact (overwrite_of_notMem k c c' fun ⟨q, hq⟩ => hi ⟨Sum.inr q, congrArg Sum.inr hq⟩).symm

theorem placed_placed (u : Q ↪ Q') (w : Q' ↪ Q'') (U : Action a b Q) : placed w (placed u U) = placed (u.trans w) U := by
  funext o ψ y; simp only [placed, overwrite_trans]; rfl

theorem placed_equiv (e : Q ≃ Q') (U : Action a b Q) :
    placed e.toEmbedding U = fun o ψ y => U o (fun v => ψ (v ∘ e.symm)) (y ∘ e) := by
  funext o ψ y; simp only [placed, overwrite_equiv]; rfl

theorem placed_refl (U : Action a b Q) : placed (Embedding.refl Q) U = U := placed_equiv (Equiv.refl Q) U

theorem placed_inl (U : Action a b Q) : placed (Embedding.inl : Q ↪ Q ⊕ K) U = selected fun _ => U := by
  funext o ψ y; simp only [placed, overwrite_inl]; rfl

theorem placed_idle (f : Q ↪ Q') : placed f (idle : Action a b Q) = idle := by
  funext o ψ y; simp only [placed, idle, overwrite_self]

theorem placed_andThen (f : Q ↪ Q') (U V : Action a b Q) : placed f (U ⨾ V) = placed f U ⨾ placed f V := by
  funext o ψ y; simp only [placed, andThen, overwrite_overwrite, overwrite_comp]

theorem placed_iterate (f : Q ↪ Q') (U : Action a b Q) : ∀ k, placed f (fun o => (U o)^[k]) = fun o => (placed f U o)^[k]
  | 0 => placed_idle f
  | k + 1 => (placed_andThen f U fun o => (U o)^[k]).trans (congrArg (placed f U ⨾ ·) (placed_iterate f U k))

theorem placed_call (w : Fin a ⊕ κ ↪ Q) (f : Oracles a b → Bits a → κ → Bool) :
    placed w (call (Embedding.refl _) f) = call w f := by
  funext o ψ y; exact congrArg ψ (overwrite_trans (Embedding.refl _) w _ y).symm

theorem placed_selected (f : Q ↪ Q') (V : (K → Bool) → Action a b Q) :
    placed (f.sumMap (Embedding.refl K)) (selected V) = selected fun c => placed f (V c) := by
  funext o ψ y
  refine congrArg (fun φ => V (y ∘ Sum.inr) o φ ((y ∘ Sum.inl) ∘ f)) (funext fun v => congrArg ψ ?_)
  have := overwrite_sumMap f (Embedding.refl K) v (y ∘ Sum.inr) (y ∘ Sum.inl) (y ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at this
  exact this.trans (congrArg _ (overwrite_self (Embedding.refl K) (y ∘ Sum.inr)))

theorem slice_regroup (U : Action a b ((Q ⊕ K) ⊕ K')) (o : Oracles a b) (Ψ : Ket (Q ⊕ K ⊕ K' → Bool)) (c : K → Bool)
    (c' : K' → Bool) : slice (placed (Equiv.sumAssoc Q K K').toEmbedding U o Ψ) (Sum.elim c c') =
      slice (slice (U o fun v => Ψ (v ∘ (Equiv.sumAssoc Q K K').symm)) c') c := by
  rw [placed_equiv]
  exact funext fun z => congrArg (U o _) (by ext ((_ | _) | _) <;> rfl)

theorem slice_slice (Ψ : Ket (Q ⊕ K ⊕ K' → Bool)) (c : K → Bool) (c' : K' → Bool) :
    slice (slice (fun v => Ψ (v ∘ (Equiv.sumAssoc Q K K').symm)) c') c = slice Ψ (Sum.elim c c') :=
  funext fun z => congrArg Ψ (by ext (_ | _ | _) <;> rfl)

/-! ## Actions that a program performs -/

def moved (e : Q ↪ Q') : Instruction a b Q → Instruction a b Q'
  | .apply o => .apply (o.map e)
  | .test w => .test (w.trans e)
  | .outputIf q r => .outputIf (e q) (e ∘ r)
  | .giveUpIf q => .giveUpIf (e q)

variable [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] {U V : Action a b Q}

theorem op_moved (e : Q ↪ Q') (o : Oracles a b) :
    ∀ i : Instruction a b Q, (moved e i).op o.O o.side o.S = onWires e (i.op o.O o.side o.S)
  | .apply _ => Operation.op_map ..
  | .test _ => (onWires_onWires ..).symm
  | .outputIf _ _ | .giveUpIf _ => by simp only [moved, Instruction.op, proj, onWires_diagonal]; rfl

/-- Some program without memory accesses performs `U` at cost `s`, if a call to any oracle costs `h`. -/
def HasCircuit (h : ℕ) (U : Action a b Q) (s : ℕ) : Prop :=
  ∃ P : Program a b Q, P.cost ⟨h, h, h⟩ ≤ s ∧ (∀ m, .apply (.access m) ∉ P) ∧ ∀ o ψ, P.op o.O o.side o.S *ᵥ ψ = U o ψ

theorem hasCircuit_idle : HasCircuit h (idle : Action a b Q) s := ⟨[], s.zero_le, by simp, fun _ => one_mulVec⟩

theorem HasCircuit.mono (H : HasCircuit h U s) (le : s ≤ s') : HasCircuit h U s' :=
  let ⟨P, cost, rest⟩ := H
  ⟨P, cost.trans le, rest⟩

theorem HasCircuit.andThen (H : HasCircuit h U s) (H' : HasCircuit h V s') : HasCircuit h (U ⨾ V) (s + s') := by
  obtain ⟨P, cost, plain, acts⟩ := H
  obtain ⟨P', cost', plain', acts'⟩ := H'
  refine ⟨P ++ P', by rw [Program.cost_append]; omega, by simp [plain, plain'], fun o ψ => ?_⟩
  rw [Program.op_append, ← mulVec_mulVec, acts, acts']; rfl

theorem HasCircuit.place (H : HasCircuit h U s) (e : Q ↪ Q') : HasCircuit h (placed e U) s := by
  obtain ⟨P, cost, plain, acts⟩ := H
  have same (P : Program a b Q) : Program.cost ⟨h, h, h⟩ (P.map (moved e)) = P.cost ⟨h, h, h⟩ := by
    induction P with
    | nil => rfl
    | cons i P ih => cases i <;> simp [ih, moved, Instruction.cost]
  have op (o : Oracles a b) (P : Program a b Q) :
      Program.op o.O o.side o.S (P.map (moved e)) = onWires e (P.op o.O o.side o.S) := by
    induction P with
    | nil => simp
    | cons i P ih => simp only [List.map_cons, Program.op_cons, ih, op_moved, onWires_mul]
  refine ⟨P.map (moved e), (same P).trans_le cost, fun m hm => ?_, fun o ψ => funext fun y => ?_⟩
  · obtain ⟨i, mem, eq⟩ := List.mem_map.1 hm
    rcases i with (_ | m | _ | _) | _ | _ | _ <;> cases eq
    exact plain m mem
  · rw [op, onWires_mulVec, acts]; rfl

theorem hasCircuit_gate {M : Op (Q → Bool)} (gate : IsGate M) (acts : ∀ o ψ, M *ᵥ ψ = U o ψ) : HasCircuit h U 1 :=
  ⟨[.gate M], le_rfl, by simp, fun o ψ => by rw [Program.op_cons, gate.op_gate, Program.op_nil, one_mul, acts]⟩

/-- Flipping several qubits, each under a condition on at most two qubits that are not flipped, takes one gate for each. -/
theorem hasCircuit_flips [Fintype κ] (target : κ → Q) (inj : Injective target) (φ : κ → (Q → Bool) → Bool)
    (controls : κ → List Q) (few : ∀ k, (controls k).length ≤ 2) (apart : ∀ k l, target k ∉ controls l)
    (reads : ∀ k y y', (∀ q ∈ controls k, y q = y' q) → φ k y = φ k y') {f : (Q → Bool) → Q → Bool}
    (flips : ∀ y k, f y (target k) = xor (y (target k)) (φ k y)) (keeps : ∀ y t, (∀ k, target k ≠ t) → f y t = y t) :
    HasCircuit h (permute f : Action a b Q) (Fintype.card κ) := by
  classical
  let part (s : Finset κ) (y : Q → Bool) (t : Q) := if ∃ k ∈ s, target k = t then f y t else y t
  have all : part Finset.univ = f := by
    funext y t
    exact ite_eq_left_iff.2 fun none => (keeps y t fun k e => none ⟨k, Finset.mem_univ k, e⟩).symm
  suffices H : ∀ s, HasCircuit h (permute (part s) : Action a b Q) s.card from all ▸ H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [show part ∅ = id by funext y t; simp [part]]; exact hasCircuit_idle
  | insert k s new ih =>
    have step : part (insert k s) = fun y => flipIf (target k) (φ k) (part s y) := by
      funext y t
      have same : φ k (part s y) = φ k y := reads k _ _ fun q hq => ite_eq_right fun ⟨l, _, e⟩ => apart l k (e ▸ hq)
      rw [flipIf, same]
      by_cases e : t = target k
      · simp [e, part, inj.eq_iff, new, flips]
      · simp [part, e, Ne.symm e]
    have flip : Involutive (flipIf (target k) (φ k)) :=
      flipIf_involutive fun z v => reads k _ _ fun q hq => update_of_ne (fun e : q = target k => apart k k (e ▸ hq)) _ _
    have one : HasCircuit h (permute (flipIf (target k) (φ k)) : Action a b Q) 1 :=
      hasCircuit_gate (isGate_flipIf (controls k) (few k) (apart k k) (reads k)) fun _ => basisMap_mulVec_of_involutive flip
    rw [step, Finset.card_insert_of_notMem new, add_comm]
    exact one.andThen ih

open Classical in
/-- The function that a membership query computes. -/
def membership (o : Oracles a b) (x : Bits a) (_ : Unit) : Bool := decide (x ∈ o.S)

theorem hasCircuit_call [Fintype κ] {w : Fin a ⊕ κ ↪ Q} {f : Oracles a b → Bits a → κ → Bool} (i : Instruction a b Q)
    (cost : i.cost ⟨h, h, h⟩ = h) (plain : ∀ m, .apply (.access m) ≠ i)
    (op : ∀ o : Oracles a b, i.op o.O o.side o.S = onWires w (xorOracle (f o))) : HasCircuit h (call w f) h :=
  ⟨[i], by simp [cost], by simp [plain], fun o ψ => by
    rw [Program.op_cons, Program.op_nil, one_mul, op, onWires_xorOracle_eq]
    exact basisMap_mulVec_of_involutive (answer_involutive w (f o)) ψ⟩

theorem hasCircuit_query (w : Fin a ⊕ Fin b ↪ Q) : HasCircuit h (call w Oracles.O) h :=
  hasCircuit_call (.apply (.query w)) rfl (by simp) fun _ => rfl

theorem hasCircuit_sideQuery (w : Fin a ⊕ Fin b ↪ Q) : HasCircuit h (call w Oracles.side) h :=
  hasCircuit_call (.apply (.sideQuery w)) rfl (by simp) fun _ => rfl

theorem hasCircuit_test (w : Fin a ⊕ Unit ↪ Q) : HasCircuit h (call w membership : Action a b Q) h :=
  hasCircuit_call (.test w) rfl (by simp) fun _ => rfl

end OneWayToHiding.Line
