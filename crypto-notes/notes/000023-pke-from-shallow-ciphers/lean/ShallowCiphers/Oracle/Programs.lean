import ShallowCiphers.Oracle.Join

/-! # Circuits apart from their oracle

A circuit may depend on the random oracle, so the proofs take a union bound over all circuits of size Z. For this a
circuit is written as a *program* of Z instructions, which makes sense before the oracle is drawn. There are
2^poly(Z) programs, each makes at most Z queries, and each looks at few input bits. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

/-! ## Programs -/

/-- A register holds an input bit, a constant, or the value of a gate. -/
abbrev Register (α : Type) [Bits α] (Z : ℕ) : Type := (Idx α ⊕ F2) ⊕ Fin Z

/-- A gate applies an operation to two registers, or the oracle to a list of registers, each negated or not. -/
abbrev Gate (α : Type) [Bits α] (Z : ℕ) : Type :=
  (F2 → F2 → F2) × Register α Z × Register α Z ⊕ Σ l : Fin Z, Fin l → Register α Z × F2

/-- A program has Z instructions, each of which writes the value of a gate into a register. It also names a register for
each output bit. -/
def Program (α β : Type) [Bits α] [Bits β] (Z : ℕ) : Type := (Fin Z → Register α Z × Gate α Z) × (Idx β → Register α Z)

variable {α β : Type} [Bits α] [Bits β] {Z n : ℕ}

local instance : DecidableEq (Idx α) := Classical.decEq _
instance : Fintype (Gate α Z) := instFintypeSum _ _
instance : Fintype (Program α β Z) := instFintypeProd _ _

def Gate.value (R : Short Z → F2) (memory : Register α Z → F2) : Gate α Z → F2
  | .inl (op, a, b) => op (memory a) (memory b)
  | .inr ⟨l, q⟩ => R ⟨l, fun i => memory (q i).1 + (q i).2⟩

/-- The registers after the instructions p, of which `p 0` is the last. -/
def memoryAfter (R : Short Z → F2) (x : α) : {n : ℕ} → (Fin n → Register α Z × Gate α Z) → Register α Z → F2
  | 0, _ => Sum.elim (wire · x) 0
  | _ + 1, p => Function.update (memoryAfter R x (Fin.tail p)) (p 0).1 (Gate.value R (memoryAfter R x (Fin.tail p)) (p 0).2)

/-- The output on x, when the oracle gives the answers R. -/
def Program.run [Nonempty β] (C : Program α β Z) (R : Short Z → F2) (x : α) : β :=
  Classical.epsilon fun y => bits y = fun j => memoryAfter R x C.1 (C.2 j)

/-! ## Every circuit has a program -/

/-- After some n instructions each wire in S is an input, a constant, or in one of the first n other registers. -/
private def Stored (R : Short Z → F2) (n : ℕ) (S : Set (α → F2)) : Prop :=
  ∃ p : Fin n → Register α Z × Gate α Z, ∀ w ∈ S,
    ∃ r : Register α Z, (∀ j, r = .inr j → j.1 < n) ∧ ∀ x, memoryAfter R x p r = w x

/-- One more instruction stores a function of registers that hold wires of S. -/
private theorem Stored.insert {R : Short Z → F2} {S : Set (α → F2)} {w : α → F2} (h : Stored R n S) (room : n < Z)
    (gate : ∀ place : ∀ v ∈ S, Register α Z, ∃ g : Gate α Z,
      ∀ x memory, (∀ v mem, memory (place v mem) = v x) → Gate.value R memory g = w x) :
    Stored R (n + 1) (insert w S) := by
  obtain ⟨p, stored⟩ := h
  choose place early holds using stored
  obtain ⟨g, computes⟩ := gate place
  refine ⟨Fin.cons (.inr ⟨n, room⟩, g) p, ?_⟩
  rintro v (rfl | mem)
  · refine ⟨.inr ⟨n, room⟩, by rintro _ ⟨⟩; exact n.lt_succ_self, fun x => ?_⟩
    simpa [memoryAfter] using computes x _ fun v mem => holds v mem x
  · refine ⟨place v mem, fun j e => (early v mem j e).trans n.lt_succ_self, fun x => ?_⟩
    have other : place v mem ≠ .inr ⟨n, room⟩ := fun e => lt_irrefl n (early v mem _ e)
    simpa [memoryAfter, Function.update_of_ne other] using holds v mem x

private theorem Stored.wait {R : Short Z → F2} {S : Set (α → F2)} (h : Stored R n S) :
    ∀ k, n + k ≤ Z → Stored R (n + k) S
  | 0, _ => h
  | k + 1, room =>
    let ⟨p, stored⟩ := (h.wait k (by omega)).insert (w := fun _ => 0) (by omega) fun _ =>
      ⟨.inl (fun _ _ => 0, .inl (.inr 0), .inl (.inr 0)), fun _ _ _ => rfl⟩
    ⟨p, fun w mem => stored w (.inr mem)⟩

private theorem stored_of_wires {O : Oracle} {S : Set (α → F2)} (h : AddGatesWith O.gates (inputs α) n S)
    (room : n ≤ Z) : Stored (O.below Z) n S := by
  induction h with
  | start =>
    refine ⟨nofun, fun w mem => ?_⟩
    obtain ⟨r, rfl⟩ := mem_inputs_iff.1 mem
    exact ⟨.inl r, nofun, fun _ => rfl⟩
  | gate op _ ha hb ih =>
    exact (ih (by omega)).insert (by omega) fun place =>
      ⟨.inl (op, place _ ha, place _ hb), fun x memory holds => by simp only [Gate.value, holds]⟩
  | extra _ l _ _ negated _ isQuery hq ih =>
    obtain ⟨rfl, rfl⟩ := isQuery
    rw [Nat.add_comm 1 l]
    exact ((ih (by omega)).wait l (by omega)).insert (by omega) fun place =>
      ⟨.inr ⟨⟨l, by omega⟩, fun i => (place _ (hq i), negated i)⟩,
        fun x memory holds => by simp only [Gate.value, holds, Oracle.below]⟩

theorem Oracle.HasCirc.exists_program [Nonempty β] [Faithful β] {O : Oracle} {f : α → β} (h : O.HasCirc f Z) :
    ∃ C : Program α β Z, C.run (O.below Z) = f := by
  obtain ⟨n, size, S, wires, out⟩ := h
  have all := (stored_of_wires wires size).wait (Z - n) (by omega)
  rw [Nat.add_sub_cancel' size] at all
  obtain ⟨p, stored⟩ := all
  choose place _ holds using fun j => stored _ (out j)
  refine ⟨(p, place), funext fun x => ?_⟩
  simp only [Program.run, holds]
  exact Faithful.inj (Classical.epsilon_spec (p := fun y => bits y = bits (f x)) ⟨f x, rfl⟩)

/-! ## What a program looks at -/

private theorem hasQueries_memory (x : α) (p : Fin n → Register α Z × Gate α Z) :
    HasQueries (fun R => memoryAfter R x p) n := by
  induction n with
  | zero => exact .const _
  | succ n ih =>
    have gate (memory : Register α Z → F2) : ∀ g : Gate α Z, HasQueries (fun R => Gate.value R memory g) 1
      | .inl (_, _, _) => .const _
      | .inr ⟨_, _⟩ => .query _
    exact (ih (Fin.tail p)).bind fun memory => (gate memory (p 0).2).map (Function.update memory (p 0).1)

/-- A program asks at most Z queries. -/
theorem Program.hasQueries [Nonempty β] (C : Program α β Z) (x : α) : HasQueries (fun R => C.run R x) Z :=
  (hasQueries_memory x C.1).map fun memory => Classical.epsilon fun y : β => bits y = fun j => memory (C.2 j)

private theorem Gate.exists_arguments (g : Gate α Z) : ∃ arguments : Finset (Register α Z), arguments.card ≤ Z + 2 ∧
    ∀ R, DependsOn (Gate.value R · g) arguments := by
  classical
  rcases g with ⟨op, a, b⟩ | ⟨l, q⟩
  · exact ⟨{a, b}, Finset.card_le_two.trans (by omega), fun _ _ _ same => by
      simp only [Gate.value, same a (by simp), same b (by simp)]⟩
  · exact ⟨Finset.univ.image fun i => (q i).1, Finset.card_image_le.trans (by simp; omega), fun _ _ _ same => by
      simp only [Gate.value, fun i => same (q i).1 (by simp)]⟩

/-- Going back through the instructions, the final values of some registers depend on few initial values. -/
private theorem exists_sources (p : Fin n → Register α Z × Gate α Z) (targets : Finset (Register α Z)) :
    ∃ sources : Finset (Idx α), sources.card ≤ n * (Z + 2) + targets.card ∧ ∀ R (x x' : α),
      (∀ i ∈ sources, bit i x = bit i x') → ∀ r ∈ targets, memoryAfter R x p r = memoryAfter R x' p r := by
  classical
  induction n generalizing targets with
  | zero =>
    refine ⟨Finset.univ.filter fun i => .inl (.inl i) ∈ targets, ?_, ?_⟩
    · exact le_add_left (Finset.card_le_card_of_injOn (fun i => .inl (.inl i)) (fun i mem => by simpa using mem)
        fun _ _ _ _ e => by simpa using e)
    · rintro R x x' same ((i | _) | _) mem
      exacts [same i (by simpa using mem), rfl, rfl]
  | succ n ih =>
    obtain ⟨arguments, few, enough⟩ := Gate.exists_arguments (p 0).2
    obtain ⟨sources, card, before⟩ := ih (Fin.tail p) (arguments ∪ targets)
    have := Finset.card_union_le arguments targets
    refine ⟨sources, by rw [Nat.succ_mul]; omega, fun R x x' same r mem => ?_⟩
    simp only [memoryAfter, Function.update_apply, before R x x' same r (by simp [mem]),
      enough R fun r mem => before R x x' same r (Finset.mem_union_left _ mem)]

/-- A program looks at few input bits, and their positions are fixed. -/
theorem Program.exists_inputs [Nonempty β] (C : Program α β Z) : ∃ used : Finset (Idx α),
    used.card ≤ Z * (Z + 2) + len β ∧ ∀ R (x x' : α), (∀ i ∈ used, bit i x = bit i x') → C.run R x = C.run R x' := by
  obtain ⟨used, few, enough⟩ := exists_sources C.1 (Finset.univ.image C.2)
  refine ⟨used, few.trans (Nat.add_le_add_left (Finset.card_image_le.trans card_idx.le) _), fun R x x' same => ?_⟩
  simp only [Program.run, fun j => enough R x x' same (C.2 j) (by simp)]

/-! ## The number of programs -/

theorem Program.card_le : Fintype.card (Program α β Z) ≤ (len α + 2 + Z) ^ ((2 * Z + 8) * Z + len β) := by
  have registers : Fintype.card (Register α Z) = len α + 2 + Z := by simp [card_idx]
  have large : 2 + Z ≤ len α + 2 + Z := by omega
  generalize len α + 2 + Z = W at registers large
  have power {i j : ℕ} (le : i ≤ j) : W ^ i ≤ W ^ j := Nat.pow_le_pow_right (by omega) le
  have queries (l : Fin Z) : (W * 2) ^ l.1 ≤ W ^ (2 * Z + 6) :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans ((pow_mul W 2 l).ge.trans (power (by omega)))
  have gates : Fintype.card (Gate α Z) ≤ W ^ (2 * Z + 7) :=
    calc Fintype.card (Gate α Z) = 2 ^ 4 * (W * W) + ∑ l : Fin Z, (W * 2) ^ l.1 := by
          rw [Fintype.card_sum, Fintype.card_sigma]
          simp only [Fintype.card_fun, Fintype.card_prod, registers, Fintype.card_fin, ZMod.card, ← pow_mul]
      _ ≤ W ^ 4 * (W * W) + ∑ _l : Fin Z, W ^ (2 * Z + 6) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 4))
            (Finset.sum_le_sum fun l _ => queries l)
      _ = W ^ 6 + Z * W ^ (2 * Z + 6) := by simp; ring
      _ ≤ W * W ^ (2 * Z + 6) := by nlinarith [power (show 6 ≤ 2 * Z + 6 by omega), Nat.zero_le (W ^ (2 * Z + 6))]
      _ = W ^ (2 * Z + 7) := by ring
  calc Fintype.card (Program α β Z) = (W * Fintype.card (Gate α Z)) ^ Z * W ^ len β := by
        refine (Fintype.card_prod _ _).trans ?_
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, registers, Fintype.card_fin, card_idx]
    _ ≤ (W * W ^ (2 * Z + 7)) ^ Z * W ^ len β := by gcongr
    _ = _ := by rw [← pow_succ', ← pow_mul, ← pow_add]

end ShallowCiphers
