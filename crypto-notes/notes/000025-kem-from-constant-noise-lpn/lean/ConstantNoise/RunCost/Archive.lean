import ConstantNoise.RunCost.HashTable

/-! # The table of ciphertexts

A decapsulation query may cost only one comparison of two ciphertexts. So the query is compared where the attacker has
put it, with the stored ciphertext where it lies. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {α K C S : Type} [Bits α] [Bits K] [Format K] [Wired K] [Bits C] [Format C] [Wired C] [Bits S] [Format S] [Wired S]

/-! ## The attacker's arrays -/

/-- A routine that sees the attacker's query and a part of the simulation's state. -/
theorem IsPart.beside {σ τ : Type} [Store σ] [Store τ] {get : σ → τ} {set : σ → τ → σ} (h : IsPart get set) :
    IsPart (fun s : Port × σ => (s.1, get s.2)) fun s t => (t.1, set s.2 t.2) := by
  obtain ⟨slot, inj, cells, holds⟩ := h
  refine ⟨Sum.map id slot, Function.injective_id.sumMap inj, fun | .inl _ => fun _ _ => id | .inr z => cells z, ?_⟩
  intro src M s now
  obtain ⟨part, change⟩ := holds src _ _ now.2
  refine ⟨⟨now.1, part⟩, fun M' t same after => ⟨after.1, change _ _ (fun z other => same _ ?_) after.2⟩⟩
  rintro (_ | z')
  exacts [Sum.inl_ne_inr, fun e => other z' (Sum.inr_injective e)]

variable (K) in
/-- Read a value from the beginning of the attacker's query. -/
theorem updates_readPort : Updates (fun (port : Port) (_ : Unit) => (port, (ofBits port.content : K))) (bitLength K + 1) := by
  have shows : Place.Shows (.fixed () 0) (someOrder Unit) fun (port : Port) _ => port.content.take (bitLength K) :=
    fun _ M port _ _ (holds : M () [] = port.content) _ => by rw [Place.read, Tape.drop_zero, holds]
  have load : Updates (fun (port : Port) (_ : Unit) => (port, port.content.take (bitLength K))) (bitLength K + 1) := by
    refine (RoutineOn.load shows).of_consecutive.performs ?_ ?_ ?_ <;> simp [len_unit] <;> omega
  refine .of_program (load.map_proj (.of fun q => reread q.2)) le_rfl fun _ _ => ?_
  rw [← ofBits_str, reread_ofBits (by simp)]

theorem exists_flaggedOrder :
    ∃ order : Idx (Option S) ≃ Fin (1 + bitLength S), ∀ (o : Option S) j, flagged o (order j) = bit j o := by
  obtain ⟨order, bits⟩ := Wired.order (α := F2 × S)
  refine ⟨order, ?_⟩
  rintro (_ | x) (j | j)
  exacts [rfl, rfl, bits (1, x) (Sum.inl j), bits (1, x) (Sum.inr j)]

/-- An answer to the attacker is wired together from the value that it hands over. -/
theorem computes_flagged : Computes (fun o : Option S => clip (1 + bitLength S) (flagged o)) 0 := .result fun j => by
  obtain ⟨order, bits⟩ := exists_flaggedOrder (S := S)
  exact .inl ⟨order.symm j.1, funext fun o => by rw [← bits, Equiv.apply_symm_apply]; rfl⟩

/-! ## Archives -/

/-- Under a key `K`, a long string `C` with its secret `S`. -/
abbrev Archive (K C S : Type) : Type := K → Option (C × S)

namespace Archive

/-- An entry is kept in the format in which the attacker writes it. -/
abbrev asStrings : Store (Archive K C S) where
  Slot := Unit
  cells _ _ _ := True
  Holds _ M archive := ∀ key, ∀ i < 1 + bitLength (C × S), M () (toBits key) i = flagged (archive key) i

attribute [local instance high] asStrings

theorem updates_store [DecidableEq K] :
    Updates (fun (archive : Archive K C S) (p : K × Option (C × S)) => (Function.update archive p.1 p.2, ()))
      (2 * (bitLength K + bitLength (C × S)) + 3) := by
  obtain ⟨order, key⟩ := exists_shows_string (Archive K C S) K
  obtain ⟨order', bits⟩ := exists_flaggedOrder (S := C × S)
  have entry : (Place.input (bitLength K)).Shows (pairOrder order order')
      fun (_ : Archive K C S) p => (flagged p.2).take (1 + bitLength (C × S)) := fun _ _ _ p x _ input => funext fun i => by
    obtain ⟨j, rfl⟩ := order'.surjective i
    exact (input (Sum.inr j)).trans (bits _ j).symm
  refine (RoutineOn.store () 0 (key.fst order') entry (fun archive p => Function.update archive p.1 p.2) (fun _ _ _ => trivial)
    fun _ M archive p holds other i lt => ?_).of_consecutive.performs (by simp; omega) (by unfold_costs; omega)
  rw [← toBits_eq_ofFn]
  rcases eq_or_ne other p.1 with rfl | ne
  · exact (ite_eq_left ⟨rfl, rfl, Nat.zero_le _, by omega⟩).trans (by rw [Function.update_self, tape_take]; exact ite_eq_left lt)
  · exact (ite_eq_right fun h => ne (toBits_injective h.2.1)).trans (by rw [Function.update_of_ne ne]; exact holds other i lt)

section
variable {order : Idx K ≃ Fin (bitLength K)} {first count : ℕ} (le : first + count ≤ 1 + bitLength (C × S))
include le

omit [Bits C] [Wired C] [Bits S] [Wired S] in
theorem shows_entry (key : Place.Shows (.input 0) order fun (_ : Port × Archive K C S) key => (tape key).take (bitLength K)) :
    Place.Shows (.computed (Sum.inr ()) first (.input 0) (bitLength K)) order
      fun (s : Port × Archive K C S) key => ((flagged (s.2 key)).drop first).take count := fun src M s a x holds input => by
  rw [Place.read, key src M s a x holds input, ← toBits_eq_ofFn]
  exact funext fun i => holds.2 a _ (by omega)

omit [Bits C] [Wired C] [Bits S] [Wired S] in
/-- Read a part of an entry. -/
theorem updates_read : Updates (fun (s : Port × Archive K C S) key => (s, ((flagged (s.2 key)).drop first).take count))
    (2 * bitLength K + count + 1) := by
  obtain ⟨order, key⟩ := exists_shows_string (Port × Archive K C S) K
  exact (RoutineOn.load (shows_entry le key)).of_consecutive.performs (by simp; omega) (by unfold_costs; omega)

omit [Bits C] [Wired C] [Bits S] [Wired S] in
/-- Compare a part of the attacker's query with a part of an entry: add them, and test the sum. -/
theorem tests_equal (offset : ℕ) :
    Tests (fun (s : Port × Archive K C S) key => ∀ i < count, s.1.content (offset + i) = flagged (s.2 key) (first + i))
      (2 * bitLength K + 2 * count + 1) := by
  obtain ⟨order, key⟩ := exists_shows_string (Port × Archive K C S) K
  have query : Place.Shows (.fixed (Sum.inl ()) offset) order
      fun (s : Port × Archive K C S) _ => (s.1.content.drop offset).take count :=
    fun _ _ s _ _ holds _ => congrArg (fun x : Tape => (x.drop offset).take count) holds.1
  have add : Updates _ (2 * bitLength K + count + 1) :=
    (RoutineOn.compute (· + ·) query (shows_entry le key)).of_consecutive.performs (by simp; omega) (by unfold_costs; omega)
  refine .of_program (program% key =>
    let sum ← add at key
    let zero ← (hasCirc_eq_const (0 : Str count)).computes.updates at sum
    return zero) (by count_bits; omega) ?_
  simp [funext_iff, Fin.forall_iff, LinearBits.add_eq_zero]

end

omit [Bits C] [Wired C] [Bits S] [Wired S] in
/-- The check of a query against an entry, in terms of their bits. -/
theorem check_eq [LawfulFormat C] [LawfulFormat S] [DecidableEq C] (entry : Option (C × S)) (query : Tape) :
    (entry.bind fun entry => if entry.1 = ofBits query then some entry.2 else none) =
      if flagged entry 0 = 1 ∧ ∀ i < bitLength C, query i = flagged entry (1 + i) then
        some (reread (((flagged entry).drop (1 + bitLength C)).take (bitLength S)))
      else none := by
  rcases entry with _ | ⟨x, y⟩
  · exact (ite_eq_right fun h => zero_ne_one h.1).symm
  obtain ⟨one, string, secret⟩ : flagged (some (x, y)) 0 = 1 ∧ ofBits ((flagged (some (x, y))).drop 1) = x ∧
      ofBits ((flagged (some (x, y))).drop (1 + bitLength C)) = y := by
    have parts := ofBits_tape ((1 : F2), x, y)
    simp only [ofBits_prod, Prod.mk.injEq, Tape.drop_drop, bitLength_F2] at parts
    exact parts
  refine if_congr ?_ ?_ rfl
  · rw [ofBits_eq_iff] at string
    rw [eq_comm, ofBits_eq_iff, and_iff_right one]
    exact forall₂_congr fun i lt => by rw [← string i lt]; rfl
  · rw [← ofBits_str, reread_ofBits (by simp), secret]

/-- Release the secret if the attacker's query holds the stored string. -/
theorem updates_check [DecidableEq C] (offset : ℕ) :
    Updates (fun (s : Port × Archive K C S) key =>
        (s, (s.2 key).bind fun entry => if entry.1 = ofBits (s.1.content.drop offset) then some entry.2 else none))
      (2 * bitLength C + 6 * bitLength K + 2 * bitLength S + 10) := by
  have stored : Tests (fun (s : Port × Archive K C S) key => flagged (s.2 key) 0 = 1) (2 * bitLength K + 2) :=
    .of_program ((updates_read (first := 0) (count := 1) (by omega)).map_proj (.of fun q => q.2 0)) le_rfl fun _ _ => Iff.rfl
  have equal := tests_equal (K := K) (C := C) (S := S) (first := 1) (count := bitLength C) (by simp) offset
  have secret := updates_read (K := K) (C := C) (S := S) (first := 1 + bitLength C) (count := bitLength S) (by simp; omega)
  refine .of_program ((stored.and equal).branch (secret.map_proj (.of fun q => some (reread q.2))) (.result (.const none)))
    (by count_bits; rw [len_eq_bitLength]; omega) fun s key => ?_
  rw [check_eq, apply_ite (s, ·)]
  exact if_congr Iff.rfl rfl rfl

end Archive
end ConstantNoise
