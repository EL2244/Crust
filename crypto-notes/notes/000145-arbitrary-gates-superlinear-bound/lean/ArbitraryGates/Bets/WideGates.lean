import ArbitraryGates.Bets.Luck
import ArbitraryGates.Bets.Tables

/-! # Bet on the wide gates (Sections 2 and 7.1)

A gate is *wide* if it reads more than `q` bits. With `q * E` wires there are at most `E` wide gates, so we can bet on
their values. Each of the other gates has a table of `2 ^ q` entries, which `2 ^ q` copies of the circuit can share.

Nothing here is about sorting: any map with few wires has a lucky circuit. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Superlinear
set_option synthInstance.maxSize 4096
variable {ι κ : Type} {q E : ℕ}

/-! ## Removing the wide gates -/

/-- The gates that read more than `q` bits. -/
abbrev Wide (C : Circuit ι κ) (q : ℕ) : Type := {j : Fin C.size // q < (C.gate j).arity}

theorem few_wide_gates (C : Circuit ι κ) (wires : C.wires ≤ q * E) : Fintype.card (Wide C q) ≤ E := by
  have : Fintype.card (Wide C q) * (q + 1) ≤ C.wires := by
    rw [Fintype.card_subtype, card_filter, sum_mul, C.wires_eq_sum]
    exact sum_le_sum fun j _ => by split_ifs <;> omega
  exact Nat.le_of_mul_le_mul_right (c := q + 1) (by linarith) q.succ_pos

/-- The circuit in which the wide gates are constants. -/
def withBet (C : Circuit ι κ) (bet : Wide C q → Bool) : Circuit ι κ :=
  { C with gate := fun j =>
      ⟨(C.gate j).arity, if wide : q < (C.gate j).arity then fun _ => bet ⟨j, wide⟩ else (C.gate j).fn⟩ }

/-- If we win the bet, all gates keep their values. -/
theorem eval_withBet (C : Circuit ι κ) (q : ℕ) (x : ι → Bool) :
    (withBet C fun j : Wide C q => C.value x j).eval x = C.eval x := by
  have same : (withBet C fun j : Wide C q => C.value x j).value x = C.value x := Circuit.value_unique _ x fun j => by
    dsimp only [withBet]
    split_ifs
    exacts [rfl, C.value_eq x j]
  funext k
  rw [Circuit.eval_eq, Circuit.wire, same, Circuit.eval_eq]
  rfl

/-! ## Rebuilding the other gates -/

/-- The copies of a narrow gate look up its table together. A gate without wires is a constant, and costs nothing. -/
theorem hasCirc_copies_of_gate (g : Gate) (narrow : g.arity ≤ q) :
    HasCirc (copies (Word q) g.fn) (g.arity * (2 ^ q * lookupGates q)) := by
  obtain ⟨r, fn⟩ := g
  rcases r.eq_zero_or_pos with rfl | pos
  · exact (IsProj.const fun _ => fn Fin.elim0).hasCirc.congr fun x => funext fun u =>
      congrArg fn (funext fun a => a.elim0)
  · exact (hasCirc_fixed_table fn (by simpa using narrow)).mono (Nat.le_mul_of_pos_left _ pos)

/-- Values are computed one after another, each from the input and the earlier ones. The sizes add up. -/
theorem hasCirc_in_order {α β : Type} [Bits α] [Bits β] [Inhabited β] {m : ℕ} {value : α → Fin m → β} {s : Fin m → ℕ}
    {step : Fin m → α × (Fin m → β) → β} (each : ∀ j, HasCirc (step j) (s j))
    (right : ∀ x j known, (∀ i < j, known i = value x i) → step j (x, known) = value x j) :
    HasCirc value (∑ j, s j) := by
  suffices ∀ n ≤ m, HasCirc (fun x (j : Fin m) => if j.val < n then value x j else default)
      (∑ j ∈ univ.filter fun j => j.val < n, s j) by simpa using this m le_rfl
  intro n le
  induction n with
  | zero => exact (IsProj.const fun _ => default).hasCirc
  | succ n ih =>
    let j : Fin m := ⟨n, le⟩
    have new (i : Fin m) : i.val < n + 1 ↔ i = j ∨ i.val < n := by simp only [Fin.ext_iff, j]; omega
    have store := (IsProj.update j IsProj.id.fst.snd IsProj.id.snd).comp_circ (Circ.id.prodMk (each j))
    refine (((ih (by omega)).share store).congr fun x => funext fun i => ?_).mono ?_
    · by_cases same : i = j
      · rw [same, Function.update_self, ite_eq_left n.lt_succ_self]
        exact (right x j _ fun i earlier => ite_eq_left earlier).symm
      · simp only [Function.update_of_ne same, new, same, false_or]
    · rw [show univ.filter (fun i : Fin m => i.val < n + 1) = insert j (univ.filter fun i => i.val < n) by
        ext; simp [new], sum_insert (by simp [j])]
      omega

variable [Finite ι] [Finite κ]

/-- Copies of a circuit are evaluated gate by gate. -/
theorem hasCirc_copies_of_circuit {U : Type} [Finite U] (C : Circuit ι κ) {s : Fin C.size → ℕ}
    (each : ∀ j, HasCirc (copies U (C.gate j).fn) (s j)) : HasCirc (copies U C.eval) (∑ j, s j) := by
  have read {I : Type} [Finite I] (source : I → Source ι C.size) :
      IsProj fun (p : (U → ι → Bool) × (Fin C.size → U → Bool)) u a => (source a).value (p.1 u) fun j => p.2 j u :=
    IsProj.pi fun u => IsProj.pi fun a => by cases source a <;> simp only [Source.value] <;> fun_prop
  have values : HasCirc (fun (x : U → ι → Bool) j u => C.value (x u) j) (∑ j, s j) := by
    refine hasCirc_in_order (fun j => (each j).comp_proj (read (C.arg j))) fun x j known earlier => funext fun u => ?_
    refine (congrArg (C.gate j).fn (funext fun a => ?_)).trans (C.value_eq (x u) j).symm
    dsimp only
    rcases source : C.arg j a with _ | _ | i
    exacts [rfl, rfl, congrFun (earlier i (C.acyclic _ _ _ source)) u]
  exact (values.share ((read C.out).hasCirc (s := 0))).congr fun x => funext₂ fun u k => C.eval_eq (x u) k

theorem hasCirc_copies_withBet (C : Circuit ι κ) (bet : Wide C q → Bool) :
    HasCirc (copies (Word q) (withBet C bet).eval) (C.wires * (2 ^ q * lookupGates q)) := by
  rw [C.wires_eq_sum, sum_mul]
  refine hasCirc_copies_of_circuit (withBet C bet) fun j => ?_
  by_cases wide : q < (C.gate j).arity
  · exact (IsProj.const fun _ => bet ⟨j, wide⟩).hasCirc.congr fun x => funext fun u => congrFun (dite_eq_left wide) _
  · exact hasCirc_copies_of_gate ((withBet C bet).gate j) (Nat.le_of_not_lt wide)

/-- **The bet on the wide gates.** In each of `2 ^ q` copies it takes O(q³) gates for each wire, and bets on `E`
bits. -/
theorem HasWires.lucky {α β : Type} [Bits α] [Finite α] [Nonempty α] [Strings β] {f : α → β}
    (h : HasWires f (q * E)) : Lucky (copies (Word q) f) (q * E * (2 ^ q * lookupGates q)) (2 ^ q * E) := by
  obtain ⟨C, wires, computes⟩ := h
  have few : Fintype.card (Wide C q → Bool) ≤ 2 ^ E := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right two_pos (few_wide_gates C wires)
  have lucky := Lucky.of_bets (fun bet : Wide C q → Bool => (withBet C bet).eval) few
    (fun x => ⟨_, (eval_withBet C q _).trans (computes x)⟩)
    fun bet => .of_circuit ((hasCirc_copies_withBet C bet).mono (Nat.mul_le_mul_right _ wires))
  simpa only [card_word, Nat.add_zero] using lucky

end ArbitraryGates
