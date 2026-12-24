import Shared.Complexity.Definitions.Classes
import Shared.Complexity.Machines.Simulation
import Shared.Complexity.Machines.Terms
import Shared.Complexity.PolyTime.Calculus.Parse

/-! Polynomial time on Turing machines is polynomial time in the calculus. -/

noncomputable section

namespace Complexity

universe u

theorem codeLength_eq {β : Type} [Coded β] (b : β) : codeLength b = (enc b).size := Tree.length_word _

theorem codeLength_pos {β : Type} [Coded β] (b : β) : 0 < codeLength b := codeLength_eq b ▸ Tree.size_pos _

theorem encode_injective {β : Type} [Coded β] : Function.Injective (encode : β → List Bool) :=
  Tree.word_injective.comp enc_injective

section
variable {α : Type u} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a}

@[ptime] protected theorem PTime.encode (h : PTime e f) : PTime e fun a => encode (f a) := PTree.word h

/-- A value is recovered from its code. -/
theorem PTime.of_encode (h : PTime e fun a => encode (f a)) : PTime e f :=
  (PTree.parse h).fst.congr fun a => by
    rw [← List.append_nil (encode (f a)), encode, Tree.parse_word_append]
    rfl

@[ptime] protected theorem PTime.codeLength (h : PTime e f) : PTime e fun a => codeLength (f a) := h.encode.length

@[ptime] protected theorem PTime.poly {n : α → ℕ} (c : ℕ) (h : PTime e n) : PTime e fun a => poly c (n a) :=
  (h.powConst c).addNat (.const c)

/-- A machine that works on plain strings. -/
theorem PTime.exists_machine {x y : α → List Bool} (h : PTime (fun a => enc (x a)) y) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ a, M.Outputs (x a) (y a) (((x a).length + 2) ^ c) := by
  obtain ⟨t, s, hs, ev⟩ := h
  obtain ⟨M, _, time, _⟩ := t.exists_machine
  have len : PBound (fun a => enc ((x a).length + 2)) fun a => (x a).length + 2 := PTime.pbound PTree.self
  have steps : PBound (fun a => enc ((x a).length + 2)) s :=
    hs.pull_of_size id (((PBound.const 4).mul len).of_le fun a => (Tree.size_ofBits_le (x a)).trans (by omega))
  obtain ⟨c, hc⟩ := ((PBound.const 1000).mul ((len.add steps).pow 2)).exists_le_pow fun _ => Nat.le_add_left ..
  exact ⟨M, c, fun a => (time _ _ _ (ev a)).mono
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)).trans (hc a))⟩

end

variable {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a}

/-- **The calculus is sound and complete for polynomial time.** -/
theorem polyTime_iff_ptime : PolyTime f ↔ PTime enc f := by
  constructor
  · rintro ⟨M, c, h⟩
    exact .of_encode (TuringMachine.ptime_of_outputs PTime.self.encode (PTime.self.codeLength.succ.pbound.pow c) h)
  · rintro ⟨t, s, hs, ev⟩
    obtain ⟨M, h⟩ := t.exists_machine_word
    obtain ⟨c, hc⟩ := (PBound.const 200).mul ((PBound.size.add hs).pow 2)
    exact ⟨M, c, fun a => (h _ _ _ (ev a)).mono (by simpa only [codeLength_eq] using hc a)⟩

theorem polyDecidable_iff_pdec {A : Set α} : PolyDecidable A ↔ PDec enc (· ∈ A) := polyTime_iff_ptime

theorem PolyTime.ptime (h : PolyTime f) : PTime enc f := polyTime_iff_ptime.1 h
theorem PTime.polyTime (h : PTime enc f) : PolyTime f := polyTime_iff_ptime.2 h
theorem PolyDecidable.pdec {A : Set α} (h : PolyDecidable A) : PDec enc (· ∈ A) := polyDecidable_iff_pdec.1 h
theorem PDec.polyDecidable {A : Set α} (h : PDec enc (· ∈ A)) : PolyDecidable A := polyDecidable_iff_pdec.2 h

/-- For maps on strings, it makes no difference whether the machine is given the string or its code. -/
theorem polyTime_iff_outputs {g : List Bool → List Bool} :
    PolyTime g ↔ ∃ (M : TuringMachine) (c : ℕ), ∀ x, M.Outputs x (g x) ((x.length + 2) ^ c) :=
  ⟨fun h => PTime.exists_machine (x := fun x => x) h.ptime, fun ⟨_, c, h⟩ =>
    (TuringMachine.ptime_of_outputs .self ((PTime.self.length.pbound.add (.const 2)).pow c) h).polyTime⟩

theorem add_two_pow_le (n c : ℕ) : (n + 2) ^ c ≤ 3 ^ c * n ^ c + 3 ^ c := by
  rcases n.eq_zero_or_pos with rfl | pos
  · exact (Nat.pow_le_pow_left (by decide) c).trans (Nat.le_add_left ..)
  · exact ((Nat.pow_le_pow_left (by omega) c).trans_eq (Nat.mul_pow 3 n c)).trans (Nat.le_add_right ..)

theorem mem_P_iff {L : Lang} : L ∈ P ↔ PolyDecidable L := by
  classical
  rw [polyDecidable_iff_pdec]
  constructor
  · rintro ⟨k, M, c, h⟩
    have out : PTime enc fun x => [decide (x ∈ L)] := TuringMachine.ptime_of_outputs .self
      (((PBound.const c).mul (PTime.self.length.pbound.pow k)).add (.const c)) h
    exact (PDec.eq out (.const [true])).congr fun x => by simp
  · intro h
    obtain ⟨M, c, hM⟩ := PTime.exists_machine (x := fun x => x) (y := fun x => [decide (x ∈ L)]) (.cons h .nil)
    exact ⟨c, M, 3 ^ c, fun x => (hM x).mono (add_two_pow_le ..)⟩

/-- A map computed in polynomial time agrees on codes with one that is defined on all strings. -/
theorem PolyTime.exists_total (h : PolyTime f) :
    ∃ g : List Bool → List Bool, PolyTime g ∧ ∀ a, g (encode a) = encode (f a) :=
  let ⟨M, c, h⟩ := h
  ⟨fun x => (M.result x ((x.length + 1) ^ c)).getD [], PTime.polyTime (by ptime), fun a =>
    congrArg (Option.getD · []) (TuringMachine.result_eq_some.2 (h a))⟩

/-- An unbounded search: one machine halts exactly on the codes of those `a` for which some number passes the test. -/
theorem isEnumerable_of_pdec {R : α → ℕ → Prop} (h : PDec (enc : α × ℕ → Tree) fun p => R p.1 p.2) :
    IsEnumerable {a | ∃ n, R a n} := by
  classical
  have start : PTime (fun a : α => enc (encode a)) fun a => (a, 0) := (PTime.of_encode PTree.self).pair (.const 0)
  have next : PTime (enc : α × ℕ → Tree) fun p => (p.1, p.2 + 1) := by ptime
  obtain ⟨init, _, _, evi⟩ := start
  obtain ⟨f, _, _, evf⟩ := next
  obtain ⟨c, _, _, evc⟩ := PTime.decide h.not
  obtain ⟨M, hM⟩ := Term.exists_loop_machine init c f
  refine ⟨M, fun a => ?_⟩
  have run (n) (none : ∀ i < n, ¬R a i) := hM (encode a) (fun i => enc (a, i)) n ⟨_, evi a⟩ fun i hi =>
    ⟨⟨_, _, evc (a, i), by simpa [enc_bool_eq_nil] using none i hi⟩, _, evf (a, i)⟩
  constructor
  · intro ex
    have stop := evc (a, Nat.find ex)
    simp only [Nat.find_spec ex, not_true_eq_false, decide_false] at stop
    exact ⟨[], (run _ fun i => Nat.find_min ex).1 ⟨_, stop⟩⟩
  · rintro ⟨y, t, out⟩
    by_contra no
    have : (enc a).size + (enc t).size + 1 ≤ t := (run t fun i _ hi => no ⟨i, hi⟩).2 y t out
    rw [size_enc_nat] at this
    omega

end Complexity
