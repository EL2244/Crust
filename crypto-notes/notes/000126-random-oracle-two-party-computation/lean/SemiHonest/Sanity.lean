import SemiHonest.Vote.Simulators
import SemiHonest.Deterministic.Asymptotics
import SemiHonest.Memory.Statements
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Growth

/-!
# The hypotheses can be met by a protocol that relies on its oracle

A theorem that removes the oracle would say little if only protocols that ignore the oracle met its hypotheses, or if the number of
queries played no part in security. In the protocol below, Alice sends her input under a pad from the oracle, although Bob is to
learn nothing. It is private against few queries, and not against someone who reads the whole oracle. No protocol performs
oblivious transfer. A common coin then tests the definitions on a randomized task, for parties without memory and with it.
-/

noncomputable section
namespace SemiHonest.Sanity
open Classical Cryptography Shared

variable {X : Type} (Z : Type) [Fintype Z] [Nonempty Z] {w : ℕ} (write : X → Word w)

def xor (a b : Word w) : Word w := fun i => a i ^^ b i

theorem xor_xor (a : Word w) : Function.Involutive (xor a) := fun b => by ext i; simp [xor]

/-- Alice draws a point, and pads her input with the oracle's answer there. Both parties output `false`. -/
@[reducible] def padded : Protocol X X Bool Bool where
  Point := Z
  width := w
  Message := Word w
  messages := 1
  messages_pos := one_pos
  alice := { Tape := Z, tape := unif Z, say x s _ := .ask s fun pad => .ret (xor (write x) pad), output _ _ _ := .ret false }
  bob := { Tape := Unit, tape := .pure (), say _ _ _ := .ret default, output _ _ _ := .ret false }

/-- The function that reveals nothing. -/
abbrev nothing : X → X → Bool := fun _ _ => false

theorem padded_queries [Nonempty X] : (padded Z write).QueriesAtMost 1 ∧ ¬(padded Z write).QueriesAtMost 0 := by
  refine ⟨fun H t length => ?_, fun h => ?_⟩
  · obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 length
    simp [Party.asked]
  · simpa [Party.asked] using (h default [default] rfl).1 (Classical.arbitrary X) (Classical.arbitrary Z)

/-- The outputs are right for one constant function, and wrong for the other. -/
theorem padded_correct [Nonempty X] : (padded Z write).Correct .univ nothing nothing 0 ∧
    ¬(padded Z write).Correct .univ (fun _ _ => true) (fun _ _ => true) (1 / 2) := by
  refine ⟨fun x y _ => by simp [Protocol.execute, Law.pr_pure], fun h => ?_⟩
  have := h (Classical.arbitrary X) (Classical.arbitrary X) trivial
  norm_num [Protocol.execute, Law.pr_pure] at this

theorem bob_sees (x y : X) : (((padded Z write).execute x y).map fun e => (e.oracle, e.viewB)) =
    ((unif (Z → Word w)).bind fun H => (unif Z).map fun s => (H, H s)).map
      fun p => (p.1, ⟨y, (), [xor (write x) p.2], []⟩) := rfl

theorem padded_private (T : ℕ) : (padded Z write).Private .univ nothing nothing T (2 * T / Fintype.card Z) := by
  refine ⟨fun x y y' _ _ _ => .of_close (.of_eq rfl (by positivity)), fun x x' y _ _ _ => ?_⟩
  have uniform (x : X) : LookAlike T (T / Fintype.card Z) (((padded Z write).execute x y).map fun e => (e.oracle, e.viewB))
      (((unif (Z → Word w)).prod (unif (Word w))).map fun p => (p.1, ⟨y, (), [p.2], []⟩)) := by
    refine (((lookAlike_answer Z (Word w) T).map fun pad => (⟨y, (), [xor (write x) pad], []⟩ : (padded Z write).bob.View)).trans
      (.of_close (.of_eq (Law.ext' fun φ => ?_) le_rfl))).mono le_rfl (by simp)
    exact Law.ex_congr _ fun H => ex_unif_equiv (xor_xor (write x)).toPerm fun c => φ (H, ⟨y, (), [c], []⟩)
  exact ((uniform x).trans (uniform x').symm).mono le_rfl (le_of_eq (by ring))

/-- Bob reads the whole oracle, and looks for a pad that explains the message. -/
theorem padded_not_private {x x' : X} (ne : write x ≠ write x') (wide : 2 * Fintype.card Z ≤ 2 ^ w) :
    ¬(padded Z write).Private .univ nothing nothing (Fintype.card Z) (1 / 3) := fun h => by
  have cheap (t : List (Word w)) : HasQueries (fun H : Z → Word w => decide (∃ s, t = [xor (write x) (H s)])) (Fintype.card Z) :=
    ((HasQueries.pi fun z => .query z).map fun H : Z → Word w => decide (∃ s, t = [xor (write x) (H s)])).mono (by simp)
  choose D few runs using cheap
  have near := h.2 x x' x trivial trivial rfl (fun v => D v.transcript) fun _ => few _
  rw [bob_sees, bob_sees] at near
  simp only [Law.pr_map, Law.pr_bind, runs, decide_eq_true_eq, List.cons.injEq, and_true] at near
  have rare (s s' : Z) : ((unif (Z → Word w)).pr fun H => xor (write x') (H s) = xor (write x) (H s')) ≤ 1 / 2 ^ w := by
    obtain rfl | differ := eq_or_ne s s'
    · refine (Law.pr_eq_zero _ fun H e => ne (funext fun i => ?_)).trans_le (by positivity)
      have := congrFun e i
      simp only [xor] at this
      revert this
      cases write x i <;> cases write x' i <;> simp
    · rw [unif_fun, Law.pr_pi_update _ s']
      refine Law.ex_le_const _ fun H => ?_
      simp only [Function.update_self, Function.update_of_ne differ]
      refine (Law.pr_mono _ (E' := (· = xor (write x) (xor (write x') (H s)))) fun a e => ?_).trans (by simp [pr_unif_eq])
      rw [e, xor_xor]
  have always : ((unif (Z → Word w)).ex fun H => (unif Z).pr fun s => ∃ s', xor (write x) (H s) = xor (write x) (H s')) = 1 :=
    (Law.ex_congr _ fun H => Law.pr_eq_one _ fun s => ⟨s, rfl⟩).trans (Law.ex_const _ _)
  have seldom : ((unif (Z → Word w)).ex fun H => (unif Z).pr fun s => ∃ s', xor (write x') (H s) = xor (write x) (H s')) ≤ 1 / 2 := by
    refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun s => ((unif _).pr_exists_le_card_mul_const (rare s)).trans ?_)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, mul_comm]
    exact_mod_cast wide
  linarith [(abs_le.1 near).2]

/-- With a single point the pad is public: it hides the input from an observer who asks no query, but not from one who asks a single query. -/
theorem one_query_matters :
    (padded Unit fun (b : Bool) (_ : Fin 1) => b).Private .univ nothing nothing 0 0 ∧
      ¬(padded Unit fun (b : Bool) (_ : Fin 1) => b).Private .univ nothing nothing 1 (1 / 3) :=
  ⟨by simpa using padded_private Unit (fun (b : Bool) (_ : Fin 1) => b) 0,
    padded_not_private Unit _ (x := false) (x' := true) (fun e => by simpa using congrFun e 0) (by simp)⟩

/-- **The hypotheses of Theorem 8.2**, for any number of queries and any error, are met by a protocol that is not statistically
private. -/
theorem deterministic_hypotheses_met {n : ℕ} (hn : 1 ≤ n) (T : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ P : Protocol (Word n) (Word n) Bool Bool, P.messages = 1 ∧ P.QueriesAtMost 1 ∧ P.Correct .univ nothing nothing ε ∧
      P.Private .univ nothing nothing T ε ∧ ¬P.Private .univ nothing nothing (Nat.card P.Point) (1 / 3) := by
  obtain ⟨m, large⟩ := exists_nat_ge (2 * T / ε)
  let write (x : Word n) : Word (n + (m + 1)) := Fin.append x default
  refine ⟨padded (Fin (m + 1)) write, rfl, (padded_queries _ _).1, (padded_correct _ _).1.mono pos.le,
    (padded_private _ _ T).mono le_rfl ?_, ?_⟩
  · rw [div_le_comm₀ (by positivity) pos]
    exact large.trans (by simp)
  · rw [Nat.card_eq_fintype_card]
    refine padded_not_private _ write (x := fun _ => false) (x' := fun _ => true) (fun e => ?_) ?_
    · simpa only [write, Fin.append_left, Bool.false_eq_true] using congrFun e (Fin.castAdd _ ⟨0, hn⟩)
    · rw [Fintype.card_fin]
      calc 2 * (m + 1) ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 m.lt_two_pow_self
        _ = 2 ^ (m + 1) := pow_succ' 2 m |>.symm
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

/-- **The hypotheses of Theorem 9.1** are met by protocols that are not secure against `2 ^ κ` queries. -/
theorem short_hypotheses_met : Short (fun _ => Bool) ∧
    ∃ P : ∀ _ : ℕ, Protocol Bool Bool Bool Bool, Performs P (fun _ => evaluation nothing nothing) ∧
      ∀ κ, ¬(P κ).Secure (evaluation nothing nothing) (2 ^ κ) (1 / 6) := by
  refine ⟨⟨fun _ => ⟨inferInstance, inferInstance⟩, .const _⟩, fun κ => padded (Word κ) fun b (_ : Fin (κ + 1)) => b,
    ⟨⟨.const 1, PolyBounded.id.succ, _, .const 1, fun κ => (padded_queries _ _).1⟩, fun T poly =>
      ⟨_, Negligible.inv_two_pow.poly_mul ((PolyBounded.const 2).mul poly), fun κ => ?_⟩⟩, fun κ secure => ?_⟩
  · refine ((padded_private _ _ (T κ)).toSecure (padded_correct _ _).1).mono le_rfl (le_of_eq ?_)
    simp [div_eq_mul_inv]
  · refine padded_not_private (Word κ) (fun b (_ : Fin (κ + 1)) => b) (x := false) (x' := true)
      (fun e => by simpa using congrFun e 0) (by simp [pow_succ']) ?_
    exact secure.toPrivate.mono (by simp) (by norm_num)

/-- **Oblivious transfer is impossible**, as Impagliazzo and Rudich showed: Bob cannot learn the bit of his choice, of Alice's two,
while she learns nothing. -/
theorem no_oblivious_transfer :
    ¬PossibleWithOracle fun _ => evaluation (fun (_ : Bool × Bool) (_ : Bool) => ()) fun x c => cond c x.2 x.1 := fun ⟨P, performs⟩ => by
  have hR : PolyBounded fun κ => (P κ).messages := performs.1.1
  have hK : PolyBounded fun κ => (2 * (P κ).messages) ^ 39 + 100 := by fun_prop
  obtain ⟨κ, k, h⟩ := ((ComputesPrivately.of_performs performs).eventually hK).exists
  have core := Deterministic.noCore_of_protocol (P κ) h.one_le (Nat.le_floor (by norm_cast; gcongr; omega))
    (by gcongr; norm_cast; omega) h.few h.correct h.privacy
  simpa using (core (false, false) (false, true) false true rfl rfl).2

/-! ## A randomized task -/

/-- Both parties learn the same random bit. -/
def commonCoin : Task Unit Unit Bool Bool := fun _ _ => (unif Bool).map fun b => (b, b)

/-- Each party outputs the oracle's only bit if `shared` is set, and otherwise a coin of its own. -/
@[reducible] def toss (shared : Bool) : Protocol Unit Unit Bool Bool :=
  let party : Party Unit (Word 1) Unit Unit Bool :=
    { Tape := Bool, tape := unif Bool, say _ _ _ := .ret (), output _ r _ := .ask () fun v => .ret (if shared then v 0 else r) }
  { Point := Unit, width := 1, Message := Unit, messages := 1, messages_pos := one_pos, alice := party, bob := party }

/-- Security covers the joint distribution of the outputs: a bit from the oracle is a common coin, and two private coins are not. -/
theorem common_coin (T : ℕ) : (toss true).Secure commonCoin T 0 ∧ ¬(toss false).Secure commonCoin T (1 / 3) := by
  refine ⟨?_, fun h => ?_⟩
  · let e : Bool ≃ (Unit → Word 1) := ⟨fun b _ _ => b, fun H => H () 0, fun _ => rfl, fun H => by ext u i; rw [Subsingleton.elim i 0]⟩
    refine ⟨fun _ o => (unif Bool).map fun r => (e o, ⟨(), r, [()], [((), e o ())]⟩),
      fun _ o => (unif Bool).map fun r => (e o, ⟨(), r, [()], [((), e o ())]⟩), fun _ _ => ⟨?_, ?_⟩⟩ <;>
      refine .of_close (.of_eq (Law.ext' fun φ => (ex_unif_equiv e _).symm.trans (Law.ex_congr _ fun b => ?_)) le_rfl)
    · exact (unif Bool).ex_congr fun r => (unif Bool).ex_const (φ (e b, ⟨(), r, [()], [((), e b ())]⟩, b, b))
    · exact (unif Bool).ex_const ((unif Bool).ex fun r => φ (e b, ⟨(), r, [()], [((), e b ())]⟩, b, b))
  · have := (h.close_outputs () ()).pr_le fun o => o.1 ≠ o.2
    norm_num [Protocol.execute, commonCoin, Law.pr_pure, ex_unif_bool] at this

/-- Alice asks for the bit in her round. For her output she recalls it, or asks `again`. -/
@[reducible] def remembering (again : Bool) : Memory.Protocol Unit Unit Bool Bool where
  Point := Unit
  width := 1
  Message := Unit
  messages := 1
  messages_pos := one_pos
  alice :=
    { Tape := Unit, tape := .pure (), say _ _ _ := .ask () fun _ => .ret ()
      output _ _ u := if again then .ask () fun v => .ret (v 0) else .ret (u.answers.any (·.2 0)) }
  bob := { Tape := Unit, tape := .pure (), say _ _ _ := .ret (), output _ _ _ := .ask () fun v => .ret (v 0) }

/-- A party with memory can use what it remembers, and pays for a query that it repeats. -/
theorem memory_is_used (T : ℕ) : (remembering false).Secure commonCoin T 0 ∧
    (remembering false).QueriesAtMost 1 ∧ ¬(remembering true).QueriesAtMost 1 := by
  refine ⟨?_, fun H t length => ?_, fun h => ?_⟩
  · let e : Bool ≃ (Unit → Word 1) := ⟨fun b _ _ => b, fun H => H () 0, fun _ => rfl, fun H => by ext u i; rw [Subsingleton.elim i 0]⟩
    refine ⟨fun _ o => .pure (e o, (), (), [()], [((), e o ())]), fun _ o => .pure (e o, (), (), [()], [((), e o ())]),
      fun _ _ => ⟨?_, ?_⟩⟩ <;>
      refine .of_close (.of_eq (Law.ext' fun φ => (ex_unif_equiv e _).symm.trans (Law.ex_congr _ fun b => ?_)) le_rfl) <;>
      cases b <;> rfl
  · obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 length
    exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  · exact absurd ((h default [()] rfl).1 () ()) (by decide)

/-- Strings of `κ` bits are long inputs, and not short ones. -/
theorem long_not_short : Long Word ∧ ¬Short Word := by
  refine ⟨⟨fun _ => ⟨inferInstance, inferInstance⟩, PolyBounded.id.mono fun κ => by simp [Nat.log_pow]⟩, fun h => ?_⟩
  obtain ⟨κ, small, two⟩ := (((Negligible.inv_two_pow.poly_mul h.2).abs_le_inv_pow 1).and (Filter.eventually_ge_atTop 2)).exists
  have : (2 : ℝ) ≤ κ := by exact_mod_cast two
  simp [le_inv_comm₀ one_pos (by linarith : (0 : ℝ) < κ)] at small
  linarith

end SemiHonest.Sanity
