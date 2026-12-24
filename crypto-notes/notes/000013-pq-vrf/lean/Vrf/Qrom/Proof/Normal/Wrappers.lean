import Vrf.Qrom.Statement.Wrappers
import Vrf.Qrom.Witness.NormalHolds
import Vrf.Core.Proof.Lifts
import Vrf.Core.Proof.Tables
/-! # Pins of the wrappers of the normal form, and counts for its smaller reductions -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Code)
open Common hiding right map_bind
open Witness (zero_of)
theorem verifies : Verifies := fun Q R S => by
  refine ⟨fun X pk x => ⟨fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ _ => rfl, fun Γ E x a => ?_⟩
  simp only [Scheme.gapAt, Scheme.fails, bind_map_left, Sum.elim_inl]
  refine congrArg _ (bind_congr fun k => bind_congr fun y => bind_congr fun r => ?_)
  cases r.1.1 <;> rfl
theorem classes : Classes := by
  refine ⟨fun _ h => h, fun _ h => h, fun _ _ _ _ _ _ h => tabled_beside h _,
    fun _ _ _ _ => Core.Proof.whole_tabled (Core.Proof.whole_table ..) _, fun Q X R S n plain corrupt asked m =>
    ⟨fun h => ⟨fun k c s => ⟨rfl, Nat.succ_pos _, fun u => Prover.plain_marks (fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) (h ..)⟩, fun _ p => p.elim⟩, fun h k => ⟨fun c => ?_⟩⟩⟩
  exact lt_irrefl 0 (h.1 (fun i => (k i).1) c fun i => ((k i).2, (k i).2)).2.1
theorem leaves_all {Q α β : Type} {R : Q → Type} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := Hop.leaves_bind (Hop.leaves_true _) fun a _ => h a
theorem leaves_aside {Q Z α : Type} {R : Q → Type} {V : Z → Type} {P : α → Prop} {ν : (z : Z) → PMF (V z)} {p : Prog _ (Two R V) α}
    (h : Leaves P p) : Leaves P (aside ν p) := Hop.leaves_bind (leaves_serve h _ _) fun _ h => h
theorem each_pure {Q α : Type} {R : Q → Type} : ∀ (n) (f : Fin n → α), each n (fun i => (pure (f i) : Prog Q R α)) = pure f
  | 0, f => congrArg pure (Subsingleton.elim ..)
  | n + 1, f => by simp only [each, pure_bind, each_pure n]; exact congrArg _ (Fin.cons_self_tail f)
theorem terms : Terms := fun Q J Y R E => by
  refine ⟨fun En S name h => ⟨zero_of _ (Hop.leaves_map _ fun _ u => u (h _)), fun M η => zero_of _ (leaves_aside (leaves_all fun y u => u (h _)))⟩,
    fun S _ _ _ _ n r fake => ?_, fun N S μ m χ => ⟨fun A => zero_of _ (leaves_all fun _ => leaves_all fun r => ?_), rfl⟩⟩
  · rw [weak, zero_of, zero_of, sub_zero, abs_zero]
    · exact leaves_all fun _ => leaves_all fun _ => leaves_all fun _ => id
    · exact leaves_all fun _ => leaves_all fun _ => leaves_all fun _ => id
  · obtain ⟨p, _ | f⟩ := r
    · exact id
    dsimp only [Verifier.late, Option.elim]
    split_ifs with u
    · rw [each_pure]; exact fun v => v u
    · exact id
theorem guessed : Guessed := fun Q J Y En R S cell name k => by
  refine ⟨fun e v h => ?_, fun j v h => ?_, fun _ => rfl, fun _ => rfl⟩
  · have u : ∃ e', name k e' = name k e := ⟨e, rfl⟩
    simp only [guess, owner, dif_pos u, Option.map_some, h u.choose_spec]
  · simp only [guess, owner, dif_neg (show ¬ ∃ e, name k e = j from h), Option.map_none]
theorem logs : Logs := fun _ _ => ⟨fun _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Bool.false_or _, fun _ _ => ⟨Bool.false_or _, Bool.false_or _⟩⟩⟩
theorem shows : Shows := ⟨fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩,
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩⟩
theorem passes : Passes := fun _ _ _ _ _ => ⟨fun _ _ _ name _ _ _ k _ => ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun z => ⟨rfl, rfl, fun h => by
    simp only [toChecks, owner, dif_neg (show ¬ ∃ e, name k e = z.1 from h)]; rfl⟩, fun _ _ => rfl⟩,
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => ⟨rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩⟩
theorem lists : Lists := fun Q J Y N R S μ m χ => by
  have len {α : Type} (f : Fin m → Option α) : ((List.finRange m).filterMap f).length ≤ m :=
    (List.length_filterMap_le ..).trans List.length_finRange.le
  refine ⟨fun A => leaves_aside (leaves_all fun _ => leaves_all ?_), fun code A => leaves_aside (leaves_all fun _ => leaves_all ?_),
    fun A h => leaves_aside (leaves_all fun _ => Hop.leaves_bind (leaves_serve h _ _) fun _ h => h)⟩
  all_goals (rintro ⟨p, _ | f⟩; exacts [Nat.zero_le _, len _])
theorem guesserCalls : GuesserCalls := fun Q J Y En R S W cell name μ E _ A N k => by
  have key {o m} (h : ∀ c s, Law.Calls (Sum.elim m fun _ => false) ((guesser W cell name μ).host c s) (o c).toNat) (hA : Law.Calls o (A k) N) :
      Law.Calls m ((guesser W cell name μ).run A k) N :=
    Law.calls_map.2 (calls_keeps _ (Hop.calls_add (m := 0) (Core.Proof.calls_serve h hA k) fun _ => by trivial) _)
  refine ⟨key ?_, key ?_, key ?_⟩ <;> rintro ((x | z) | e | a | p) s <;> dsimp +instances only [guesser, toChecks, handing, guess] <;>
    first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun | true => ⟨le_rfl, fun _ => trivial⟩ | false => trivial⟩ | skip
  all_goals cases owner name s z.1
  all_goals first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun
    | true => ⟨le_rfl, fun _ => trivial⟩ | false => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem calls_off {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem calls_code {I J Q G α β : Type} {R : Q → Type} {RG : G → Type} {c : Code I R α J RG β} {o a} (k) {N} {p : I → Prog Q R α}
    (hp : ∀ i, Law.Calls o (p i) N) (hf : ∀ j, Law.Calls a (c.first j) 0) (hl : ∀ r s, Law.Calls a (c.last r s) 0)
    (hh : ∀ x s, Law.Calls a (c.host x s) (k * (o x).toNat)) (j) : Law.Calls a (c.run p j) (k * N) :=
  Law.calls_mono (Hop.calls_add (hf j) fun y => Hop.calls_add (calls_serve (hp y.1) hh y.2) fun r => hl r.1 r.2) (by simp)
theorem testCalls : TestCalls := fun Q R => by
  refine ⟨fun S W defined B N => ⟨fun h k => one_mul N ▸ calls_code 1 h (fun _ => by trivial) (fun _ _ => by trivial) ?_ k,
      fun m hd h => calls_code _ h (fun _ => trivial) (fun _ _ => trivial) ?_⟩,
    fun S n asked h defined B N u => calls_code 2 u (fun _ => trivial) (fun _ _ => trivial) ?_⟩
  · rintro (x | e | (a | g) | (p | c) | g) s <;> dsimp only [untested] <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | skip
    · exact Law.calls_map.2 (Core.Proof.calls_left.2 (calls_off _))
    · split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · rintro (x | e | (a | g) | (p | c) | g) s <;> dsimp only [untested] <;> first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | skip
    · exact ⟨by simp, fun _ => trivial⟩
    · exact Law.calls_map.2 (Core.Proof.calls_left.2 (Law.calls_mono (hd ..) (by simp)))
    · split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · rintro (x | e | (⟨i, x, a⟩ | i) | (p | c) | g) s <;> dsimp only [stored] <;>
      first | exact p.elim | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨one_le_two, fun _ => trivial⟩ | exact trivial | skip
    · refine ⟨one_le_two, fun r => ?_⟩
      show Law.Calls _ (ite ..) 1
      split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · exact Law.calls_map.2 (Core.Proof.calls_left.2 (calls_off _))
theorem testerCalls : TesterCalls := by
  refine ⟨fun Q J Y En R S cell name A k h c => one_mul h ▸ Hop.calls_via (k := 1) c ?_, fun Q Y R S Γ μ E U A N c k =>
    Law.calls_map.2 (calls_keeps _ (Hop.calls_add (m := 0) (Core.Proof.calls_serve ?_ (c _) ()) fun _ => by trivial) _)⟩
  · rintro ((x | z) | c | e) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · rintro ((x | ⟨⟨_ | _, _⟩, _⟩) | (e | (_ | _) | p) | e) s <;> first | exact p.elim | exact ⟨le_rfl, fun _ => trivial⟩
theorem outsideLifts : OutsideLifts := fun Q α R S B => by
  refine ⟨fun p i => ?_, Core.Proof.lifted_free ?_ (fun _ => trivial) (fun _ _ u => (u rfl).elim) fun _ _ => trivial,
    fun A N h k => one_mul N ▸ calls_code 1 h (fun _ => by trivial) (fun _ _ => by trivial) ?_ k⟩
  · refine (congrArg (· >>= fun r : α × Unit => pure r.1) (serve_still _ (p i) ())).trans ((bind_map_left ..).trans ((bind_pure _).trans ?_))
    exact congrArg (Prog.via · (p i)) (funext fun | .inl _ => rfl | .inr (.output _) => rfl | .inr (.peek _) => rfl)
  · rintro (x | e | a | p) s u <;> first | exact a.elim | exact ⟨_, by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · rintro (x | e | a | p) s <;> first | exact a.elim | exact ⟨le_rfl, fun _ => trivial⟩
set_option exponentiation.threshold 400 in
theorem cubic : Cubic := by
  unfold Cubic; intro n d e
  have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
  have r : √(2 * (0 + n) * (0 + n)) = √2 * n := by
    rw [zero_add, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by positivity)]
  have s1 : 1.41 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √2 < 1.42 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have a : 9.8 < Real.pi ^ 2 := by nlinarith
  have b : Real.pi ^ 2 < 10 := by nlinarith
  have c1 : (3.82 * n) ^ 2 ≤ (2 * (√2 * n) + (n + 1)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2; norm_num [n]; nlinarith
  have c2 : (2 * (√2 * n) + (n + 1)) ^ 2 ≤ (3.85 * n) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2; norm_num [n]; nlinarith
  simp only [d, e, Quantum.collisionBound, r]
  refine ⟨(one_lt_div (by positivity)).2 ?_, (div_lt_one (by positivity)).2 ?_, lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right c1 (by positivity)),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right c2 (by positivity)) ?_⟩
  · exact lt_of_le_of_lt (by norm_num [n]) (mul_lt_mul_of_pos_right a (by positivity))
  · exact (mul_lt_mul_of_pos_right b (by positivity)).trans_le (by norm_num [n])
  all_goals norm_num [n]
end Vrf.Qrom.Normal
