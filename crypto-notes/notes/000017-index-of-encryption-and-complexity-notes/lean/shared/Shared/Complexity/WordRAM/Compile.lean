import Shared.Complexity.WordRAM.CompileExpr

/-! # Compiling the structured language to the word RAM, with constant overhead -/

namespace Complexity.WordRAM

namespace Compile

variable {N : Type} {w : ℕ} (ν : N → ℕ) (B : ℕ)

/-- The number of instructions of a command. -/
def size : Cmd N → ℕ
  | .skip => 0
  | .set _ e | .print e => (exprCode ν 1 e).length + 1
  | .put a i e => (exprCode ν 1 ((i + .const (ν a)) * (i + .const (ν a)) + .const (ν a))).length + (exprCode ν 3 e).length + 1
  | .draw _ e => (exprCode ν 1 e).length + 2
  | .seq c d => size c + size d
  | .ite e c d => (exprCode ν 1 e).length + 1 + size c + 2 + size d
  | .while e c => (exprCode ν 1 e).length + 1 + size c + 2

/-- Go to `target` if the value of `e` is 0. -/
def testCode (e : Expr N) (target : ℕ) : List Instr := exprCode ν 1 e ++ [.jumpIfZero 1 target]

/-- The instructions of a command that is placed at the position `pos`. -/
def code (pos : ℕ) : Cmd N → List Instr
  | .skip => []
  | .set v e => exprCode ν 1 e ++ [.op .or (2 * ν v) 1 1]
  | .print e => exprCode ν 1 e ++ [.print 1]
  | .put a i e => exprCode ν 1 ((i + .const (ν a)) * (i + .const (ν a)) + .const (ν a)) ++ (exprCode ν 3 e ++ [.store 1 3])
  | .draw v e => exprCode ν 1 e ++ [.draw 3, .op .mod (2 * ν v) 3 1]
  | .seq c d => code pos c ++ code (pos + size ν c) d
  | .ite e c d =>
    let body := pos + ((exprCode ν 1 e).length + 1)
    testCode ν e (body + size ν c + 2) ++ (code body c ++
      (testCode ν (.const 0) (body + size ν c + 2 + size ν d) ++ code (body + size ν c + 2) d))
  | .while e c =>
    let body := pos + ((exprCode ν 1 e).length + 1)
    testCode ν e (body + size ν c + 2) ++ (code body c ++ testCode ν (.const 0) pos)

theorem length_testCode (e : Expr N) (target : ℕ) : (testCode ν e target).length = (exprCode ν 1 e).length + 1 := by
  simp [testCode]

theorem length_constCode (k c : ℕ) : (exprCode ν k (.const c)).length = 1 := rfl

theorem length_code (pos : ℕ) (c : Cmd N) : (code ν pos c).length = size ν c := by
  induction c generalizing pos <;>
    simp only [code, size, List.length_append, List.length_cons, List.length_nil, length_testCode, length_constCode, *] <;> omega

/-- A bound on all values and addresses in the run of a command. -/
def bound : Cmd N → ℕ
  | .skip => 0
  | .set _ e | .print e | .draw _ e => exprBound ν B e
  | .put a i e => exprBound ν B ((i + .const (ν a)) * (i + .const (ν a)) + .const (ν a)) + exprBound ν B e
  | .seq c d => bound c + bound d
  | .ite e c d => exprBound ν B e + bound c + bound d
  | .while e c => exprBound ν B e + bound c

theorem bound_lt_pow (c : Cmd N) : ∃ K, ∀ B, 2 ≤ B → bound ν B c < B ^ K := by
  let Poly (f : ℕ → ℕ) := ∃ K, ∀ B, 2 ≤ B → f B < B ^ K
  have const (n : ℕ) : Poly fun _ => n := ⟨n, fun B h => Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h n)⟩
  have self : Poly fun B => B := ⟨2, fun B h => by nlinarith⟩
  have mul {f g : ℕ → ℕ} : Poly f → Poly g → Poly fun B => f B * g B := fun ⟨K, hf⟩ ⟨L, hg⟩ =>
    ⟨K + L, fun B h => by rw [pow_add]; exact Nat.mul_lt_mul'' (hf B h) (hg B h)⟩
  have add {f g : ℕ → ℕ} : Poly f → Poly g → Poly fun B => f B + g B := fun ⟨K, hf⟩ ⟨L, hg⟩ =>
    ⟨K + L, fun B h => by
      have := Nat.mul_le_mul (Nat.add_one_le_of_lt (hf B h)) (Nat.add_one_le_of_lt (hg B h))
      rw [pow_add]
      nlinarith [Nat.zero_le (f B * g B)]⟩
  have expr (e : Expr N) : Poly fun B => exprBound ν B e := by
    induction e with
    | const c => exact const c
    | var | length => exact self
    | input _ h => exact add h self
    | get a _ h => exact add (add (add (mul (add h (const _)) (add h (const _))) (const _)) h) self
    | op _ _ _ a b => exact add (mul (add (add a b) (const 2)) (add (add a b) (const 2))) (add a b)
  change Poly fun B => bound ν B c
  induction c with
  | skip => exact const 0
  | set _ e | print e | draw _ e => exact expr e
  | put => exact add (expr _) (expr _)
  | seq _ _ a b => exact add a b
  | ite e _ _ a b => exact add (add (expr e) a) b
  | «while» e _ a => exact add (expr e) a

/-- The configuration `c`, with the input `x`, stands for the state `s`. -/
structure Stands (x : List ℕ) (s : State N) (c : Config w) : Prop where
  holds : Holds ν B s c.reg c.mem
  input : s.input = x
  stream : s.stream = c.stream.map (· % 2 ^ w)
  output : s.output = c.output

/-- From the position `pos` in the state `s`, the program gets to `pos'` in the state `s'` within `n` steps. -/
def Goes (w : ℕ) (p : Program) (x : List ℕ) (pos : ℕ) (s : State N) (n pos' : ℕ) (s' : State N) : Prop :=
  ∀ c : Config w, c.pc = pos → Stands ν B x s c → ∃ m ≤ n, ((p.next x)^[m] c).pc = pos' ∧ Stands ν B x s' ((p.next x)^[m] c)

variable {ν B} {p : Program} {x : List ℕ} {s s' s'' : State N} {pos pos' pos'' m n : ℕ} {e : Expr N}

theorem Goes.trans (h : Goes ν B w p x pos s m pos' s') (h' : Goes ν B w p x pos' s' n pos'' s'') :
    Goes ν B w p x pos s (m + n) pos'' s'' := fun c pc st => by
  obtain ⟨a, ha, pc', st'⟩ := h c pc st
  obtain ⟨b, hb, rest⟩ := h' _ pc' st'
  exact ⟨b + a, by omega, by rwa [Function.iterate_add_apply]⟩

theorem Goes.mono (h : Goes ν B w p x pos s m pos' s') (le : m ≤ n) (eq : pos' = pos'') : Goes ν B w p x pos s n pos'' s' :=
  fun c pc st => let ⟨a, ha, rest⟩ := h c pc st; ⟨a, ha.trans le, eq ▸ rest⟩

theorem Goes.tick (h : Goes ν B w p x pos s m pos' s') : Goes ν B w p x pos s m pos' s'.tick := fun c pc st =>
  let ⟨a, ha, pc', st'⟩ := h c pc st
  ⟨a, ha, pc', { st' with holds := { st'.holds with } }⟩

theorem Stands.expr {c : Config w} (h : Stands ν B x s c) {k : ℕ} (placed : Placed p c.pc (exprCode ν k e))
    (fits : exprBound ν B e < 2 ^ w) (odd : k % 2 = 1) : ∃ reg, Leaves k (e.eval s) c.reg reg ∧ e.eval s < 2 ^ w ∧
      (p.next x)^[(exprCode ν k e).length] c = { c with pc := c.pc + (exprCode ν k e).length, reg := reg } :=
  ⟨_, h.input ▸ h.holds.exprCode_leaves e fits odd, (h.holds.eval_le e).trans_lt fits,
    iterate_local (exprCode_local ν k e) placed⟩

theorem goes_test {target : ℕ} (placed : Placed p pos (testCode ν e target)) (fits : exprBound ν B e < 2 ^ w) :
    Goes ν B w p x pos s ((exprCode ν 1 e).length + 1)
      (if e.eval s = 0 then target else pos + ((exprCode ν 1 e).length + 1)) s := by
  rintro c rfl st
  obtain ⟨first, last, -⟩ := placed_append.1 placed
  obtain ⟨reg, l, lt, run⟩ := st.expr first fits rfl
  refine ⟨_, le_rfl, ?_⟩
  rw [Function.iterate_succ_apply', run]
  simp only [Program.next, last, Instr.exec, l.1]
  exact ⟨if_congr (word_inj lt (Nat.two_pow_pos w)) rfl rfl, { st with holds := st.holds.leaves l }⟩

theorem goes_jump {target : ℕ} (placed : Placed p pos (testCode ν (.const 0) target)) : Goes ν B w p x pos s 2 target s :=
  goes_test placed (Nat.two_pow_pos w)

variable [DecidableEq N]

theorem Holds.set {reg reg' : ℕ → BitVec w} {mem : BitVec w → BitVec w} (h : Holds ν B s reg mem)
    (inj : Function.Injective ν) {v : N} (le : n ≤ B)
    (eq : ∀ u, reg' (2 * ν u) = if ν u = ν v then .ofNat w n else reg (2 * ν u)) : Holds ν B (s.set v n) reg' mem :=
  { h with
    var := fun u => by simp only [eq, State.set, inj.eq_iff, h.var]; split <;> rfl
    var_le := fun u => by simp only [State.set]; split; exacts [le, h.var_le u] }

theorem goes_code (inj : Function.Injective ν) {c : Cmd N} (h : Exec B c s s') :
    ∃ t, s'.time = s.time + t ∧ ∀ {pos}, Placed p pos (code ν pos c) → bound ν B c < 2 ^ w →
      Goes ν B w p x pos s (size ν c * (t + 1)) (pos + size ν c) s' := by
  induction h with
  | skip => exact ⟨0, rfl, fun _ _ c pc st => ⟨0, Nat.zero_le _, pc, st⟩⟩
  | @set v e s le =>
    refine ⟨0, rfl, fun placed fits c pc st => ⟨size ν (.set v e), by omega, ?_⟩⟩
    subst pc
    obtain ⟨first, last, -⟩ := placed_append.1 placed
    obtain ⟨reg, l, lt, run⟩ := st.expr first fits rfl
    rw [size, Function.iterate_succ_apply', run]
    simp only [Program.next, last, Instr.exec, Config.assign]
    exact ⟨rfl, { st with holds := (st.holds.leaves l).set inj le fun u => by simp [Op.eval, l.1] }⟩
  | @print e s =>
    refine ⟨0, rfl, fun placed fits c pc st => ⟨size ν (.print e), by omega, ?_⟩⟩
    subst pc
    obtain ⟨first, last, -⟩ := placed_append.1 placed
    obtain ⟨reg, l, lt, run⟩ := st.expr first fits rfl
    rw [size, Function.iterate_succ_apply', run]
    simp only [Program.next, last, Instr.exec, l.1, toNat_word lt]
    exact ⟨rfl, { st.holds.leaves l with }, st.input, st.stream, congrArg (· ++ _) st.output⟩
  | @draw v e s le =>
    refine ⟨0, rfl, fun placed fits c pc st => ⟨size ν (.draw v e), by omega, ?_⟩⟩
    subst pc
    obtain ⟨first, second, last, -⟩ := placed_append.1 placed
    obtain ⟨reg, l, lt, run⟩ := st.expr first fits rfl
    rw [size, Function.iterate_succ_apply', Function.iterate_succ_apply', run]
    simp only [Program.next, second, last, Instr.exec, Config.assign]
    have head : s.stream.headD 0 = c.stream.headD 0 % 2 ^ w := by rw [st.stream]; cases c.stream <;> simp
    have value : BitVec.ofNat w (c.stream.headD 0) % .ofNat w (e.eval s) = .ofNat w (s.stream.headD 0 % e.eval s) := by
      rw [← BitVec.toNat_inj, BitVec.toNat_umod, toNat_word lt, BitVec.toNat_ofNat, head,
        toNat_word ((Nat.mod_le ..).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos w)))]
    refine ⟨rfl, ?_, st.input, by simp [st.stream], st.output⟩
    refine (fun h : Holds ν B (s.set v _) _ _ => { h with }) ((st.holds.leaves l).set inj le fun u => ?_)
    simp only [↓reduceIte, Op.eval, Nat.reduceEqDiff, l.1, value, show 2 * ν u ≠ 3 by omega,
      Nat.mul_left_cancel_iff Nat.two_pos]
  | @put a i e s le =>
    refine ⟨0, rfl, fun placed fits c pc st => ⟨size ν (.put a i e), by omega, ?_⟩⟩
    subst pc
    rw [bound] at fits
    rw [code, placed_append, placed_append] at placed
    obtain ⟨first, second, last, -⟩ := placed
    obtain ⟨reg, l, lt, run⟩ := st.expr first (by omega) rfl
    obtain ⟨reg', l', -, run'⟩ := Stands.expr (c := { c with pc := _, reg := reg })
      { st with holds := st.holds.leaves l } second (by omega) rfl
    rw [size, Function.iterate_succ_apply', Nat.add_comm (List.length _), Function.iterate_add_apply, run, run']
    simp only [Program.next, last, Instr.exec, l'.1, l'.2 1 (by omega), l.1]
    have holds := (st.holds.leaves l).leaves l'
    refine ⟨by omega, { holds with arr := fun b j hj => ?_, arr_le := fun b j => ?_ }, st.input, st.stream, st.output⟩
    · simp only [word_inj hj lt, State.put, holds.arr b j hj, apply_ite (BitVec.ofNat w)]
      exact if_congr (address_inj.trans (and_congr_left' inj.eq_iff)) rfl rfl
    · simp only [State.put]; split; exacts [le, holds.arr_le b j]
  | seq _ _ a b =>
    obtain ⟨t, ht, a⟩ := a
    obtain ⟨u, hu, b⟩ := b
    refine ⟨t + u, by omega, fun placed fits => ?_⟩
    simp only [code, placed_append, length_code, bound] at placed fits
    exact ((a placed.1 (by omega)).trans (b placed.2 (by omega))).mono
      (by simp only [size, Nat.add_mul, Nat.mul_add]; omega) (by rw [size]; omega)
  | @yes e c d s _ ne _ a =>
    obtain ⟨t, ht, a⟩ := a
    refine ⟨t, ht, fun placed fits => ?_⟩
    simp only [code, placed_append, length_code, length_testCode, bound] at placed fits
    have test := goes_test (B := B) (w := w) (x := x) (s := s) placed.1 (by omega)
    rw [ite_eq_right ne] at test
    exact ((test.trans (a placed.2.1 (by omega))).trans (goes_jump placed.2.2.1)).mono
      (by simp only [size, Nat.add_mul, Nat.mul_add]; omega) (by rw [size]; omega)
  | @no e c d s _ eq _ a =>
    obtain ⟨t, ht, a⟩ := a
    refine ⟨t, ht, fun placed fits => ?_⟩
    simp only [code, placed_append, length_code, length_testCode, length_constCode, bound] at placed fits
    have test := goes_test (B := B) (w := w) (x := x) (s := s) placed.1 (by omega)
    rw [ite_eq_left eq] at test
    exact (test.trans (a placed.2.2.2 (by omega))).mono
      (by simp only [size, Nat.add_mul, Nat.mul_add]; omega) (by rw [size]; omega)
  | @done e c s eq =>
    refine ⟨0, rfl, fun placed fits => ?_⟩
    simp only [code, placed_append, bound] at placed fits
    exact (goes_test placed.1 (by omega)).mono (by rw [size]; omega) (by rw [size, ite_eq_left eq]; omega)
  | @again e c s _ _ ne _ _ a b =>
    obtain ⟨t, ht, a⟩ := a
    obtain ⟨u, hu, b⟩ := b
    refine ⟨t + 1 + u, by simp only [State.tick] at ht; omega, fun placed fits => ?_⟩
    have rest := b placed fits
    simp only [code, placed_append, length_code, length_testCode, bound] at placed fits
    have test := goes_test (B := B) (w := w) (x := x) (s := s) placed.1 (by omega)
    rw [ite_eq_right ne] at test
    exact (((test.tick.trans (a placed.2.1 (by omega))).trans (goes_jump placed.2.2)).trans rest).mono
      (by simp only [size, Nat.add_mul, Nat.mul_add]; omega) rfl

end Compile

/-- **Compilation.** A command gives one program for all word lengths. If the command stores numbers up to `B` and its loops
make `t` iterations, then words of `O(log B)` bits and `O(t + 1)` steps suffice. The map `ν` numbers the names. -/
theorem Cmd.exists_program {N : Type} [DecidableEq N] (c : Cmd N) {ν : N → ℕ} (inj : Function.Injective ν) :
    ∃ (p : Program) (K : ℕ), ∀ {B w t : ℕ} {x r : List ℕ} {Q : List ℕ → Prop}, 2 ≤ B → B ^ K ≤ 2 ^ w → x.length ≤ B →
      (∀ n ∈ x, n ≤ B) → c.Ends B (.init x (r.map (· % 2 ^ w))) (fun s => Q s.output ∧ s.time ≤ t) →
      ∃ y, p.Outputs w x r y (K * (t + 1)) ∧ Q y := by
  obtain ⟨K, hK⟩ := Compile.bound_lt_pow ν c
  refine ⟨Compile.code ν 0 c, K + Compile.size ν c, ?_⟩
  rintro B w t x r Q two fits length entries ⟨s, run, q, time⟩
  obtain ⟨u, hu, goes⟩ := Compile.goes_code (p := Compile.code ν 0 c) (x := x) (w := w) inj run
  have entry (i : ℕ) : x.getD i 0 ≤ B := by
    rw [List.getD_eq_getElem?_getD]
    cases h : x[i]? with
    | none => exact Nat.zero_le _
    | some n => exact entries n (List.mem_of_getElem? h)
  obtain ⟨m, le, pc, st⟩ := goes (placed_suffix [] _)
    ((hK B two).trans_le ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)).trans fits))
    ⟨0, fun _ => 0, fun _ => 0, r, []⟩ rfl
    ⟨⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, entry, length⟩, rfl, rfl, rfl⟩
  rw [← Program.run_eq_iterate] at pc st
  refine ⟨s.output, Program.Outputs.mono ⟨?_, st.output.symm⟩ (le.trans (Nat.mul_le_mul (by omega) (by omega))), q⟩
  rw [pc, Compile.length_code]
  omega

/-- Strings can serve as names. -/
theorem exists_numbering_string : ∃ ν : String → ℕ, Function.Injective ν :=
  ⟨fun s => Encodable.encode (s.toList.map Char.toNat), fun _ _ h =>
    String.toList_injective (List.map_injective_iff.2 (fun _ _ => Char.toNat_inj.1) (Encodable.encode_injective h))⟩

end Complexity.WordRAM
