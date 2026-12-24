import Shared.Complexity.WordRAM.Hierarchy.Wide
import Shared.Complexity.WordRAM.Hierarchy.Trie
import Shared.Complexity.WordRAM.Basic

/-! # One step of a program with long words, as straight-line code on digits -/

namespace Complexity.WordRAM.Stack

/-- Whether the last word printed differs from 0. -/
def flag {w : ℕ} (s : Config w) : ℕ := min (s.output.getLastD 0) 1

section
variable {α : Type} {S : Setting α} {c : ℕ} {s s' s'' : ∀ a, Config (c * (S.env a).bits)}

/-- `s'` arises from `s` by writing one register and one cell, with everything computed in constant time. -/
structure Effect (S : Setting α) (s s' : ∀ a, Config (c * (S.env a).bits)) : Prop where
  pc : Simple S fun a => (s' a).pc
  flag : Simple S fun a => flag (s' a)
  reg : ∃ (d : α → ℕ) (v : ∀ a, BitVec _), Simple S d ∧ (Wide S fun a => (v a).toNat) ∧
    ∀ a r, (s' a).reg r = if r = d a then v a else (s a).reg r
  mem : ∃ k v : ∀ a, BitVec _, (Wide S fun a => (k a).toNat) ∧ (Wide S fun a => (v a).toNat) ∧
    ∀ a i, (s' a).mem i = if i = k a then v a else (s a).mem i

theorem Effect.ite {p : α → Prop} [∀ a, Decidable (p a)] (test : Test S p) (h : Effect S s s') (h' : Effect S s s'') :
    Effect S s fun a => if p a then s' a else s'' a := by
  obtain ⟨pc, flag, ⟨d, v, hd, hv, reg⟩, k, u, hk, hu, mem⟩ := h
  obtain ⟨pc', flag', ⟨d', v', hd', hv', reg'⟩, k', u', hk', hu', mem'⟩ := h'
  refine ⟨(test.ite pc pc').of_eq fun _ => apply_ite .., (test.ite flag flag').of_eq fun _ => apply_ite ..,
    ⟨_, fun a => if p a then v a else v' a, test.ite hd hd', (test.wide hv hv').of_eq fun _ => apply_ite .., fun a r => ?_⟩,
    fun a => if p a then k a else k' a, fun a => if p a then u a else u' a, (test.wide hk hk').of_eq fun _ => apply_ite ..,
    (test.wide hu hu').of_eq fun _ => apply_ite .., fun a r => ?_⟩ <;>
  by_cases h : p a <;> simp only [h, ite_true, ite_false, reg, reg', mem, mem']

theorem effect_next (p : Program) (pc : Simple S fun a => (s a).pc) (flag : Simple S fun a => flag (s a))
    (reg : ∀ r, Wide S fun a => ((s a).reg r).toNat) (load : ∀ r, Wide S fun a => ((s a).mem ((s a).reg r)).toNat)
    (stream : ∀ a, (s a).stream = []) (length : ∀ a, (S.env a).x.length ≤ S.base a)
    (entries : ∀ a i, (S.env a).x.getD i 0 ≤ (S.env a).cap) : Effect S s fun a => p.next (S.env a).x (s a) := by
  have stay : Effect S s s := ⟨pc, flag, ⟨_, _, .const 0, reg 0, fun _ _ => by split_ifs with h <;> simp [*]⟩,
    _, _, reg 0, load 0, fun _ _ => by split_ifs with h <;> simp [*]⟩
  have word {f : α → ℕ} (h : Simple S f) : Wide S fun a => (BitVec.ofNat (c * (S.env a).bits) (f a)).toNat :=
    (h.wide.cut c).of_eq fun _ => by rw [BitVec.toNat_ofNat, pow_mul']; rfl
  have one (k : ℕ) (i : Instr) : Effect S s fun a => i.exec (S.env a).x { s a with pc := k } := by
    have assign (d : ℕ) {v : ∀ a, BitVec (c * (S.env a).bits)} (hv : Wide S fun a => (v a).toNat) :
        Effect S s fun a => Config.assign { s a with pc := k } d (v a) :=
      ⟨.const (k + 1), flag, ⟨_, v, .const d, hv, fun _ _ => rfl⟩, stay.mem⟩
    cases i with
    | const d v => exact assign d (word (.const v))
    | op o d a b => exact assign d (.wordOp o (reg a) (reg b))
    | load d a => exact assign d (load a)
    | store a b => exact ⟨.const (k + 1), flag, stay.reg, _, _, reg a, reg b, fun _ _ => rfl⟩
    | length d => exact assign d (word (.length (S.le_cap_one (.of_forall length))))
    | input d r =>
      refine assign d (word ((((reg r).clip (below_word _) 1 (by omega)).input (.of_forall fun a => entries a _)).of_eq fun a => ?_))
      rw [pow_one]
      rcases Nat.le_total ((s a).reg r).toNat (S.base a) with le | le
      · rw [min_eq_left le]
      · simp only [min_eq_right le, List.getD_eq_getElem?_getD, List.getElem?_eq_none (length a),
          List.getElem?_eq_none ((length a).trans le)]
    | draw d =>
      have h := assign d (word (f := fun a => (s a).stream.headD 0) ((Simple.const 0).of_eq fun a => by rw [stream]; rfl))
      exact ⟨h.pc, h.flag, h.reg, h.mem⟩
    | print r =>
      exact ⟨.const (k + 1), ((reg r).clip (below_word _) 0 (by omega)).of_eq fun _ => by simp [Stack.flag, Instr.exec], stay.reg, stay.mem⟩
    | jumpIfZero r target =>
      have test : Test S fun a => (s a).reg r = 0 :=
        (Test.eq ((reg r).clip (below_word _) 0 (by omega)) (.const 0)).congr (.of_forall fun _ => by simp [← BitVec.toNat_inj])
      exact ⟨test.ite (.const target) (.const (k + 1)), flag, stay.reg, stay.mem⟩
  have cases (k : ℕ) : ∃ s', Effect S s s' ∧ ∀ a, s' a = if (s a).pc < k then p.next (S.env a).x (s a) else s a := by
    induction k with
    | zero => exact ⟨s, stay, fun _ => (ite_eq_right (Nat.not_lt_zero _)).symm⟩
    | succ k ih =>
      obtain ⟨s', h, eq⟩ := ih
      have here : Effect S s fun a => (p[k]?.map (Instr.exec (S.env a).x { s a with pc := k })).getD (s a) := by
        cases p[k]?
        exacts [stay, one k _]
      refine ⟨_, here.ite (.eq pc (.const k)) h, fun a => ?_⟩
      rcases eq_or_ne (s a).pc k with rfl | ne
      · rw [ite_eq_left rfl, ite_eq_left (by omega), Program.next]
        cases p[(s a).pc]? <;> rfl
      · rw [ite_eq_right ne, eq]
        exact if_congr (by omega) rfl rfl
  obtain ⟨s', h, eq⟩ := cases p.length
  refine (funext fun a => (eq a).trans ?_ : s' = fun a => p.next (S.env a).x (s a)) ▸ h
  split_ifs with lt
  exacts [rfl, (Program.next_of_halted (not_lt.1 lt)).symm]

end

/-- The arrays `m` hold the configuration `s` in `d` digits of base `P`, at the time `τ`. The memory is a trie. -/
structure Holds {w : ℕ} (P τ d : ℕ) (s : Config w) (m : Mem) : Prop where
  flag : m 0 0 = flag s
  pc : m 4 0 = s.pc
  clock : m 8 0 = τ - 2
  stream : s.stream = []
  reg : ∀ i < d, ∀ r, m (1 + 4 * i) r = (s.reg r).toNat / P ^ i % P
  valid : Trie.Valid P τ d fun j => m (2 + 4 * j)
  mem : ∀ i < d, ∀ b, m (3 + 4 * i) (Trie.node P (fun j => m (2 + 4 * j)) b.toNat d) = (s.mem b).toNat / P ^ i % P

/-- A moment of the simulation of a program whose words have `c` digits. -/
structure Moment (c : ℕ) where
  env : Env
  time : ℕ
  config : Config (c * env.bits)
  mem : Mem
  room : (2 ^ env.bits) ^ 3 ≤ env.cap
  early : 2 ^ env.bits * (time + 1) ≤ env.cap
  length : env.x.length ≤ 2 ^ env.bits
  entries : ∀ i, env.x.getD i 0 ≤ env.cap
  pc : config.pc ≤ env.cap
  holds : Holds (2 ^ env.bits) time (c + 3) config mem

def moments (c : ℕ) : Setting (Moment c) where
  filter := Filter.atTop.comap fun a => a.env.bits
  env := Moment.env
  mem := Moment.mem
  large k := Filter.eventually_comap.2 ((Filter.eventually_ge_atTop k).mono fun _ le _ eq => le.trans (eq ▸ Nat.lt_two_pow_self.le))
  room := .of_forall Moment.room

/-- **Words of any constant number of digits cost only a constant factor.** -/
theorem exists_round (p : Program) (c : ℕ) : ∃ (l : List ℕ) (b : ℕ), 0 < l.length ∧ ∀ a : Moment c, b ≤ a.env.bits →
    ∃ m, l.foldl (exec a.env) ([], a.mem) = ([], m) ∧ (p.next a.env.x a.config).pc ≤ a.env.cap ∧
      Holds (2 ^ a.env.bits) (a.time + 1) (c + 3) (p.next a.env.x a.config) m := by
  let S := moments c
  have short (a : Moment c) (u : BitVec (c * a.env.bits)) : u.toNat % S.base a ^ (c + 3) = u.toNat :=
    Nat.mod_eq_of_lt ((u.isLt.trans_eq (pow_mul' ..)).trans_le (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)))
  have place (a : Moment c) (u : ℕ) {n : ℕ} (le : n ≤ a.time) : u % S.base a + S.base a * n ≤ a.env.cap :=
    (Nat.add_le_add (Nat.mod_lt _ (S.base_pos a)).le (Nat.mul_le_mul_left _ le)).trans
      ((Nat.add_comm ..).trans_le a.early)
  have time (a : Moment c) : a.time + 1 ≤ a.env.cap := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans a.early
  have read {f k : Moment c → ℕ} (j : ℕ) (hk : Simple S k) (eq : ∀ a, a.mem j (k a) = f a) (le : ∀ a, f a ≤ a.env.cap) : Simple S f :=
    (hk.load j (.of_forall fun a => (eq a).trans_le (le a))).of_eq fun a => (eq a).symm
  have readWord {u : ∀ a : Moment c, BitVec (c * a.env.bits)} {k : Moment c → ℕ} (j : ℕ) (hk : Simple S k)
      (eq : ∀ a, ∀ i < c + 3, a.mem (j + 4 * i) (k a) = (u a).toNat / S.base a ^ i % S.base a) : Wide S fun a => (u a).toNat :=
    (Wide.of_digits fun i lt => read _ hk (fun a => eq a i lt) fun a => place a _ (Nat.zero_le _)).of_eq fun a => (short a _).symm
  have clock : Simple S Moment.time :=
    (Simple.op .add (read 8 (.const 0) (fun a => a.holds.clock) fun a => by have := time a; omega) (.const 2)
      (.of_forall fun a => (Nat.sub_add_cancel a.holds.valid.two).trans_le (Nat.le_of_succ_le (time a)))).of_eq
      fun a => (Nat.sub_add_cancel a.holds.valid.two).symm
  have edge {k n : Moment c → ℕ} (hk : Wide S k) (j : ℕ) (hn : Simple S n) (le : ∀ a, n a ≤ a.time) :
      Simple S fun a => k a / S.base a ^ j % S.base a + S.base a * n a :=
    .op .add (hk j) (.op .mul .base hn (.of_forall fun a => (Nat.le_add_left ..).trans (place a 0 (le a))))
      (.of_forall fun a => place a _ (le a))
  have node {k : Moment c → ℕ} (hk : Wide S k) (j : ℕ) (le : j ≤ c + 3) :
      Simple S fun a => Trie.node (S.base a) (fun j => a.mem (2 + 4 * j)) (k a) j := by
    induction j with
    | zero => exact .const 1
    | succ j ih =>
      exact read (2 + 4 * j) (edge hk j (ih (by omega)) fun a => (a.holds.valid.node_lt (by omega)).le) (fun _ => rfl)
        fun a => (a.holds.valid.node_lt le).le.trans (Nat.le_of_succ_le (time a))
  have reg (r : ℕ) : Wide S fun a => (a.config.reg r).toNat := readWord 1 (.const r) fun a i lt => a.holds.reg i lt r
  obtain ⟨pc, hflag, ⟨d, v, hd, hv, regs⟩, k, u, hk, hu, mem⟩ := effect_next (S := S) (s := Moment.config) p
    (read 4 (.const 0) (fun a => a.holds.pc) Moment.pc)
    (read 0 (.const 0) (fun a => a.holds.flag) fun a => (min_le_right ..).trans ((Nat.le_add_left ..).trans (time a))) reg
    (fun r => readWord 3 (node (reg r) _ le_rfl) fun a i lt => a.holds.mem i lt _) (fun a => a.holds.stream) Moment.length Moment.entries
  let new (a : Moment c) := Trie.fresh (S.base a) a.time (fun j => a.mem (2 + 4 * j)) (k a).toNat
  have hnew (j : ℕ) (le : j ≤ c + 3) : Simple S fun a => new a j := (Test.eq (node hk j le) (.const 0)).ite clock (node hk j le)
  let cell (a : Moment c) (i : ℕ) : ℕ → ℕ × ℕ
    | 0 => (0, if i = 0 then flag (p.next a.env.x a.config) else if i = 1 then (p.next a.env.x a.config).pc else a.time + 1 - 2)
    | 1 => (d a, (v a).toNat / S.base a ^ i % S.base a)
    | 2 => ((k a).toNat / S.base a ^ i % S.base a + S.base a * new a i, new a (i + 1))
    | _ => (new a (c + 3), (u a).toNat / S.base a ^ i % S.base a)
  obtain ⟨l, long, run⟩ := exists_assign (S := S) (4 * (c + 3)) (cell := fun a j => cell a (j / 4) (j % 4)) fun j lt => by
    have lt' : j / 4 < c + 3 := by omega
    rcases j % 4 with _ | _ | _ | _
    · exact ⟨.const 0, (Test.eq (.const _) (.const 0)).ite hflag ((Test.eq (.const _) (.const 1)).ite pc
        ((Simple.op .add clock (.const 1) (.of_forall time)).sub (.const 2)))⟩
    · exact ⟨hd, hv _⟩
    · exact ⟨edge hk _ (hnew _ lt'.le) fun a => (a.holds.valid.fresh_le lt'.le).2, hnew _ lt'⟩
    · exact ⟨hnew _ le_rfl, hu _⟩
  obtain ⟨b, run⟩ := Filter.eventually_atTop.1 (Filter.eventually_comap.1 (run.and pc.le))
  refine ⟨l, b, by omega, fun a le => ⟨_, (run _ le a rfl).1 [], (run _ le a rfl).2, ?_⟩⟩
  have value {j i : ℕ} (hj : j < 4) (lt : i < c + 3) (n : ℕ) : assign (4 * (c + 3)) (fun j => cell a (j / 4) (j % 4)) (S.mem a) (j + 4 * i) n =
      if n = (cell a i j).1 then (cell a i j).2 else a.mem (j + 4 * i) n := by
    simp only [assign, show (j + 4 * i) / 4 = i by omega, show (j + 4 * i) % 4 = j by omega]
    exact if_congr (and_iff_right (by omega)) rfl rfl
  generalize assign _ _ _ = m at value
  have ins : Trie.Inserted (2 ^ a.env.bits) a.time (c + 3) (fun j => a.mem (2 + 4 * j)) (fun j => m (2 + 4 * j)) (k a).toNat :=
    fun j lt => value (j := 2) (by omega) lt
  refine ⟨value (j := 0) (i := 0) (by omega) (by omega) 0, value (j := 0) (i := 1) (by omega) (by omega) 0,
    value (j := 0) (i := 2) (by omega) (by omega) 0, ?_, fun i lt r => ?_, a.holds.valid.inserted ins, fun i lt b => ?_⟩
  · unfold Program.next
    rcases p[a.config.pc]? with _ | i
    · exact a.holds.stream
    cases i with
    | draw => exact congrArg List.tail a.holds.stream
    | _ => exact a.holds.stream
  · refine (value (j := 1) (by omega) lt r).trans (Eq.trans ?_ (congrArg (fun u => u.toNat / S.base a ^ i % S.base a) (regs a r)).symm)
    by_cases eq : r = d a
    · exact (ite_eq_left eq).trans (by rw [ite_eq_left eq]; rfl)
    · exact (ite_eq_right eq).trans (by rw [ite_eq_right eq]; exact a.holds.reg i lt r)
  · rw [a.holds.valid.node_inserted ins le_rfl]
    refine (value (j := 3) (by omega) lt _).trans (Eq.trans ?_ (congrArg (fun u => u.toNat / S.base a ^ i % S.base a) (mem a b)).symm)
    by_cases eq : b = k a
    · exact (ite_eq_left (ite_eq_left (by rw [eq]; rfl))).trans (congrArg (fun u : BitVec _ => u.toNat / S.base a ^ i % S.base a) (ite_eq_left eq).symm)
    · have ne : b.toNat % S.base a ^ (c + 3) ≠ (k a).toNat % S.base a ^ (c + 3) := fun h =>
        eq (BitVec.eq_of_toNat_eq ((short a b).symm.trans (h.trans (short a (k a)))))
      rw [show (if b.toNat % (2 ^ a.env.bits) ^ (c + 3) = (k a).toNat % (2 ^ a.env.bits) ^ (c + 3) then _ else _) = _ from ite_eq_right ne]
      exact (ite_eq_right (a.holds.valid.node_ne_fresh le_rfl ne)).trans
        ((a.holds.mem i lt b).trans (congrArg (fun u : BitVec _ => u.toNat / S.base a ^ i % S.base a) (ite_eq_right eq).symm))

end Complexity.WordRAM.Stack
