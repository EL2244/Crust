import Shared.Complexity.Computability.Search
import Shared.Complexity.Computability.TermsToCounters
import Shared.Complexity.Computability.TwoCounters

/-!
# Minsky's theorems

Counter machines compute every partial computable function. By diagonalization, some Collatz-like map has an undecidable
set of numbers that lead to 0, and so some machine with two counters halts on an undecidable set of inputs.
-/

noncomputable section

namespace Complexity

open Function WhileProgram

variable {α β : Type} [Coded α] [Coded β]

/-- The Gödel number of an element. -/
def goedelNumber (a : α) : ℕ := (enc a).toNat

theorem computable_goedelNumber : TuringComputable (goedelNumber : α → ℕ) := by
  have fst : TuringComputable Tree.fst := CTime.computable (CTree.fst CTree.self)
  have snd : TuringComputable Tree.snd := CTime.computable (CTree.snd CTree.self)
  have : TuringComputable Tree.toNat := .of_rec (fun x => if x = .nil then [] else [x.fst, x.snd])
    (fun x l => if x = .nil then 0 else 2 ^ l.getD 0 0 * (2 * l.getD 1 0 + 1)) Tree.size
    (by rintro (_ | _) <;> simp [Tree.fst, Tree.snd, Tree.size] <;> omega) (by rintro (_ | _) <;> rfl)
    (by computable) (by computable)
  exact this.comp (g := enc) (CTime.computable CTree.self)

/-! ## Counters compute what Turing machines compute -/

theorem TuringComputable.exists_maps {f : α → β} (h : TuringComputable f) :
    ∃ p : WhileProgram, ∀ a, p.Maps (goedelNumber a) (goedelNumber (f a)) :=
  let ⟨t, ev⟩ := h.ctime
  ⟨ofTerm t, fun a => maps_ofTerm (ev a).choose_spec⟩

/-- A program that looks for a number that passes a test, and runs for ever if there is none. -/
theorem IsDecidable.exists_search {D : Set (α × ℕ)} (h : IsDecidable D) : ∃ p : WhileProgram, ∀ a,
    ((∃ n, (a, n) ∈ D) → ∃ n, (a, n) ∈ D ∧ p.Maps (goedelNumber a) (goedelNumber (a, n))) ∧
      ∀ v, p.Runs (regs [goedelNumber a]) v → ∃ n, (a, n) ∈ D := by
  classical
  obtain ⟨init, hi⟩ := TuringComputable.exists_maps (f := fun a : α => (a, 0)) (by computable)
  obtain ⟨test, ht⟩ := TuringComputable.exists_maps (f := fun p : α × ℕ => decide (p ∉ D)) (by computable)
  obtain ⟨next, hn⟩ := TuringComputable.exists_maps (f := fun p : α × ℕ => (p.1, p.2 + 1)) (by computable)
  refine ⟨init.seq (test.beside.seq (.loop 1 (loopBody test next))), fun a => ?_⟩
  let σ (n : ℕ) := regs [goedelNumber (a, n), goedelNumber (decide ((a, n) ∉ D))]
  have zero (n) : σ n 1 = 0 ↔ (a, n) ∈ D := by simp [σ, goedelNumber, enc_bool_eq_nil]
  have body (n) : (loopBody test next).Runs (σ n) (σ (n + 1)) := runs_loopBody (hn (a, n)) (ht (a, n + 1))
  refine ⟨fun ex => ⟨_, Nat.find_spec ex, .seq (hi a) ((ht _).beside.seq ?_)⟩, fun v run => by_contra fun no => ?_⟩
  · have stop := (zero _).2 (Nat.find_spec ex)
    exact .along σ (Nat.find ex) rfl ((congrArg (fun b => regs [_, b]) stop).trans (regs_pair_zero _)) stop
      fun n lt => ⟨mt (zero n).1 (Nat.find_min ex lt), body n⟩
  · cases run with | seq first run =>
    cases run with | seq second run =>
    obtain rfl := first.unique (hi a)
    obtain rfl := second.unique (ht _).beside
    exact not_runs_loop σ (fun n => ⟨fun z => no ⟨n, (zero n).1 z⟩, body n⟩) run

theorem goedelNumber_succ (n : ℕ) : goedelNumber (n + 1) = 2 * goedelNumber n + 1 := Nat.one_mul _

/-- From a number to its Gödel number, and back. -/
theorem exists_conversions : ∃ read write : WhileProgram, ∀ n : ℕ,
    read.Maps n (goedelNumber n) ∧ write.Runs (regs [goedelNumber n]) (regs [0, n]) := by
  have zero : goedelNumber (0 : ℕ) = 0 := rfl
  refine ⟨(block [.drain 0 [1]]).seq (.loop 1 (block [.dec 1, .drain 0 [2, 2], .drain 2 [0], .inc 0])),
    .loop 0 (block [.dec 0, .halve 0 2, .drain 2 [0], .inc 1]), fun n => ⟨?_, ?_⟩⟩
  · refine .seq (u := regs [0, n]) (by run_block) (.along (fun k => regs [goedelNumber k, n - k]) n rfl
      (by simp [regs_pair_zero]) (by simp) fun k hk => ⟨by simp; omega, ?_⟩)
    simp only [goedelNumber_succ]
    run_block
  · refine .along (fun k => regs [goedelNumber (n - k), k]) n (regs_pair_zero _) (by simp [zero]) (by simp [zero])
      fun k hk => ?_
    simp only [show n - k = n - (k + 1) + 1 by omega, goedelNumber_succ]
    exact ⟨by simp, by run_block⟩

/-- A while program searches for a number `t` with `(n, t) ∈ D`, and puts `out (n, t)` in the counter 1. -/
theorem IsDecidable.exists_whileProgram {D : Set (ℕ × ℕ)} (h : IsDecidable D) {out : ℕ × ℕ → ℕ} (hout : TuringComputable out) :
    ∃ p : WhileProgram, ∀ n, ((∃ t, (n, t) ∈ D) → ∃ t, (n, t) ∈ D ∧ p.Runs (regs [n]) (regs [0, out (n, t)])) ∧
      ∀ v, p.Runs (regs [n]) v → ∃ t, (n, t) ∈ D := by
  obtain ⟨read, write, conv⟩ := exists_conversions
  obtain ⟨search, hs⟩ := h.exists_search
  obtain ⟨q, hq⟩ := hout.exists_maps
  refine ⟨read.seq (search.seq (q.seq write)), fun n => ⟨fun ex => ?_, fun v run => ?_⟩⟩
  · obtain ⟨t, ht, run⟩ := (hs n).1 ex
    exact ⟨t, ht, .seq (conv n).1 (.seq run (.seq (hq _) (conv _).2))⟩
  · cases run with | seq first run =>
    cases run with | seq second _ =>
    exact (hs n).2 _ (first.unique (conv n).1 ▸ second)

/-- A while program takes `x i` to `y i`, for computable sequences of which the first has no repetitions. -/
theorem TuringComputable.exists_whileProgram_of_injective {x y : ℕ → ℕ} (hx : TuringComputable x) (hy : TuringComputable y)
    (inj : Injective x) : ∃ p : WhileProgram, ∀ i, p.Runs (regs [x i]) (regs [0, y i]) := by
  obtain ⟨p, hp⟩ := IsDecidable.exists_whileProgram (D := {p | x p.2 = p.1}) (out := fun p => y p.2)
    (by computable) (by computable)
  refine ⟨p, fun i => ?_⟩
  obtain ⟨t, ht, run⟩ := (hp (x i)).1 ⟨i, rfl⟩
  obtain rfl : t = i := inj ht
  exact run

theorem TuringComputable.exists_whileProgram {f : ℕ → ℕ} (h : TuringComputable f) :
    ∃ p : WhileProgram, ∀ n, p.Runs (regs [n]) (regs [0, f n]) :=
  exists_whileProgram_of_injective (x := fun n => n) (by computable) h injective_id

/-- A while program computes any partial function whose graph is enumerable. -/
theorem IsEnumerable.exists_whileProgram {f : ℕ → Option ℕ} (h : IsEnumerable {p : ℕ × ℕ | f p.1 = some p.2}) :
    ∃ p : WhileProgram, ∀ n v, p.Runs (regs [n]) v ↔ ∃ y, f n = some y ∧ v = regs [0, y] := by
  obtain ⟨u, hu, onto⟩ := listable_pairs
  obtain ⟨D, hD, h⟩ := isEnumerable_iff.1 h
  obtain ⟨p, hp⟩ := IsDecidable.exists_whileProgram (D := {p | ((p.1, (u p.2).1), (u p.2).2) ∈ D})
    (out := fun p => (u p.2).1) (by computable) (by computable)
  refine ⟨p, fun n v => ⟨fun run => ?_, ?_⟩⟩
  · obtain ⟨t, ht, run'⟩ := (hp n).1 ((hp n).2 v run)
    exact ⟨(u t).1, (h (n, _)).2 ⟨_, ht⟩, run.unique run'⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := (h (n, y)).1 hy
    obtain ⟨i, hi⟩ := onto (y, s)
    obtain ⟨t, ht, run⟩ := (hp n).1 ⟨i, by simpa [hi] using hs⟩
    obtain rfl : y = (u t).1 := Option.some.inj (hy.symm.trans ((h (n, (u t).1)).2 ⟨_, ht⟩))
    exact run

theorem regs_zero_cons (y i : ℕ) : regs [0, y] i = if i = 1 then y else 0 := by rcases i with _ | _ | i <;> simp

/-- **Minsky's theorem.** For every partial computable function, some counter machine halts exactly where it is defined,
with the value in the counter 1 and zero in the others. -/
theorem IsEnumerable.exists_counterMachine {f : ℕ → Option ℕ} (h : IsEnumerable {p : ℕ × ℕ | f p.1 = some p.2}) :
    ∃ (k : ℕ) (M : CounterMachine (k + 2)), ∀ n c,
      M.HaltsWith n c ↔ ∃ y, f n = some y ∧ c = fun i => if i.val = 1 then y else 0 := by
  obtain ⟨p, hp⟩ := h.exists_whileProgram
  obtain ⟨k, M, hM⟩ := p.exists_counterMachine
  refine ⟨k, M, fun n c => ?_⟩
  simp only [hM, hp, ← regs_zero_cons]
  exact ⟨fun ⟨_, ⟨y, hy, e⟩, hc⟩ => ⟨y, hy, e ▸ hc⟩, fun ⟨y, hy, hc⟩ => ⟨_, ⟨y, hy, rfl⟩, hc⟩⟩

theorem TuringComputable.exists_counterMachine_of_injective {x y : ℕ → ℕ} (hx : TuringComputable x) (hy : TuringComputable y)
    (inj : Injective x) :
    ∃ (k : ℕ) (M : CounterMachine (k + 2)), ∀ n, M.HaltsWith (x n) fun i => if i.val = 1 then y n else 0 := by
  obtain ⟨p, hp⟩ := hx.exists_whileProgram_of_injective hy inj
  obtain ⟨k, M, hM⟩ := p.exists_counterMachine
  exact ⟨k, M, fun n => (hM ..).2 ⟨_, hp n, funext fun _ => (regs_zero_cons ..).symm⟩⟩

theorem TuringComputable.exists_counterMachine {f : ℕ → ℕ} (h : TuringComputable f) :
    ∃ (k : ℕ) (M : CounterMachine (k + 2)), ∀ n, M.HaltsWith n fun i => if i.val = 1 then f n else 0 :=
  exists_counterMachine_of_injective (x := fun n => n) (by computable) h injective_id

/-! ## Undecidability -/

/-- Every enumerable set is recognized by a Collatz-like map. -/
theorem IsEnumerable.exists_collatz {A : Set α} (h : IsEnumerable A) : ∃ (g : ℕ → ℕ) (d b q : ℕ),
    IsCollatzLike g ∧ g 0 = 0 ∧ ∀ a, a ∈ A ↔ ∃ t, g^[t] (d * (b ^ goedelNumber a - 1) + q) = 0 := by
  obtain ⟨D, hD, h⟩ := isEnumerable_iff.1 h
  obtain ⟨p, hp⟩ := hD.exists_search
  obtain ⟨k, M, hM⟩ := (p.seq (block [.drain 0 []])).exists_counterMachine
  obtain ⟨g, d, b, q, like, zero, hg⟩ := M.exists_collatz
  refine ⟨g, d, b, q, like, zero, fun a => ?_⟩
  rw [h, ← hg, hM]
  refine ⟨fun ex => ?_, fun ⟨_, run, _⟩ => ?_⟩
  · obtain ⟨n, _, run⟩ := (hp a).1 ex
    exact ⟨regs [], .seq run (by run_block), rfl⟩
  · cases run with | seq run _ => exact (hp a).2 _ run

/-- The diagonal argument, on the descriptions of Collatz-like maps together with their codings of inputs. -/
theorem exists_isEnumerable_not_isDecidable :
    ∃ K : Set (List (ℕ × ℕ) × ℕ × ℕ × ℕ), IsEnumerable K ∧ ¬IsDecidable K := by
  let map (T : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
    (T.getD (n % T.length) (0, 0)).1 * (n / T.length) + (T.getD (n % T.length) (0, 0)).2
  have number := computable_goedelNumber (α := List (ℕ × ℕ) × ℕ × ℕ × ℕ)
  refine ⟨{i | ∃ t, (map i.1)^[t] (i.2.1 * (i.2.2.1 ^ goedelNumber i - 1) + i.2.2.2) = 0},
    IsDecidable.isEnumerable_exists (by unfold map; computable), fun h => ?_⟩
  obtain ⟨g, d, b, q, ⟨m, pos, like⟩, _, hg⟩ := h.compl.isEnumerable.exists_collatz
  choose a _ affine using like
  obtain ⟨T, rfl⟩ : ∃ T, map T = g := ⟨(List.range m).map fun r => (a r, g r), funext fun n => by
    simp [map, Nat.mod_lt n pos, ← affine, Nat.div_add_mod]⟩
  exact not_iff_self (hg (T, d, b, q))

/-- **Conway's theorem.** For some Collatz-like map it is undecidable which numbers lead to 0. -/
theorem exists_undecidable_collatz : ∃ g, IsCollatzLike g ∧ g 0 = 0 ∧ ¬IsDecidable {n | ∃ t, g^[t] n = 0} := by
  obtain ⟨K, enum, no⟩ := exists_isEnumerable_not_isDecidable
  obtain ⟨g, d, b, q, like, zero, hg⟩ := enum.exists_collatz
  have number := computable_goedelNumber (α := List (ℕ × ℕ) × ℕ × ℕ × ℕ)
  exact ⟨g, like, zero, not_isDecidable_of_reduction no (fun a => d * (b ^ goedelNumber a - 1) + q) (by computable) hg⟩

/-- **Minsky's theorem.** One machine with two counters halts on an undecidable set of inputs. Both its counters are
zero whenever it halts. -/
theorem exists_undecidable_counterMachine :
    ∃ M : CounterMachine 2, ¬IsDecidable {n | M.Halts n} ∧ ∀ n c, M.HaltsWith n c → c = 0 := by
  obtain ⟨g, like, _, no⟩ := exists_undecidable_collatz
  obtain ⟨M, hM⟩ := like.exists_counterMachine
  exact ⟨M, fun h => no (h.congr fun n => ⟨fun h => ⟨0, (hM ..).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hM ..).1 h).1⟩),
    fun n c h => ((hM n c).1 h).2⟩

theorem IsCollatzLike.computable {g : ℕ → ℕ} (h : IsCollatzLike g) : TuringComputable g := by
  obtain ⟨m, pos, like⟩ := h
  choose a _ affine using like
  exact TuringComputable.congr
    (f := fun n => ((List.range m).map a).getD (n % m) 0 * (n / m) + ((List.range m).map g).getD (n % m) 0)
    (by computable) fun n => by simp [Nat.mod_lt n pos, ← affine, Nat.div_add_mod]

/-- Some enumerable set of numbers, which contains 0, is undecidable. -/
theorem exists_undecidable_enumerable : ∃ A : Set ℕ, IsEnumerable A ∧ ¬IsDecidable A ∧ 0 ∈ A := by
  obtain ⟨g, like, _, no⟩ := exists_undecidable_collatz
  have := like.computable
  exact ⟨_, IsDecidable.isEnumerable_exists (q := fun n t => g^[t] n = 0) (by computable), no, 0, rfl⟩

/-- **The halting problem** is undecidable for one fixed Turing machine. -/
theorem exists_undecidable_turingMachine :
    ∃ M : TuringMachine, ¬IsDecidable {x : List Bool | ∃ y t, M.Outputs x y t} :=
  let ⟨_, ⟨M, h⟩, no, _⟩ := exists_undecidable_enumerable
  ⟨M, not_isDecidable_of_reduction no (fun n => encode n) (by computable) h⟩

/-- A program lists an undecidable set without repetition. -/
theorem exists_undecidable_listing :
    ∃ x : ℕ → ℕ, TuringComputable x ∧ Injective x ∧ x 0 = 0 ∧ ¬IsDecidable (Set.range x) := by
  obtain ⟨A, enum, no, zero⟩ := exists_undecidable_enumerable
  obtain ⟨x, hx, inj, first, rfl⟩ := enum.exists_listing (fun fin => no (isDecidable_of_finite fin)) zero
  exact ⟨x, hx, inj, first, no⟩

end Complexity
