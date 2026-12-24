import SatTimeSpace.Definitions.Classes
import SatTimeSpace.Programs.Language
/-!
# Compiling structured programs to the RAM

A compiled program ends by answering whether register 0 is nonzero. `Runs.on_path` and `Runs.on_ram`
carry a proof in the program logic to the nondeterministic and the deterministic RAM.
-/
namespace SatTimeSpace.Programs
open RAM Function

/-! ## The compiler -/

def Source.storeIn (dst : Operand) : Source → Nondeterministic
  | .const c => .ordinary (.const dst c)
  | .op o a b => .ordinary (.bin o dst a b)
  | .read a => .ordinary (.read dst a)
  | .length => .ordinary (.length dst)
  | .guess => .guess dst

def jump (r target : ℕ) : Nondeterministic := .ordinary (.jumpIfZero (.direct r) target)

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .set _ _ => 1
  | .seq p q => p.size + q.size
  | .branch _ zero nonzero => 1 + nonzero.size + 1 + zero.size
  | .loop _ body => 1 + body.size + 1

/-- The instructions, if the first of them has the number `pc`. -/
def Stmt.compile : Stmt → ℕ → List Nondeterministic
  | .skip, _ => []
  | .set dst e, _ => [e.storeIn dst]
  | .seq p q, pc => p.compile pc ++ q.compile (pc + p.size)
  | .branch r zero nonzero, pc =>
    jump r (pc + 1 + nonzero.size + 1) :: (nonzero.compile (pc + 1) ++
      jump 1 (pc + 1 + nonzero.size + 1 + zero.size) :: zero.compile (pc + 1 + nonzero.size + 1))
  | .loop r body, pc => jump r (pc + 1 + body.size + 1) :: (body.compile (pc + 1) ++ [jump 1 pc])

def Stmt.nondeterministic (p : Stmt) : List Nondeterministic :=
  p.compile 0 ++ [jump 0 (p.size + 2), .ordinary (.halt true), .ordinary (.halt false)]

/-- The same program with 0 for every guess. -/
def Stmt.deterministic (p : Stmt) : List Instruction :=
  p.nondeterministic.map fun
    | .ordinary i => i
    | .guess dst => .const dst 0

theorem Stmt.length_compile (p : Stmt) (pc : ℕ) : (p.compile pc).length = p.size := by
  induction p generalizing pc <;> simp [compile, size, *] <;> omega

/-- The program `P` has these instructions from the number `pc` on. -/
def HasAt (P : List Nondeterministic) : ℕ → List Nondeterministic → Prop
  | _, [] => True
  | pc, i :: rest => P[pc]? = some i ∧ HasAt P (pc + 1) rest

variable {P : List Nondeterministic} {E : Setting} {a t pc : ℕ} {R : ℕ → ℕ} {p : Stmt}
  {post : (ℕ → ℕ) → ℕ → Prop}

theorem hasAt_append {l l' : List Nondeterministic} :
    HasAt P pc (l ++ l') ↔ HasAt P pc l ∧ HasAt P (pc + l.length) l' := by
  induction l generalizing pc with
  | nil => simp [HasAt]
  | cons i l ih => simp [HasAt, ih, and_assoc, add_assoc, add_comm 1]

theorem hasAt_suffix (before l : List Nondeterministic) : HasAt (before ++ l) before.length l := by
  induction l generalizing before with
  | nil => trivial
  | cons i l ih => exact ⟨by simp, by simpa using ih (before ++ [i])⟩

/-! ## The program logic is sound -/

/-- A computation path on the argument `a`. Both `RAM.path` and `RAM.run` are cases of it. -/
def trace (P : List Nondeterministic) (E : Setting) (a : ℕ) : ℕ → Config
  | 0 => .initial a
  | t + 1 =>
    let C := trace P E a t
    match P[C.pc]? with
    | some (.ordinary i) => i.exec E.input C
    | some (.guess dst) => C.put dst (E.guesses t).toNat
    | none => C

def Setting.Fits (E : Setting) (R : ℕ → ℕ) : Prop := ∀ r, R r ≤ E.bound ∧ (R r ≠ 0 → r < E.registers)

/-- The path is at the instruction `pc` at time `t`, and has kept to the limits so far. -/
structure Arrives (P : List Nondeterministic) (E : Setting) (a pc : ℕ) (R : ℕ → ℕ) (t : ℕ) : Prop where
  config : trace P E a t = ⟨pc, R⟩
  zero : R 1 = 0
  fits : ∀ u ≤ t, E.Fits (trace P E a u).reg

theorem Arrives.fits_now (h : Arrives P E a pc R t) : E.Fits R := by
  simpa only [h.config] using h.fits t le_rfl

theorem Arrives.next {pc' : ℕ} {R' : ℕ → ℕ} (h : Arrives P E a pc R t)
    (config : trace P E a (t + 1) = ⟨pc', R'⟩) (zero : R' 1 = 0) (fits : E.Fits R') :
    Arrives P E a pc' R' (t + 1) := by
  refine ⟨config, zero, fun u hu => ?_⟩
  obtain earlier | rfl := Nat.le_succ_iff.1 hu
  exacts [h.fits u earlier, by rwa [Nat.succ_eq_add_one, config]]

theorem Arrives.taken {r target : ℕ} (h : Arrives P E a pc R t) (found : P[pc]? = some (jump r target))
    (test : R r = 0) : Arrives P E a target R (t + 1) :=
  h.next (by simp [trace, h.config, found, jump, Instruction.exec, Config.get, Config.addr, test])
    h.zero h.fits_now

theorem Arrives.passed {r target : ℕ} (h : Arrives P E a pc R t) (found : P[pc]? = some (jump r target))
    (test : R r ≠ 0) : Arrives P E a (pc + 1) R (t + 1) :=
  h.next (by simp [trace, h.config, found, jump, Instruction.exec, Config.get, Config.addr, test])
    h.zero h.fits_now

theorem Runs.sound (h : Runs E p R t post) (code : HasAt P pc (p.compile pc))
    (here : Arrives P E a pc R t) : ∃ R t, post R t ∧ Arrives P E a (pc + p.size) R t := by
  induction p generalizing R t pc post <;>
    simp only [Stmt.compile, HasAt, hasAt_append, Stmt.length_compile, Stmt.size, ← add_assoc] at code ⊢
  case skip => exact ⟨R, t, h, here⟩
  case set dst e =>
    obtain ⟨spared, low, small, h⟩ := h
    refine ⟨_, _, h, here.next ?_ ((update_of_ne spared.symm ..).trans here.zero) fun r => ?_⟩
    · simp only [trace, here.config, code.1]
      rcases e with _ | ⟨_, _ | _, _ | _⟩ | (_ | _) | _ | _ <;> cases dst <;> rfl
    · rw [update_apply]
      split_ifs with same
      exacts [⟨small, fun _ => same ▸ low⟩, here.fits_now r]
  case seq p q ihp ihq =>
    obtain ⟨R, t, h, here⟩ := ihp (runs_seq.1 h) code.1 here
    exact ihq h code.2 here
  case branch r p q ihp ihq =>
    rw [runs_branch] at h
    split_ifs at h with test
    · exact ihp h code.2.2.2 (here.taken code.1 test)
    · obtain ⟨R, t, h, here⟩ := ihq h code.2.1 (here.passed code.1 test)
      exact ⟨R, _, h, here.taken code.2.2.1 here.zero⟩
  case loop r body ih =>
    obtain ⟨rounds, I, start, round, exit⟩ := h
    have each : ∀ i ≤ rounds, ∃ R t, I i R t ∧ Arrives P E a pc R t := fun i hi => by
      induction i with
      | zero => exact ⟨R, t, start, here⟩
      | succ i before =>
        obtain ⟨R, t, holds, here⟩ := before (by omega)
        obtain ⟨test, runs⟩ := round i hi R t holds
        obtain ⟨R, t, holds, here⟩ := ih runs code.2.1 (here.passed code.1 test)
        exact ⟨R, _, holds, here.taken code.2.2.1 here.zero⟩
    obtain ⟨R, t, holds, here⟩ := each rounds le_rfl
    exact ⟨R, _, (exit R t holds).2, here.taken code.1 (exit R t holds).1⟩

/-- The whole program halts one step after its body ends. -/
theorem Runs.halts (h : Runs E p (Config.initial a).reg 0 post) (fits : E.Fits (Config.initial a).reg) :
    ∃ R T pc, post R T ∧ p.nondeterministic[pc]? = some (.ordinary (.halt (R 0 != 0))) ∧
      ∀ t, T + 1 ≤ t → Arrives p.nondeterministic E a pc R t := by
  have code : HasAt p.nondeterministic 0 (_ ++ _) := hasAt_suffix [] p.nondeterministic
  simp only [hasAt_append, HasAt, Stmt.length_compile, zero_add] at code
  obtain ⟨R, T, holds, here⟩ := h.sound (a := a) code.1 ⟨rfl, rfl, fun u hu => by rwa [Nat.le_zero.1 hu]⟩
  rw [zero_add] at here
  obtain ⟨pc, found, here⟩ : ∃ pc, p.nondeterministic[pc]? = some (.ordinary (.halt (R 0 != 0))) ∧
      Arrives p.nondeterministic E a pc R (T + 1) := by
    by_cases test : R 0 = 0
    · exact ⟨_, by rw [test]; exact code.2.2.2.1, here.taken code.2.1 test⟩
    · exact ⟨_, by rw [bne_iff_ne.2 test]; exact code.2.2.1, here.passed code.2.1 test⟩
  refine ⟨R, T, pc, holds, found, fun t later => ?_⟩
  induction t, later using Nat.le_induction with
  | base => exact here
  | succ t _ ih => exact ih.next (by simp [trace, ih.config, found, Instruction.exec]) ih.zero ih.fits_now

/-- What the program logic says about a path of the nondeterministic RAM. -/
theorem Runs.on_path {b : Bool} {T : ℕ}
    (h : Runs E p (Config.initial 0).reg 0 fun R t => R 0 = b.toNat ∧ t < T) :
    PathAnswers p.nondeterministic E.input E.guesses b T ∧
      ∀ t r, (path p.nondeterministic E.input E.guesses t).reg r ≤ E.bound := by
  have same : ∀ t, path p.nondeterministic E.input E.guesses t = trace p.nondeterministic E 0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [path, trace, ih]; rfl
  obtain ⟨R, t, pc, ⟨answer, fast⟩, found, stays⟩ := h.halts (by simp [Setting.Fits, Config.initial])
  simp only [PathAnswers, same, (stays T fast).config, found, answer]
  exact ⟨by cases b <;> rfl, fun u r => ((stays (u + T) (by omega)).fits u (by omega) r).1⟩

theorem run_eq_trace (p : Stmt) (x : List Bool) (registers bound a t : ℕ) :
    run p.deterministic x a t = trace p.nondeterministic ⟨x, fun _ => false, registers, bound⟩ a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, trace, ih]
    simp only [Stmt.deterministic, List.getElem?_map]
    generalize trace _ _ a t = C
    rcases p.nondeterministic[C.pc]? with _ | _ | _ <;> rfl

/-- What the program logic says about the deterministic RAM. -/
theorem Runs.on_ram {x : List Bool} {registers bound v T s : ℕ}
    (h : Runs ⟨x, fun _ => false, registers + 1, bound⟩ p (Config.initial a).reg 0
      fun R t => R 0 = v ∧ t < T)
    (argument : a ≤ bound) (few : registers < s) (short : bound < 2 ^ s) :
    p.deterministic[(run p.deterministic x a T).pc]? = some (.halt (v != 0)) ∧
      (run p.deterministic x a T).reg 0 = v ∧ ∀ t ≤ T, (run p.deterministic x a t).InSpace s := by
  have same := run_eq_trace p x (registers + 1) bound a
  obtain ⟨R, t, pc, ⟨answer, fast⟩, found, stays⟩ :=
    h.halts fun r => by simp only [Config.initial, Pi.single_apply]; split_ifs <;> omega
  simp only [same, (stays T fast).config]
  refine ⟨by simp [Stmt.deterministic, found, answer], answer, fun u hu => ?_⟩
  have fits := (stays T fast).fits u hu
  exact ⟨Set.Nat.encard_range s ▸ Set.encard_le_encard fun r used => ((fits r).2 used).trans_le few,
    fun r => (fits r).1.trans_lt short⟩

theorem Runs.answers {x : List Bool} {b : Bool} {registers bound T s : ℕ}
    (h : Runs ⟨x, fun _ => false, registers + 1, bound⟩ p (Config.initial 0).reg 0
      fun R t => R 0 = b.toNat ∧ t < T)
    (few : registers < s) (short : bound < 2 ^ s) : RAM.Answers p.deterministic x b T s := by
  obtain ⟨halts, -, space⟩ := h.on_ram (Nat.zero_le _) few short
  exact ⟨by cases b <;> exact halts, space⟩

theorem Runs.fits_on_ram {x : List Bool} {registers bound : ℕ}
    (h : Runs ⟨x, fun _ => false, registers, bound⟩ p (Config.initial 0).reg 0 post) (t : ℕ) :
    Setting.Fits ⟨x, fun _ => false, registers, bound⟩ (run p.deterministic x 0 t).reg := by
  obtain ⟨_, T, _, -, -, stays⟩ := h.halts (by simp [Setting.Fits, Config.initial])
  exact run_eq_trace p x registers bound 0 t ▸ (stays (t + T + 1) (by omega)).fits t (by omega)

end SatTimeSpace.Programs
