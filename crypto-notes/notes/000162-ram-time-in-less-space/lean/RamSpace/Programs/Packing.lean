import RamSpace.Programs.Operations
import RamSpace.Programs.Processor

/-!
# A script is a word RAM

The processor of a script is packed into one long word, and each action becomes one step of a machine in the sense of
Definition 3.1. A cell of the script's memory is a cell of the machine's, padded with zeros.
-/

namespace RamSpace

namespace Processor

variable {w : ℕ} (p : Script) (N : ℕ)

/-! ## A processor as a word -/

/-- A long word has `N + 4` fields of `N * w` bits. -/
abbrev Long (w : ℕ) : Type := Word ((N + 4) * N * w)

/-- The contents of the fields. The first two bits say whether the script has halted and whether it accepts. -/
def fields (s : Processor w) : ℕ → ℕ
  | 0 => 2 * s.accepts.toNat + (decide (p.code.length ≤ s.pc)).toNat
  | 1 => s.pc
  | 2 => s.address.toNat
  | 3 => s.data.toNat
  | r + 4 => (s.reg r).toNat

def pack (s : Processor w) : Long N w := .ofNat _ (ofDigits (2 ^ (N * w)) fun i : Fin (N + 4) => s.fields p i % 2 ^ (N * w))

def field (u : Long N w) (i : ℕ) : ℕ := u.toNat / (2 ^ (N * w)) ^ i % 2 ^ (N * w)

def unpack (u : Long N w) : Processor w where
  pc := field N u 1
  reg r := .ofNat w (field N u (r + 4))
  address := .ofNat w (field N u 2)
  data := .ofNat w (field N u 3)
  accepts := u.getLsbD 1

def pad (u : Word w) : Long N w := .ofNat _ u.toNat

/-- The machine that runs the script on the input `x`. -/
def machine (w : ℕ) (x : List Bool) : RamSpace.Machine ((N + 4) * N * w) where
  start := (start (p.start w x)).pack p N
  init u := pad N ((p.start w x).mem (.ofNat w u.toNat))
  raddr u := pad N ((unpack N u).source p.code[(unpack N u).pc]?)
  next u v := ((unpack N u).exec x (.ofNat w v.toNat) p.code[(unpack N u).pc]?).pack p N
  waddr u := pad N (unpack N u).address
  wdata u := pad N (unpack N u).data

variable {p N}

section Simulation

variable (names : NamesBelow p N) (pos : 0 < w) {s : Processor w} {x : List Bool}
include names pos

theorem field_pack (below : s.Below N) (i : ℕ) : field N (s.pack p N) i = s.fields p i := by
  have two := names.two_le
  have small : 2 ^ N ≤ 2 ^ (N * w) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right N pos)
  have word (u : Word w) : u.toNat < 2 ^ (N * w) := u.toNat_lt_twoPow_of_le (Nat.le_mul_of_pos_left w (by omega))
  have fits : ∀ i, s.fields p i < 2 ^ (N * w)
    | 0 => by
      have := Nat.pow_le_pow_right two_pos two
      have := s.accepts.toNat_lt
      have := (decide (p.code.length ≤ s.pc)).toNat_lt
      rw [fields]
      omega
    | 1 => (below.1.trans Nat.lt_two_pow_self).trans_le small
    | 2 | 3 | _ + 4 => word _
  have all : 2 ^ ((N + 4) * N * w) = (2 ^ (N * w)) ^ (N + 4) := by rw [mul_assoc, pow_mul']
  rcases lt_or_ge i (N + 4) with lt | ge
  · simp only [field, pack, Nat.mod_eq_of_lt (fits _), BitVec.toNat_ofNat, all]
    rw [Nat.mod_eq_of_lt (ofDigits_lt fun _ => fits _)]
    exact ofDigits_digit (fun _ => fits _) ⟨i, lt⟩
  · obtain ⟨r, rfl⟩ : ∃ r, i = r + 4 := ⟨i - 4, by omega⟩
    rw [fields, below.2 r (by omega), field,
      Nat.div_eq_of_lt ((s.pack p N).isLt.trans_le (all ▸ Nat.pow_le_pow_right (Nat.two_pow_pos _) ge))]
    rfl

theorem getLsbD_pack (below : s.Below N) :
    (s.pack p N).getLsbD 0 = decide (p.code.length ≤ s.pc) ∧ (s.pack p N).getLsbD 1 = s.accepts := by
  have bit (j) (lt : j < 2) : (s.pack p N).getLsbD j = (s.fields p 0).testBit j := by
    have : j < N * w := lt.trans_le (Nat.mul_le_mul names.two_le pos)
    rw [← field_pack names pos below, field, pow_zero, Nat.div_one, Nat.testBit_mod_two_pow, decide_eq_true this]
    rfl
  rw [bit 0 (by decide), bit 1 (by decide), fields]
  cases s.accepts <;> cases decide (p.code.length ≤ s.pc) <;> decide

theorem unpack_pack (below : s.Below N) : unpack N (s.pack p N) = s := by
  simp only [unpack, field_pack names pos below, getLsbD_pack names pos below, fields, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

omit pos in
theorem toNat_pad (u : Word w) : (pad N u).toNat = u.toNat :=
  (BitVec.toNat_ofNat ..).trans <| Nat.mod_eq_of_lt <| u.toNat_lt_twoPow_of_le <|
    Nat.le_mul_of_pos_left w (Nat.mul_pos (Nat.succ_pos _) (Nat.zero_lt_of_lt names.length))

/-- The machine follows the script step by step. -/
theorem run_machine (t : ℕ) : (machine p N w x).state t = (run p w x t).pack p N ∧
    ∀ α, (machine p N w x).memory t (pad N α) = pad N ((p.run w x t).mem α) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun α => congrArg (fun β => pad N ((p.start w x).mem β)) ?_⟩
    rw [toNat_pad names, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | succ t ih =>
    let M := machine p N w x
    have state : M.state (t + 1) = (run p w x (t + 1)).pack p N := by
      show M.next (M.state t) (M.memory t (M.raddr (M.state t))) = _
      rw [show M.memory t (M.raddr _) = _ from ih.2 _, ih.1]
      simp only [M, machine, unpack_pack names pos (below_run names t), toNat_pad names]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, run]
    refine ⟨state, fun α => ?_⟩
    show Function.update (M.memory t) (pad N (unpack N (M.state (t + 1))).address) (pad N (unpack N (M.state (t + 1))).data)
      (pad N α) = _
    rw [Function.update_apply, state, unpack_pack names pos (below_run names _), ih.2, mem_succ, apply_ite (pad N)]
    simp only [BitVec.toNat_eq (x := pad N α), toNat_pad names, ← BitVec.toNat_eq]

theorem haltsWith_machine {b : Bool} {t : ℕ} (h : p.Answers w x b t) : (machine p N w x).HaltsWith b t := by
  simp only [Machine.HaltsWith, (run_machine names pos _).1, getLsbD_pack names pos (below_run names _),
    (tracks_run p w x _).pc, (tracks_run p w x _).accepts, decide_eq_true_eq, decide_eq_false_iff_not]
  obtain ⟨first, early, same, running⟩ := Script.exists_first_halt h.1
  obtain ⟨halted, output⟩ := h
  rw [← same] at halted output
  rcases first with _ | i
  · exact nomatch output
  refine ⟨i, early, halted, fun j lt => Nat.not_le.2 (running _ (by omega)), ?_⟩
  rw [output]
  cases b <;> rfl

end Simulation

/-! ## The maps of the machine run in space `O(w)` -/

open Context

variable {α : Type} {Γ : Context α} {w : α → ℕ} {s : ∀ a, Processor (w a)} {x : α → List Bool}

/-- Every part of the processor is computed. -/
structure Computed (Γ : Context α) (s : ∀ a, Processor (w a)) : Prop where
  pc : Γ.Computes fun a => (s a).pc
  reg (r : ℕ) : Γ.Computes fun a => (s a).reg r
  address : Γ.Computes fun a => (s a).address
  data : Γ.Computes fun a => (s a).data
  accepts : Γ.Computes fun a => (s a).accepts

theorem Computed.source (h : Computed Γ s) (i : Option Action) : Γ.Computes fun a => (s a).source i := by
  rcases i with _ | ⟨⟨⟩⟩ <;> first | exact h.address | exact h.reg _

variable (hw : Γ.Computes w) (fits : Γ.Fits w)
include hw fits

theorem computed_unpack {u : ∀ a, Long N (w a)} (hu : Γ.Computes u) : Computed Γ fun a => unpack N (u a) := by
  constructor <;> intros <;> simp only [unpack, field] <;> space

theorem Computed.pack (h : Computed Γ s) : Γ.Computes fun a => (s a).pack p N := by
  obtain ⟨pc, reg, address, data, accepts⟩ := h
  have field (i) : Γ.Computes fun a => (s a).fields p i % 2 ^ (N * w a) := by
    rcases i with _ | _ | _ | _ | r <;> simp only [fields] <;> space
  have digits (k) (d : α → Fin k → ℕ) (h : ∀ i, Γ.Computes fun a => d a i) :
      Γ.Computes fun a => ofDigits (2 ^ (N * w a)) (d a) := by
    induction k with
    | zero => exact .const 0
    | succ k ih => simp only [ofDigits_succ]; space [h 0, ih (fun a i => d a i.succ) fun _ => h _]
  unfold Processor.pack
  space [digits (N + 4) _ fun i => field i]

theorem computed_start (hx : Γ.Reads x) : Computed Γ fun a => start (p.start (w a) (x a)) := by
  have zero := hw.wordOfNat fits (.const 0)
  refine ⟨.const 0, fun r => ?_, zero, p.memory.computes hw fits hx fun _ => zero, .const false⟩
  simp only [start, Script.start]
  rcases p.registers[r]? with _ | f
  exacts [zero, f.computes hw fits hx fun _ => zero]

theorem Computed.exec {v : ∀ a, Word (w a)} (h : Computed Γ s) (hx : Γ.Reads x) (hv : Γ.Computes v) (i : Option Action) :
    Computed Γ fun a => (s a).exec (x a) (v a) i := by
  obtain ⟨pc, reg, address, data, accepts⟩ := h
  have formula (f : Formula) : Γ.Computes fun a => f.eval (x a) (s a).reg := f.computes hw fits hx reg
  rcases i with _ | ⟨⟨⟩⟩ <;> constructor <;> intros <;> simp only [Processor.exec, assign, Function.update_apply] <;> space

theorem computes_answer {u v : ∀ a, Long N (w a)} (hx : Γ.Reads x) (hu : Γ.Computes u) (hv : Γ.Computes v) (k : Fin 6) :
    Γ.Computes fun a => (machine p N (w a) (x a)).answer k (u a) (v a) := by
  have hs := computed_unpack hw fits hu
  have padded {u : ∀ a, Word (w a)} (h : Γ.Computes u) : Γ.Computes fun a => pad N (u a) := by unfold pad; space
  match k with
  | 0 => exact ((computed_start (p := p) hw fits hx).pack (p := p) (N := N) hw fits).congr fun _ => rfl
  | 1 => exact (padded (p.memory.computes hw fits hx fun _ => hw.wordOfNat fits hu.wordToNat)).congr fun _ => rfl
  | 2 => exact (padded (hs.pc.lookup p.code _ hs.source)).congr fun _ => rfl
  | 3 => exact (hs.pc.lookup p.code _ fun i =>
      (hs.exec hw fits hx (hw.wordOfNat fits hv.wordToNat) i).pack (p := p) (N := N) hw fits).congr fun _ => rfl
  | 4 => exact (padded hs.address).congr fun _ => rfl
  | 5 => exact (padded hs.data).congr fun _ => rfl

end Processor

/-- **A script is a special case of Definition 3.3.** -/
theorem Script.exists_ram (p : Script) : ∃ c : ℕ, ∀ w : ℕ → ℕ, (∀ n, 1 ≤ w n ∧ n ≤ 2 ^ w n) →
    ∃ R : RAM, (∀ n, R.w n = c * w n) ∧ ∀ x b t, p.Answers (w x.length) x b t → (R.machine x).HaltsWith b t := by
  obtain ⟨N, names⟩ := exists_namesBelow p
  refine ⟨(N + 4) * N, fun w length => ?_⟩
  have factor : 2 ≤ (N + 4) * N := names.two_le.trans (Nat.le_mul_of_pos_left N (Nat.succ_pos _))
  have two (n) : 2 ≤ (N + 4) * N * w n := Nat.mul_le_mul factor (length n).1
  have addresses (n) : n ≤ 2 ^ ((N + 4) * N * w n) :=
    (length n).2.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by omega)))
  let M (x : List Bool) := Processor.machine p N (w x.length) x
  have uniform := uniform_of_computes (fun n => Nat.zero_lt_of_lt (two n)) addresses M fun k hx hw fits hu hv =>
    Processor.computes_answer ((hw.div (.const _)).congr fun _ => (Nat.mul_div_cancel_left _ (by omega)).symm)
      (fits.of_le fun _ => Nat.le_mul_of_pos_left _ (by omega)) hx hu hv k
  exact ⟨⟨_, two, addresses, M, uniform⟩, fun _ => rfl, fun _ _ _ => Processor.haltsWith_machine names (length _).1⟩

end RamSpace
