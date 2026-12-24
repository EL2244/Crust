import RamSpace.Background.Numerals
import RamSpace.Background.Printing
import RamSpace.Programs.Packing
import RamSpace.Space

/-!
# The whole output of a script

This is the loop of Section 7.1 again. The simulator computes one state after another in the same space, and prints what the
script prints in that state.
-/

namespace RamSpace

open Complexity Context

variable {α : Type} {Γ : Context α}

theorem Context.Fits.longer_words {t w : α → ℕ} (room : Γ.Fits fun a => spaceBound (t a) (w a)) (c : ℕ) :
    Γ.Fits fun a => spaceBound (t a) (c * w a) :=
  let ⟨k, le⟩ := spaceBound_const_mul c
  (room.room k).of_le fun _ => le _ _

open Processor in
/-- By Theorem 3.2, the program counter and the registers after `n` steps are computed, and so is whether the last word printed
was 1. -/
theorem Script.computes_run (p : Script) {n w : α → ℕ} {x : α → List Bool} (hx : Γ.Reads x) (hw : Γ.Computes w)
    (fits : Γ.Fits w) (hn : Γ.Computes n) (pos : ∀ a, 0 < w a) (room : Γ.Fits fun a => spaceBound (max (n a) 1) (w a)) :
    (Γ.Computes fun a => (p.run (w a) (x a) (n a)).pc) ∧ (∀ r, Γ.Computes fun a => (p.run (w a) (x a) (n a)).reg r) ∧
      Γ.Decides fun a => ((p.run (w a) (x a) (n a)).output.map BitVec.toNat).getLast? = some 1 := by
  obtain ⟨N, names⟩ := exists_namesBelow p
  let M (a) := machine p N (w a) (x a)
  have oracle : Γ.Oracle M :=
    have query := Computes.var (Γ := Γ) (β := fun a => Fin 6 × Long N (w a) × Long N (w a))
    (query.fst.finVal.lookup (List.finRange 6) (fun q k => (M q.1).answer (k.getD 0) q.2.2.1 q.2.2.2) fun _ =>
      computes_answer hw.weaken fits.weaken hx.weaken query.snd.fst query.snd.snd _).congr (by simp)
  have later := oracle.state ((Computes.const _).mul hw) (hn.max (.const 1))
    (fun a => Nat.mul_le_mul (names.two_le.trans (Nat.le_mul_of_pos_left N (Nat.succ_pos _))) (pos a))
    (fun _ => le_max_right ..) (room.longer_words _)
  have state : Γ.Computes fun a => (M a).state (n a) := (Computes.ite (hn.eq (.const 0)) oracle.start later).congr fun a => by
    cases n a
    exacts [rfl, by simp]
  have processor := computed_unpack hw fits state
  simp only [M, (run_machine names (pos _) _).1, unpack_pack names (pos _) (below_run names _)] at processor
  exact ⟨processor.pc.congr fun _ => (tracks_run ..).pc.symm,
    fun r => (processor.reg r).congr fun _ => congrFun (tracks_run ..).reg.symm r,
    (processor.accepts.eq (.const true)).congr fun _ => by rw [(tracks_run ..).accepts, decide_eq_true_iff]⟩

theorem Script.computes_printed (p : Script) {pc w : α → ℕ} {reg : ∀ a, ℕ → Word (w a)} (hw : Γ.Computes w) (fits : Γ.Fits w)
    (hpc : Γ.Computes pc) (hreg : ∀ r, Γ.Computes fun a => reg a r) :
    Γ.Computes fun a => Action.printed (reg a) p.code[pc a]? :=
  hpc.lookup p.code (fun a => Action.printed (reg a)) fun
    | some (.print r) => (Reads.wordBits hw (hreg r)).computes (by simpa only [length_wordBits])
    | some (.assign ..) | some (.load ..) | some (.store ..) | some (.jumpIfZero ..) | none => Computes.const ([] : List Bool)

/-- An input on which the script halts, with a bound on the time. -/
private structure Halting (p : Script) (w : ℕ → ℕ) where
  x : List Bool
  t : ℕ
  pos : 1 ≤ t
  halted : p.code.length ≤ (p.run (w x.length) x t).pc

theorem Script.exists_printer (p : Script) {w : ℕ → ℕ} (pos : ∀ n, 1 ≤ w n) (long : ∀ n, n ≤ 2 ^ w n)
    (constructible : SpaceConstructible w) : ∃ (T : TuringMachine) (c : ℕ), ∀ x t, 1 ≤ t →
      p.code.length ≤ (p.run (w x.length) x t).pc →
      OutputsInSpace T x ((p.run (w x.length) x t).output.flatMap wordBits) (c * spaceBound t (w x.length) + c) := by
  choose time early same running using fun a : Halting p w => exists_first_halt a.halted
  let Γ := initial (fun a : Halting p w => a.x) fun a => spaceBound a.t (w a.x.length)
  -- There is room for a word and for the number of a step.
  have all : Γ.Fits fun a => spaceBound a.t (w a.x.length) := .space
  have room := all.longer_words 2
  have two (n) : 2 ≤ 2 * w n := Nat.le_mul_of_pos_right 2 (pos n)
  have fits : Γ.Fits fun a => w a.x.length := room.of_le fun a => le_trans (by omega) (le_spaceBound a.pos (two _))
  have clock : Γ.Fits fun a => Nat.size (time a) :=
    room.of_le fun a => (Nat.size_le_size (early a)).trans (natSize_le_spaceBound a.pos (two _))
  have hx : Γ.Reads fun a => a.x := fits.reads_input fun _ => long _
  have hw := constructible.computes hx fits
  -- Each state up to the first halting one is computed. That gives the running time, and what each step prints.
  have states (n : Halting p w → ℕ) (le : ∀ a, n a ≤ time a + 1) :=
    p.computes_run (Γ := Γ.ext fun a => Fin (n a)) hx.weaken hw.weaken fits.weaken (.finVal .var) (fun _ => pos _) <|
      all.weaken.of_le fun ⟨a, i, _⟩ =>
        spaceBound_le_spaceBound (max_le (show i ≤ a.t by have := le a; have := early a; omega) a.pos) le_rfl
  have htime : Γ.Computes time := .least (fun a i => p.code.length ≤ (p.run (w a.x.length) a.x i).pc)
    (fun a i le => by
      rcases le.lt_or_eq with lt | rfl
      exacts [iff_of_false (running a i lt).not_ge lt.ne, iff_of_true (same a ▸ a.halted) rfl])
    clock ((Computes.const _).le (states _ fun _ => le_rfl).1)
  obtain ⟨pc, reg, -⟩ := states time fun _ => Nat.le_succ _
  obtain ⟨T, c, prints⟩ := htime.exists_printer
    (fun a i => Action.printed (p.run (w a.x.length) a.x i).reg p.code[(p.run (w a.x.length) a.x i).pc]?) <|
    p.computes_printed hw.weaken fits.weaken pc reg
  refine ⟨T, c, fun x t pos halted => ?_⟩
  rw [← same ⟨x, t, pos, halted⟩, output_eq]
  exact prints ⟨x, t, pos, halted⟩

end RamSpace
