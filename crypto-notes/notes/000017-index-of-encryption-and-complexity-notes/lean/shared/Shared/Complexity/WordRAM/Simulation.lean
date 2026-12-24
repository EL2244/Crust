import Shared.Complexity.WordRAM.Fast.Step
import Shared.Complexity.PolyTime.Binary.Digits

/-! # Steps of the word RAM in polynomial time

With words of logarithmic length the whole memory is a table of polynomial size. -/

noncomputable section

namespace Complexity.WordRAM

/-- A configuration with its first `K` registers, as lists of numbers. -/
def Config.table {w : ℕ} (K : ℕ) (c : Config w) : ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  (c.pc, (List.range K).map fun r => (c.reg r).toNat, (List.range (2 ^ w)).map fun i => (c.mem (.ofNat w i)).toNat, c.stream, c.output)

/-- A bound on the registers that an instruction reads. -/
def Instr.top : Instr → ℕ
  | .op _ _ a b | .store a b => a + b
  | .load _ a | .input _ a | .print a | .jumpIfZero a _ => a
  | _ => 0

variable {α : Type} {e : α → Tree} {w t : α → ℕ} {x r : α → List ℕ} {c : ∀ a, Config (w a)} {K : ℕ}

theorem ptime_op (hM : PTime e fun a => 2 ^ w a) (o : Op) {u v : ∀ a, BitVec (w a)} (hu : PTime e fun a => (u a).toNat)
    (hv : PTime e fun a => (v a).toNat) : PTime e fun a => (o.eval (u a) (v a)).toNat := by
  have small : PBound e fun a => (o.eval (u a) (v a)).toNat := hM.pbound.of_le fun _ => (BitVec.isLt _).le
  have shift {n : α → ℕ} (hn : PTime e n) : PTime e fun a => n a >>> (v a).toNat :=
    (hn.btime.shiftRight hv).ptime (hn.pbound.of_le fun _ => Nat.shiftRight_le ..)
  cases o with
  | add => exact ((hu.addNat hv).modNat hM).congr fun _ => BitVec.toNat_add ..
  | sub => exact (((hM.subNat hv).addNat hu).modNat hM).congr fun _ => BitVec.toNat_sub ..
  | mul => exact ((hu.mulNat hv).modNat hM).congr fun _ => BitVec.toNat_mul ..
  | div => exact (hu.divNat hv).congr fun _ => BitVec.toNat_udiv
  | mod => exact (hu.modNat hv).congr fun _ => BitVec.toNat_umod
  | and => exact (hu.btime.and hv.btime).ptime small
  | or => exact (hu.btime.or hv.btime).ptime small
  | xor => exact (hu.btime.xor hv.btime).ptime small
  | shiftLeft => exact ((hu.mulNat (hM.divNat (shift hM))).modNat hM).congr fun _ => BitVec.toNat_shiftLeft.trans (shiftLeft_mod_eq ..)
  | shiftRight => exact (shift hu).congr fun _ => BitVec.toNat_ushiftRight ..
  | less =>
    have h : PTime e fun a => (if (u a).toNat < (v a).toNat then 1 else 0) % 2 ^ w a := .modNat (by ptime) hM
    exact h.congr fun _ => by simp only [Op.eval, BitVec.lt_def]; split_ifs <;> rfl

theorem ptime_exec (hM : PTime e fun a => 2 ^ w a) (hx : PTime e x) (hc : PTime e fun a => (c a).table K) (i : Instr) (lt : i.top < K) :
    PTime e fun a => (i.exec (x a) (c a)).table K := by
  have pc : PTime e fun a => (c a).pc + 1 := hc.fst.addNat (.const 1)
  have regs := hc.snd.fst
  have mem := hc.snd.snd.fst
  have stream : PTime e fun a => (c a).stream := hc.snd.snd.snd.fst
  have out := hc.snd.snd.snd.snd
  have reg (r : ℕ) (lt : r < K) : PTime e fun a => ((c a).reg r).toNat :=
    (regs.getD (.const r) (.const 0)).congr fun _ => by simp [Config.table, lt]
  have set {n k v : α → ℕ} {f : α → ℕ → ℕ} (hn : PTime e n) (hl : PTime e fun a => (List.range (n a)).map (f a)) (hk : PTime e k)
      (hv : PTime e v) : PTime e fun a => (List.range (n a)).map fun i => if i = k a then v a else f a i := by
    obtain ⟨l, hl, eq⟩ : ∃ l : α → List ℕ, PTime e l ∧ ∀ a, l a = (List.range (n a)).map (f a) := ⟨_, hl, fun _ => rfl⟩
    have h : PTime e fun a => (List.range (n a)).map fun i => if i = k a then v a else (l a).getD i 0 := by ptime
    exact h.congr fun a => List.map_congr_left fun i mem => by simp [eq, List.mem_range.1 mem]
  have word {n : α → ℕ} (hn : PTime e n) : PTime e fun a => (BitVec.ofNat (w a) (n a)).toNat :=
    (hn.modNat hM).congr fun _ => BitVec.toNat_ofNat ..
  have update (d : ℕ) {v : ∀ a, BitVec (w a)} (hv : PTime e fun a => (v a).toNat) :
      PTime e fun a => (List.range K).map fun r => (if r = d then v a else (c a).reg r).toNat :=
    (set (.const K) regs (.const d) hv).congr fun _ => List.map_congr_left fun _ _ => apply_ite ..
  have assign (d : ℕ) {v : ∀ a, BitVec (w a)} (hv : PTime e fun a => (v a).toNat) : PTime e fun a => ((c a).assign d (v a)).table K :=
    pc.pair ((update d hv).pair hc.snd.snd)
  cases i <;> simp only [Instr.top] at lt
  case const d v => exact assign d (word (.const v))
  case op o d a b => exact assign d (ptime_op hM o (reg a (by omega)) (reg b (by omega)))
  case load d r => exact assign d ((mem.getD (reg r lt) (.const 0)).congr fun a => by simp [Config.table, ((c a).reg r).isLt])
  case store a b =>
    refine pc.pair (regs.pair (.pair ((set hM mem (reg a (by omega)) (reg b (by omega))).congr fun _ => ?_) hc.snd.snd.snd))
    exact List.map_congr_left fun i mem => (apply_ite ..).trans
      (if_congr (by rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (List.mem_range.1 mem)]) rfl rfl)
  case input d a => exact assign d (word (hx.getD (reg a lt) (.const 0)))
  case length d => exact assign d (word hx.length)
  case draw d =>
    have head : PTime e fun a => (c a).stream.headD 0 := (stream.getD (.const 0) (.const 0)).congr fun a => by cases (c a).stream <;> rfl
    exact pc.pair ((update d (word head)).pair (mem.pair (stream.tail.pair out)))
  case print a => exact pc.pair (regs.pair (mem.pair (stream.pair (out.append ((reg a lt).cons .nil)))))
  case jumpIfZero r target =>
    exact .pair ((PTime.ite (.eq (reg r lt) (word (.const 0))) (.const target) pc).congr fun _ => if_congr BitVec.toNat_inj.symm rfl rfl) hc.snd

theorem ptime_next (hM : PTime e fun a => 2 ^ w a) (hx : PTime e x) (hc : PTime e fun a => (c a).table K) (p : Program)
    (lt : ∀ i ∈ p, i.top < K) : PTime e fun a => (p.next (x a) (c a)).table K := by
  have cases (k : ℕ) : PTime e fun a => if (c a).pc < k then (p.next (x a) (c a)).table K else (c a).table K := by
    induction k with
    | zero => exact hc.congr fun _ => ite_eq_right (Nat.not_lt_zero _)
    | succ k ih =>
      have one : PTime e fun a => ((p[k]?.map (Instr.exec (x a) (c a))).getD (c a)).table K := by
        cases eq : p[k]?
        exacts [hc, ptime_exec hM hx hc _ (lt _ (List.mem_of_getElem? eq))]
      refine (PTime.ite (c := fun a => (c a).pc = k) (.eq hc.fst (.const k)) one ih).congr fun a => ?_
      by_cases eq : (c a).pc = k
      · rw [ite_eq_left eq, ite_eq_left (by omega), Program.next, eq]
        cases p[k]? <;> rfl
      · rw [ite_eq_right eq]
        exact if_congr (by omega) rfl rfl
  refine (cases p.length).congr fun a => ?_
  split_ifs with lt
  exacts [rfl, congrArg _ (Program.next_of_halted (not_lt.1 lt))]

/-- The output after `t` steps is computed in time polynomial in `t`, in `2 ^ w` and in the input and the stream. -/
theorem Program.ptime_output (p : Program) (hM : PTime e fun a => 2 ^ w a) (hx : PTime e x) (hr : PTime e r) (ht : PTime e t) :
    PTime e fun a => (p.run (w a) (x a) (r a) (t a)).output := by
  obtain ⟨K, top⟩ : ∃ K, ∀ i ∈ p, i.top < K :=
    ⟨_, fun i mem => Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem (f := Instr.top) mem))⟩
  obtain ⟨B, hB, eq⟩ : ∃ B : α → ℕ, PTime e B ∧ ∀ a, B a = ((r a).map fun n => n).sum + (r a).length + 2 ^ w a + t a + (p.reach + K) :=
    ⟨fun a => ((r a).map fun n => n).sum + (r a).length + 2 ^ w a + t a + (p.reach + K), by ptime, fun _ => rfl⟩
  have list := SmallIf.list hB.pbound (.le hB.pbound)
  obtain ⟨b, hb, small⟩ := (SmallIf.le hB.pbound).prod (list.prod (list.prod (list.prod list)))
  have stream (a i) : (p.run (w a) (x a) (r a) i).stream.length ≤ (r a).length := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [run_succ, next]
      rcases p[(p.run (w a) (x a) (r a) i).pc]? with _ | j
      · exact ih
      cases j with
      | draw => exact (List.length_tail.trans_le (Nat.sub_le ..)).trans ih
      | _ => exact ih
  refine (PTime.trajectory (σ := fun a i => (p.run (w a) (x a) (r a) i).table K) ht ?_ hb (fun a i le => small a _ ?_) ?_).snd.snd.snd.snd
  · have h : PTime e fun a => ((0 : ℕ), List.replicate K (0 : ℕ), List.replicate (2 ^ w a) (0 : ℕ), r a, ([] : List ℕ)) := by ptime
    exact h.congr fun _ => by simp [Config.table, run, List.map_const']
  · have total := eq a
    rw [List.map_id'] at total
    have := Nat.two_pow_pos (w a)
    have fits := p.fits_run (x := x a) (r := r a) (w := w a) (B := B a)
      (fun n mem => (List.le_sum_of_mem mem).trans (by omega)) (by omega) (by omega) i
    have := stream a i
    have := p.length_output_le (w a) (x a) (r a) i
    simp only [Config.table, List.length_map, List.length_range, List.forall_mem_map]
    exact ⟨fits.1, ⟨by omega, fun _ _ => fits.2.1 _⟩, ⟨by omega, fun _ _ => fits.2.2.1 _⟩, ⟨by omega, fits.2.2.2.1⟩, by omega,
      fun n mem => fits.2.2.2.2 n (List.mem_reverse.2 mem)⟩
  · have base : PTree (fun q : Σ a, Fin (t a) => .node (ext e (fun a => Fin (t a)) q) (enc ((p.run (w q.1) (x q.1) (r q.1) q.2).table K)))
        fun q => e q.1 := PTree.self.fst.fst
    exact ptime_next (hM.pull _ base) (hx.pull _ base) (c := fun q : Σ a, Fin (t a) => p.run (w q.1) (x q.1) (r q.1) q.2) PTree.self.snd p top

end Complexity.WordRAM
