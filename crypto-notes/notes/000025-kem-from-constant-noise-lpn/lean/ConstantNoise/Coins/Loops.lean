import ConstantNoise.Coins.Arithmetic
import ConstantNoise.Programming.Rules

/-!
# Routines that only read their state

The solver for LPN may draw samples at any point, so its routines have the source of the samples as their state. They
never change it. A `Procedure` is the special case without a state.
-/

noncomputable section
namespace ConstantNoise
open Complexity

namespace Cost

/-- About what a circuit with `t` gates costs. -/
def gates (t : ℕ) : Cost := ⟨t, t, t, t⟩

/-- A loop with `n` rounds. -/
def loop (c : Cost) (n : ℕ) : Cost := ⟨(n + 1) * c.time, c.length, c.wires, c.room + 257⟩

/-- The text is written out `n` times. -/
def times (c : Cost) (n : ℕ) : Cost := ⟨n * c.time, n * c.length, n * c.wires, c.room⟩

end Cost

/-- Turns an inequality between costs into inequalities between numbers. -/
macro "count_costs" : tactic => `(tactic| simp only [Cost.le_iff, Cost.add_time, Cost.add_length, Cost.add_wires,
  Cost.add_room, Cost.ofTime_time, Cost.ofTime_length, Cost.ofTime_wires, Cost.ofTime_room, Cost.gates, Cost.loop,
  Cost.times, max_le_iff, len_prod, len_fun, len_F2, len_bool, len_unit, Fintype.card_fin])

variable {σ τ α β γ : Type} [Store σ] [Store τ] [Bits α] [Bits β] [Bits γ] {c d : Cost} {n t : ℕ}

/-- Some code of the cost `c` draws from `f s a`, and leaves the state `s` as it is. -/
def ReadsOnly (f : σ → α → Law β) (c : Cost) : Prop := Routine (fun s a => (f s a).map fun b => (s, b)) c

theorem Procedure.readsOnly {f : α → Law β} (h : Procedure f c) : ReadsOnly (fun _ : σ => f) c := Procedure.routine h

namespace ReadsOnly
variable {f f' : σ → α → Law β}

theorem routine (h : ReadsOnly f c) : Routine (fun s a => (f s a).map fun b => (s, b)) c := h

theorem procedure {f : Unit → α → Law β} (h : ReadsOnly f c) : Procedure (f ()) c := h

theorem mono (h : ReadsOnly f c) (le : c ≤ d) : ReadsOnly f d := h.routine.mono le

theorem congr (h : ReadsOnly f c) (e : ∀ s a, f' s a = f s a) : ReadsOnly f' c := h.routine.congr fun s a => by rw [e]

theorem comp_proj (h : ReadsOnly f c) (g : γ → α) (hg : IsProj g := by fun_prop) : ReadsOnly (fun s a => f s (g a)) c :=
  h.routine.comp_proj hg

theorem map_proj (h : ReadsOnly f c) (g : α × β → γ) (hg : IsProj g := by fun_prop) :
    ReadsOnly (fun s a => (f s a).map fun b => g (a, b)) c := h.routine.map_proj hg

theorem bind {g : σ → α × β → Law γ} (hf : ReadsOnly f c) (hg : ReadsOnly g d) :
    ReadsOnly (fun s a => (f s a).bind fun b => g s (a, b)) (c + d) := hf.routine.bind hg.routine

theorem circuit {g : α → β} (h : HasCirc g t) : ReadsOnly (fun (_ : σ) a => .pure (g a)) (.gates t) :=
  (Routine.circuit h).mono ⟨le_rfl, le_rfl, le_rfl, t.zero_le⟩

theorem map {g : α × β → γ} (hf : ReadsOnly f c) (hg : HasCirc g t) :
    ReadsOnly (fun s a => (f s a).map fun b => g (a, b)) (c + .gates t) := hf.bind (circuit hg)

/-- The routine also runs while there are further tables. -/
theorem beside (h : ReadsOnly f c) : ReadsOnly (fun s : τ × σ => f s.2) c := h.routine.zoom .snd

/-- A loop. A round costs `d`, which includes copying the value that is passed on. -/
theorem loop {f : σ → α × β → Law β} (h : ReadsOnly f c) (lt : n < 2 ^ 256) (le : c + .gates (2 * len β + 1030) ≤ d) :
    ReadsOnly (fun s (p : α × β) => repeated (fun b => f s (p.1, b)) n p.2) (d.loop n) := by
  refine ((h.routine.loop lt).mono ?_).congr fun s ⟨a, b⟩ => ?_
  · revert le
    count_costs
    exact fun le => ⟨Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩
  · exact (repeated_map (fun b => f s (a, b)) (s, ·) (fun _ => rfl) n b).symm

/-- A loop that knows the number of its round. It is specified by the law of its state after `j` rounds. -/
theorem counted {w : ℕ} {f : σ → α × Str w × β → Law β} (h : ReadsOnly f c) (lt : n < 2 ^ 256) (start : β)
    (after : σ → α → ℕ → Law β) (first : ∀ s a, after s a 0 = .pure start)
    (next : ∀ s a, ∀ j < n, after s a (j + 1) = (after s a j).bind fun b => f s (a, bin w j, b))
    (le : c + .gates (2 * len β + 4 * w + 1030) ≤ d) : ReadsOnly (fun s a => after s a n) (d.loop n) := by
  have count : HasCirc (fun p : (α × Str w × β) × β => (bin w (num p.1.2.1 + 1), p.2)) (2 * w + 0) :=
    ((Binary.hasCirc_increment w).comp_proj (f := fun p : (α × Str w × β) × β => (p.1.2.1, 1)) (by fun_prop)).prodMk
      IsProj.id.snd.hasCirc
  refine ((((h.map count).loop lt ?_).comp_proj fun a => (a, bin w 0, start)).map_proj (·.2.2)).congr fun s a => ?_
  · revert le
    count_costs
    omega
  have rounds : ∀ j ≤ n, repeated (fun y : Str w × β => (f s (a, y)).map fun b => (bin w (num y.1 + 1), b)) j (bin w 0, start) =
      (after s a j).map fun b => (bin w j, b) := fun j le => by
    induction j with
    | zero => rw [first]; rfl
    | succ j ih =>
      rw [repeated_succ', ih (by omega), next s a j le]
      simp only [Law.map_bind, Law.bind_map, Binary.bin_num_bin_add]
  exact (congrArg (Law.map · Prod.snd) (rounds n le_rfl)).symm

/-- A few rounds, written out. -/
theorem unrolled {f : σ → α × β → Law β} (h : ReadsOnly f c) (n : ℕ) :
    ReadsOnly (fun s (p : α × β) => repeated (fun b => f s (p.1, b)) n p.2) (c.times n) := by
  induction n with
  | zero => exact (circuit (t := 0) IsProj.id.snd.hasCirc).mono (by count_costs; omega)
  | succ n ih =>
    refine (ih.bind (h.comp_proj fun p => (p.1.1, p.2))).mono (d := c.times (n + 1)) ?_
    count_costs
    simp only [Nat.succ_mul]
    omega

/-- Independent draws, written out. -/
theorem pi {f : σ → α → Fin n → Law β} (h : ∀ i, ReadsOnly (fun s a => f s a i) c) :
    ReadsOnly (fun s a => Law.pi (f s a)) (c.times n) := by
  induction n with
  | zero =>
    exact ((circuit (t := 0) (IsProj.const (Fin.elim0 : Fin 0 → β)).hasCirc).mono (by count_costs; omega)).congr
      fun s a => Law.pi_of_isEmpty _ _
  | succ n ih =>
    have rest := (ih (f := fun s a i => f s a i.succ) fun i => h i.succ).comp_proj fun p : α × β => p.1
    refine (((h 0).bind (rest.map_proj (fun p => (Fin.cons p.1.2 p.2 : Fin (n + 1) → β))
      (.cons IsProj.id.fst.snd IsProj.id.snd))).mono ?_).congr fun s a => Law.pi_finCons _
    count_costs
    simp only [Nat.succ_mul]
    omega

end ReadsOnly
end ConstantNoise
