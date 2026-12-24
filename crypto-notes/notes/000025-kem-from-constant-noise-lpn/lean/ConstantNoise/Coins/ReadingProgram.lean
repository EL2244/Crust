import ConstantNoise.Coins.Best
import ConstantNoise.Coins.Loops
import ConstantNoise.Programming.Sampling
import ConstantNoise.Programming.Tables

/-!
# Storing the heads, and finding the best score, as routines

Heads are rare, so the solvers keep only the equations that showed heads, in a table with a counter. They then try every
candidate in a loop, and count with a circuit how many of the stored equations it satisfies.
-/

noncomputable section
namespace ConstantNoise
open Complexity Binary
variable {σ α V : Type} [Store σ] [Bits α] [Bits V] {c : Cost} {b d m w cap : ℕ}

/-! ## Collecting equations in a table -/

namespace Heads

/-- A table of equations, and the number of the next free entry. -/
abbrev Held (w d : ℕ) : Type := Table (Str w) (Equation d) × Str w

/-- The table and the counter that hold a list. -/
def listed (w : ℕ) (l : List (Equation d)) : Held w d := (fun key => l.getD (num key) 0, bin w l.length)

/-- What is written into the next free entry, and the new counter. -/
def entry (cap : ℕ) (p : Str w × Equation d × Bool) : Equation d × Str w :=
  if p.2.2 ∧ num p.1 < cap then (p.2.1, bin w (num p.1 + 1)) else (0, p.1)

theorem hasCirc_entry (fits : cap < 2 ^ w) : HasCirc (entry (w := w) (d := d) cap) (9 * w + 3 * d + 4) := by
  have heads : HasCirc (fun p : Str w × Equation d × Bool => bit (α := Bool) () p.2.2) 0 := (IsProj.id.snd.snd.bit _).hasCirc
  have room := (hasCirc_lt w).comp_proj (f := fun p : Str w × Equation d × Bool => (p.1, bin w cap)) (by fun_prop)
  have count := (hasCirc_increment w).comp_proj (f := fun p : Str w × Equation d × Bool => (p.1, 1)) (by fun_prop)
  refine ((HasCirc.ite (heads.mul room) ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk count)
    (((IsProj.const 0).prodMk IsProj.id.fst).hasCirc (s := 0))).mono (by count_costs; omega)).congr fun p => ?_
  refine if_congr ?_ rfl rfl
  cases p.2.2 <;> simp [num_bin fits, bit_bool]

/-- Store a marked equation, unless the table is full. -/
def push (cap : ℕ) (held : Held w d) (e : Equation d × Bool) : Held w d :=
  (Function.update held.1 held.2 (entry cap (held.2, e)).1, (entry cap (held.2, e)).2)

theorem push_listed (fits : cap < 2 ^ w) (l : List (Equation d)) (e : Equation d × Bool) :
    push cap (listed w (l.take cap)) e = listed w ((l ++ (if e.2 then some e.1 else none).toList).take cap) := by
  have kept : (l ++ (if e.2 then some e.1 else none).toList).take cap =
      if e.2 ∧ (l.take cap).length < cap then l.take cap ++ [e.1] else l.take cap := by
    cases e.2
    · simp
    · simp only [ite_true, true_and, Option.toList, List.take_append, List.length_take]
      split_ifs
      · rw [List.take_of_length_le (l := [e.1]) (by rw [List.length_singleton]; omega)]
      · rw [show cap - l.length = 0 by omega]; simp
  rw [kept]
  have short : (l.take cap).length < 2 ^ w := (List.length_take_le _ _).trans_lt fits
  generalize l.take cap = l at short
  have here (key : Str w) : key = bin w l.length ↔ num key = l.length :=
    ⟨fun h => by rw [h, num_bin short], fun h => by rw [← h, bin_num]⟩
  simp only [push, entry, listed, num_bin short]
  split_ifs <;> refine Prod.ext (funext fun key => ?_) (by simp) <;> simp only [Function.update_apply, here]
  all_goals clear here kept; grind

theorem repeated_push (fits : cap < 2 ^ w) (draw : Law (Equation d × Bool)) (m : ℕ) (l : List (Equation d)) :
    repeated (fun held => draw.map (push cap held)) m (listed w (l.take cap)) =
      ((draw.map fun e => if e.2 then some e.1 else none).iid (Fin m)).map fun e =>
        listed w ((l ++ (List.ofFn e).filterMap id).take cap) := by
  induction m generalizing l with
  | zero => simp only [repeated_zero, List.ofFn_zero, List.filterMap_nil, List.append_nil, Law.map_const]
  | succ m ih =>
    rw [repeated_succ, Law.iid, Law.pi_finCons]
    simp only [Law.map_bind, Law.bind_map, push_listed fits, ih, Law.map_map]
    refine draw.bind_congr fun e => Law.map_congr _ fun rest => ?_
    cases e.2 <;> simp [List.ofFn_succ]

end Heads

/-- The cost of collecting the results of `m` draws that cost `c` each. -/
def Cost.collecting (c : Cost) (m : ℕ) : Cost :=
  ⟨(m + 1) * (c.time + 10000) + 2 ^ 62, c.length + 2 ^ 128, c.wires + 2 ^ 62, c.room + 2 ^ 63⟩

/-- Draw `m` equations, and store those that are marked. -/
theorem ReadsOnly.collect {draw : σ → α → Law (Equation d × Bool)} (h : ReadsOnly draw (c + .ofTime 2000))
    (few : m < 2 ^ 256) (short : d ≤ 1000) (small : cap < 2 ^ 50) :
    ReadsOnly (fun s a => collect ((draw s a).map fun e => if e.2 then some e.1 else none) m cap) (c.collecting m) := by
  obtain ⟨w, hw⟩ : ∃ w, w = 50 := ⟨_, rfl⟩
  have size : 2 ^ w = 2 ^ 50 := by rw [hw]
  have fits : cap < 2 ^ w := size ▸ small
  -- A round draws an equation and stores it. After the last round the table is read out.
  have entry := ((h.comp_proj fun p : α × Str w => p.1).map ((Heads.hasCirc_entry fits).comp_proj
    (f := fun p : (α × Str w) × Equation d × Bool => (p.1.2, p.2)) (by fun_prop))).beside (τ := Table (Str w) (Equation d))
  have store := (((Updates.store (K := Str w) (V := Equation d)).zoom (IsPart.fst (τ := σ))).comp_proj
    (g := fun p : (α × Str w) × Equation d × Str w => (p.1.2, p.2.1)) (by fun_prop)).map_proj IsProj.id.fst.snd.snd
  have fill := ((entry.routine.bind store.performs.routine).loop few).comp_proj (g := fun a : α => (a, bin w 0)) (by fun_prop)
  have read := (Updates.reads (f := fun (table : Table (Str w) (Equation d)) (_ : α × Str w) (i : Fin cap) => table (bin w i))
    fun i => Updates.lookup.comp_proj (IsProj.const (bin w i))).zoom (IsPart.fst (τ := σ))
  refine Routine.congr (((fill.bind read.performs.routine).withTables HasCapacity.table).mono ?_) fun s a => ?_
  · have reading : cap * (2 * (w * 1) + (d * 1 + 1) + 1) ≤ 2 ^ 50 * 2048 := Nat.mul_le_mul small.le (by omega)
    simp only [Cost.collecting, count_table]
    count_costs
    refine ⟨(Nat.add_assoc _ _ _).trans_le (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)), by omega, by omega, ?_⟩
    rw [show 2 ^ (w * 1) = 2 ^ 50 by rw [hw]]
    omega
  -- The other state stays as it is.
  have beside (m) (held : Heads.Held w d) :
      repeated (fun y : (Table (Str w) (Equation d) × σ) × Str w => (draw y.1.2 a).map fun e =>
        (((Heads.push cap (y.1.1, y.2) e).1, y.1.2), (Heads.push cap (y.1.1, y.2) e).2)) m ((held.1, s), held.2) =
      (repeated (fun held => (draw s a).map (Heads.push cap held)) m held).map fun held => ((held.1, s), held.2) :=
    repeated_map _ (fun held : Heads.Held w d => ((held.1, s), held.2)) (fun _ => rfl) m held
  refine Eq.trans ?_
    (congrArg (Law.map · fun y => (y.1.2, fun i : Fin cap => y.1.1 (bin w i))) (beside m (Heads.listed w []))).symm
  have all := Heads.repeated_push fits (draw s a) m []
  rw [List.take_nil] at all
  simp only [all, ConstantNoise.collect, Law.map_map]
  refine Law.map_congr _ fun e => Prod.ext rfl (funext fun i => ?_)
  simp [Heads.listed, num_bin (i.2.trans fits)]

/-- Toss the coins of `m` uniform equations, and store those that show heads. -/
theorem ReadsOnly.collect_heads {toss : σ → α × Equation d → Law Bool} (h : ReadsOnly toss c) (few : m < 2 ^ 256)
    (short : d ≤ 1000) (small : cap < 2 ^ 50) :
    ReadsOnly (fun s a => ConstantNoise.collect (headsOnly fun e => toss s (a, e)) m cap) (c.collecting m) :=
  ReadsOnly.collect (draw := fun s a => (unif _).bind fun e => (toss s (a, e)).map fun heads => (e, heads))
    (((Samples.uniform (Equation d)).procedure.readsOnly.bind (h.map_proj fun p => (p.1.2, p.2))).mono
      (by count_costs; omega)) few short small

/-! ## The best score -/

theorem hasCirc_agreement (d cap b : ℕ) :
    HasCirc (fun p : (Fin cap → Equation d) × Str d => bin b (agreement p.1 p.2)) (cap * (2 * d + 1 + 2 * b)) := by
  have one (i : Fin cap) := HasCirc.op (fun x y => if x = y then 1 else 0)
    (hasCirc_dot (u := fun p : (Fin cap → Equation d) × Str d => p.2) (v := fun p => (p.1 i).1) (by fun_prop) (by fun_prop))
    (((IsProj.apply i).comp IsProj.id.fst).snd.hasCirc (s := 0))
  exact (hasCirc_count Finset.univ one b).mono (by simp)

/-- The candidates are the numbers below `m`. -/
protected theorem ReadsOnly.bestBelow {score : σ → α × Str w → ℕ} (h : ReadsOnly (fun s p => .pure (bin b (score s p))) c)
    (fits : ∀ s p, score s p < 2 ^ b) (few : m < 2 ^ 256) (short : w + b ≤ 500) :
    ReadsOnly (fun s a => .pure (bin w (bestBelow (fun i => score s (a, bin w i)) m))) ((c + .gates 6000).loop m) := by
  -- The state is the best candidate so far and its score. Before the first round that score counts as 0.
  have better := HasCirc.ite ((hasCirc_lt b).comp_proj (f := fun p : (α × Str w × Str w × Str b) × Str b => (p.1.2.2.2, p.2))
    (by fun_prop)) ((IsProj.id.fst.snd.fst.prodMk IsProj.id.snd).hasCirc (s := 0)) (IsProj.id.fst.snd.snd.hasCirc (s := 0))
  have round := (h.comp_proj fun p : α × Str w × Str w × Str b => (p.1, p.2.1)).map better
  let best (s a j) := bin w (bestBelow (fun i => score s (a, bin w i)) j)
  refine ((round.counted (d := c + .gates 6000) few (bin w 0, bin b 0)
    (fun s a j => .pure (best s a j, bin b (if j = 0 then 0 else score s (a, best s a j)))) (fun _ _ => by simp [best])
    (fun s a j _ => congrArg Law.pure ?_) (by count_costs; omega)).map_proj (·.2.1) :)
  simp only [best, bestBelow_succ, Nat.succ_ne_zero, ite_false, num_bin (fits _ _)]
  by_cases first : j = 0
  · subst first
    rcases Nat.eq_zero_or_pos (score s (a, bin w 0)) with zero | pos
    · simp [zero]
    · simp [num_bin (Nat.two_pow_pos b), pos]
  · simp only [ite_eq_right first, num_bin (fits _ _), ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    split_ifs <;> rfl

/-- The candidates are any fixed set, which is written into the text of the program. -/
theorem ReadsOnly.argmaxIn {S : Finset V} {score : σ → α × V → ℕ} (h : ReadsOnly (fun s p => .pure (bin b (score s p))) c)
    (fits : ∀ s p, score s p < 2 ^ b) (nonempty : S.Nonempty) (few : S.card ≤ 2 ^ w) (short : w ≤ 250 ∧ b ≤ 250) :
    ReadsOnly (fun s a => .pure (argmaxIn S nonempty fun v => score s (a, v)))
      ⟨(S.card + 2) * (c.time + len V + 6500), c.length + 2 * (2 ^ w * (len V + 2)) + 6500, c.wires + 2 * len V + 6000,
        c.room + 6500⟩ := by
  let element (x : Str w) : V := S.toList.getD (num x) nonempty.choose
  have decode : ReadsOnly (fun (_ : σ) x => .pure (element x)) _ := Routine.decisionTree element
  have scoring := (decode.comp_proj fun p : α × Str w => p.2).bind (h.comp_proj fun p => (p.1.1, p.2))
  refine (((ReadsOnly.bestBelow (m := S.card) (score := fun s p => score s (p.1, element p.2)) scoring (fun _ _ => fits _ _)
    (few.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))) (by omega)).bind (decode.comp_proj (·.2))).mono ?_).congr
    fun s a => congrArg Law.pure (argmaxIn_eq nonempty _ (element := fun i => element (bin w i)) fun i lt => by
      simp only [element, num_bin (lt.trans_le few)])
  count_costs
  rw [Nat.mul_one, Nat.succ_mul (S.card + 1)]
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega), by omega⟩

theorem ReadsOnly.bestVector (short : d < 256) (small : cap < 2 ^ 50) :
    ReadsOnly (fun (_ : σ) (e : Fin cap → Equation d) => .pure (bestVector e))
      ((Cost.gates (cap * (2 * d + 1 + 2 * 50)) + .gates 6000).loop (2 ^ d)) :=
  ReadsOnly.bestBelow (score := fun _ p => agreement p.1 p.2) (.circuit (hasCirc_agreement d cap 50))
    (fun _ _ => ((Finset.card_le_univ _).trans_eq (Fintype.card_fin cap)).trans_lt small)
    (Nat.pow_lt_pow_right one_lt_two short) (by omega)

end ConstantNoise
