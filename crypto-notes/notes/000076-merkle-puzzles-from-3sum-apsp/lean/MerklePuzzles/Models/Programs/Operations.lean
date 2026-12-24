import MerklePuzzles.Models.Programs.Timed

/-!
# Programs are a model

Each operation of a model is a loop or two. For a join, the program adds the value of each record to the cell that its
key names, and then looks up the queries.
-/

noncomputable section
namespace MerklePuzzles.Programs
open Complexity Words
open WordRAM (isBlank_zero)

/-- `F` reads and writes only the first `m` entries. -/
structure Confined (m : ℕ) (F : Words → Words) : Prop where
  reads : ∀ x y, (∀ i < m, x i = y i) → F x = F y
  writes : ∀ x i, m ≤ i → F x i = 0

theorem Confined.mono {m m' : ℕ} {F : Words → Words} (h : Confined m F) (le : m ≤ m') : Confined m' F :=
  ⟨fun x y eq => h.reads x y fun i lt => eq i (lt.trans_le le), fun x i hi => h.writes x i (le.trans hi)⟩

theorem Confined.take {m : ℕ} {F : Words → Words} (h : Confined m F) (x : Words) : F (take m x) = F x :=
  h.reads _ _ fun _ lt => ite_eq_left lt

theorem take_congr {m : ℕ} {x y : Words} (eq : ∀ i < m, x i = y i) : take m x = take m y :=
  funext fun i => ite_congr rfl (eq i) fun _ => rfl

variable [Scale] {a b : ℝ} {m : ℕ → ℕ} {F G : Routine}

/-! ## The three operations that need a loop of their own -/

namespace Timed

/-- The table of the total value of the records with each key. -/
theorem totals (hm : Limit m a) : Timed a fun N (p : Words × Words) (key : ℕ) =>
    ∑ k ∈ Finset.range (m N), if p.1 k = key then p.2 k else 0 := by
  have step : Timed 0 fun _ (p : (Words × Words) × ℕ × Words) =>
      Function.update p.2.2 (p.1.1 p.2.1) (p.2.2 (p.1.1 p.2.1) + p.1.2 p.2.1) := instant (by fast)
  refine (loop (fun _ (p : Words × Words) t (key : ℕ) => ∑ k ∈ Finset.range t, if p.1 k = key then p.2 k else 0)
    hm (instant (.blank fun _ => isBlank_zero.const)) step (fun N p t _ => funext fun key => ?_)
    hm.grows.poly 2 fun N p B le fits t ht key => ?_).mono (add_zero a).le
  · simp only [Finset.sum_range_succ, Function.update_apply]
    grind
  · have each (k) (_ : k ∈ Finset.range t) : (if p.1 k = key then p.2 k else 0) ≤ B := by
      split_ifs
      exacts [fits.2 k, Nat.zero_le _]
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_two]
    exact Nat.mul_le_mul_right B (ht.trans le)

/-- Copy out each of the interleaved arrays, run `F` on it, and interleave the results. -/
theorem batch {w : ℕ → ℕ} (hm : Limit m a) (hw : Limit w b) (hF : Timed b F) (confined : ∀ N, Confined (w N) (F N)) :
    Timed (a + b) fun N => Words.batch (m N) (F N) := by
  have slices := take hw (fun N (p : Words × ℕ) l => p.1 (l * m N + p.2))
    (hm.withInput.map fun q : ((Words × ℕ) × ℕ) × ℕ => q.1.1.1 (q.1.2 * q.2 + q.1.1.2))
  have results := fill isBlank_zero.const hm (hF.comp slices)
  have merge := take (hm.mul hw) (fun N (R : ℕ → Words) k => R (k % m N) (k / m N))
    (hm.withInput.map fun q : ((ℕ → Words) × ℕ) × ℕ => q.1.1 (q.1.2 % q.2) (q.1.2 / q.2))
  refine (merge.comp results).congr fun N x => funext fun k => ?_
  rcases (m N).eq_zero_or_pos with zero | pos
  · simp [Words.take, Words.batch, zero]
  rw [Words.take, Words.batch, ite_eq_right pos.ne']
  dsimp only
  rw [ite_eq_left (Nat.mod_lt k pos), (confined N).take]
  exact ite_eq_left_iff.2 fun beyond =>
    ((confined N).writes _ _ ((Nat.le_div_iff_mul_le pos).2 (by rw [mul_comm]; omega))).symm

/-- Repeating a routine `n ^ o(1)` times. -/
theorem iterate {B : ℕ → ℕ} (hm : Limit m 0) (hG : Timed a G) (poly : Poly B)
    (short : ∀ N x i, G N x i ≤ max (x i) (B N)) : Timed a fun N x => (G N)^[m N] x := by
  refine (loop (fun N x t => (G N)^[t] x) hm (instant .self) (hG.after fun p : Words × ℕ × Words => p.2.2)
    (fun N x t _ => Function.iterate_succ_apply' ..) poly 1 ?_).mono (zero_add a).le
  rintro N x C le fits t - i
  rw [pow_one]
  induction t with
  | zero => exact fits i
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact (short ..).trans (max_le ih le)

end Timed

/-! ## The model -/

/-- A program carries out the routine in time `n ^ (a + o(1))`, and knows how much of the array it concerns. -/
structure RunsAsProgram (a : ℝ) (F : Routine) : Prop where
  timed : Timed a F
  confined : ∃ w, Limit w a ∧ ∀ N, Confined (w N) (F N)

namespace RunsAsProgram

theorem of_number (h : Timed 0 fun N (_ : Unit) => m N) : RunsAsProgram 0 fun N _ => single (m N) where
  timed := (Timed.take (.const 1) (fun N (_ : Words) _ => m N) h.ignoreInput).congr
    fun _ _ => funext fun _ => by simp [take, single]
  confined := ⟨_, .const 1, fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => ite_eq_right (by omega)⟩⟩

theorem limit (h : RunsAsProgram 0 fun N _ => single (m N)) (grows : Grows m a) : Limit m a :=
  ⟨(h.timed.after fun (_ : Unit) (_ : ℕ) => 0).map fun x => x 0, grows⟩

/-- Two routines are confined to a common width. -/
theorem common (hF : RunsAsProgram a F) (hG : RunsAsProgram a G) :
    ∃ w, Limit w a ∧ ∀ N, Confined (w N) (F N) ∧ Confined (w N) (G N) :=
  let ⟨_, limit, f⟩ := hF.confined
  let ⟨_, limit', g⟩ := hG.confined
  ⟨_, limit.add limit', fun N => ⟨(f N).mono (Nat.le_add_right ..), (g N).mono (Nat.le_add_left ..)⟩⟩

theorem mono (h : RunsAsProgram a F) (le : a ≤ b) : RunsAsProgram b F :=
  let ⟨w, limit, confined⟩ := h.confined
  ⟨h.timed.mono le, w, limit.mono le, confined⟩

theorem comp (hF : RunsAsProgram a F) (hG : RunsAsProgram a G) : RunsAsProgram a fun N x => G N (F N x) :=
  let ⟨w, limit, h⟩ := hF.common hG
  ⟨hG.timed.comp hF.timed, w, limit,
    fun N => ⟨fun x y eq => congrArg _ ((h N).1.reads x y eq), fun _ => (h N).2.writes _⟩⟩

theorem zip (op : Op) (hF : RunsAsProgram a F) (hG : RunsAsProgram a G) :
    RunsAsProgram a fun N x i => op.eval (F N x i) (G N x i) := by
  obtain ⟨w, limit, h⟩ := hF.common hG
  have zero (N x i) (le : w N ≤ i) : op.eval (F N x i) (G N x i) = 0 := by
    rw [(h N).1.writes x i le, (h N).2.writes x i le]
    cases op <;> rfl
  have entries := Timed.take limit (fun _ (p : Words × Words) i => op.eval (p.1 i) (p.2 i))
    (.instant (by cases op <;> simp only [Op.eval] <;> fast))
  refine ⟨(entries.comp (hF.timed.pair hG.timed)).congr fun N x => funext fun i => ?_, w, limit,
    fun N => ⟨fun x y eq => by simp only [(h N).1.reads x y eq, (h N).2.reads x y eq], zero N⟩⟩
  exact ite_eq_left_iff.2 fun ge => (zero N x i (not_lt.1 ge)).symm

theorem copy (hm : Limit m a) : RunsAsProgram a fun N x => take (m N) x :=
  ⟨.take hm (fun _ x => x) (.instant (by fast)), m, hm, fun N =>
    ⟨fun _ _ => take_congr, fun _ _ le => ite_eq_right (not_lt.2 le)⟩⟩

theorem indices (hm : Limit m a) : RunsAsProgram a fun N _ => take (m N) id :=
  ⟨.take hm (fun _ _ i => i) (.instant (by fast)), m, hm, fun _ =>
    ⟨fun _ _ _ => rfl, fun _ _ le => ite_eq_right (not_lt.2 le)⟩⟩

theorem join {K V Q : Routine} (hm : Limit m a) (hK : RunsAsProgram a K) (hV : RunsAsProgram a V)
    (hQ : RunsAsProgram a Q) : RunsAsProgram a fun N x => Words.join (m N) (K N x) (V N x) (Q N x) := by
  obtain ⟨w, limit, h⟩ := hK.common hV
  obtain ⟨w', limit', h'⟩ := hQ.confined
  have lookup := Timed.take hm (fun _ (p : Words × Words) i => p.1 (p.2 i)) (.instant (by fast))
  refine ⟨(lookup.comp (((Timed.totals hm).comp (hK.timed.pair hV.timed)).pair hQ.timed)).congr fun _ _ => rfl, _,
    hm.add (limit.add limit'), fun N => ⟨fun x y eq => ?_, fun _ _ le => ite_eq_right (by omega)⟩⟩
  simp only [(h N).1.reads x y fun i lt => eq i (by omega), (h N).2.reads x y fun i lt => eq i (by omega),
    (h' N).reads x y fun i lt => eq i (by omega)]

theorem batch (hm : Limit m a) (hF : RunsAsProgram b F) : RunsAsProgram (a + b) fun N => Words.batch (m N) (F N) := by
  obtain ⟨w, limit, h⟩ := hF.confined
  refine ⟨.batch hm limit hF.timed h, _, hm.mul limit, fun N => ?_⟩
  rcases (m N).eq_zero_or_pos with zero | pos
  · exact ⟨fun _ _ _ => funext fun _ => by simp [Words.batch, zero], fun _ _ _ => ite_eq_left zero⟩
  refine ⟨fun x y eq => funext fun k => ?_, fun x k le => ?_⟩ <;> simp only [Words.batch, ite_eq_right pos.ne']
  · exact congrFun ((h N).reads _ _ fun l lt => eq _ (by have := Nat.mod_lt k pos; nlinarith)) _
  · exact (h N).writes _ _ ((Nat.le_div_iff_mul_le pos).2 (by rwa [mul_comm]))

theorem iterate {B : ℕ → ℕ} (hm : Limit m 0) (hF : RunsAsProgram a F) (hG : RunsAsProgram a G) (poly : Poly B)
    (short : ∀ N x i, G N x i ≤ max (x i) (B N)) : RunsAsProgram a fun N x => (G N)^[m N] (F N x) := by
  obtain ⟨w, limit, h⟩ := hF.common hG
  refine ⟨(Timed.iterate hm hG.timed poly short).comp hF.timed, w, limit, fun N =>
    ⟨fun x y eq => congrArg _ ((h N).1.reads x y eq), fun x => ?_⟩⟩
  cases m N with
  | zero => exact (h N).1.writes x
  | succ t => simp only [Function.iterate_succ_apply']; exact (h N).2.writes _

end RunsAsProgram

end Programs

open Programs in
/-- The model of word-RAM programs. -/
abbrev programs [Scale] : Model where
  Runs := RunsAsProgram
  mono := .mono
  comp := .comp
  const c := .of_number (Limit.const c).timed
  length := .of_number (Timed.length_and_scale.map fun p => p.1)
  scale := .of_number (Timed.length_and_scale.map fun p => p.2)
  logScale := .of_number ((Timed.length_and_scale.map fun p => p.2.log2 + 1).congr fun _ _ => by
    rw [logScale, Nat.log2_eq_log_two])
  zip op := .zip op
  copy m grows := .copy (m.limit grows)
  indices m grows := .indices (m.limit grows)
  join m grows := .join (m.limit grows)
  batch m grows := .batch (m.limit grows)
  iterate m grows := .iterate (m.limit grows)

end MerklePuzzles
