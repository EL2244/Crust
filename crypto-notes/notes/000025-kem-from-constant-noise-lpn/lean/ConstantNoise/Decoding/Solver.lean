import ConstantNoise.Coins.SearchProgram
import ConstantNoise.Decoding.SecondPhase
import ConstantNoise.Decoding.TossProgram

/-!
# The first phase on the real instance

All the solver's coins are derived from its one instance. They are so close to the ideal coins that the whole first phase
hardly notices the difference. Its cost is one run of the experiment and 2 · 10^11 further operations for each toss.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset
variable {n k L e g J m N d : ℕ} (E : (Fin (n + L) → Str k) → Law Bool) (roles : Role g J m ≃ Fin N) (cell : Fin m → Fin d)
  (rule : SearchRule) {blocks reads cap : ℕ}

/-- The coin that the solver tosses for a partition and an equation. -/
def realCoin (input : Instance N (k + e + g)) (c : Coin g J m N) : Law Bool :=
  toss 27 E (merged (fun s => input.1 (c.1 s)) input.2) c.2.1 c.2.2

/-- With 168 spare columns, all the tosses may be taken as ideal at a loss of 0.0005. -/
theorem real_near_ideal (he : e = 168) (few : reads + blocks * 128 ≤ 8 * 10 ^ 11 * 2 ^ 105) (x : Str N)
    (success : (Fin N → Str (k + e + g)) → (Role g J m → Fin N) × (Fin cap → Equation d) → Prop) :
    ((unif _).ex fun H => (firstPhase roles cell rule blocks reads cap fun c =>
        idealCoin 27 E (mergedSet fun s => x (c.1 s)) c.2.1 c.2.2).pr (success H)) ≤
      ((unif _).ex fun H =>
        (firstPhase roles cell rule blocks reads cap (realCoin E (H, combine x H))).pr (success H)) + 0.0005 := by
  refine (reusing_an_instance (tosses_firstPhase roles cell rule blocks reads cap) (v := 1 / 2 ^ e) (s := 1200)
    (real := fun H => realCoin E (H, combine x H)) (by positivity) (fun c hc => toss_variance E x hc c.2.1 c.2.2) success
    (by norm_num)).trans (add_le_add le_rfl ?_)
  have : ((reads + blocks * 128 : ℕ) : ℝ) ≤ 8 * 10 ^ 11 * 2 ^ 105 := mod_cast few
  rw [he]
  linarith

/-! ## The cost -/

theorem samples_shuffleInner (dim : Dimensions n k L e g J m N) :
    Samples (shuffleInner (g := g) (J := J) (m := m) (N := N)) (10 ^ 10) := by
  obtain ⟨-, -, -, -, -, hN, hJ, rows⟩ := dim
  have : NeZero N := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have short : len (Fin N) ≤ 21 := len_fin_le (by omega)
  have shuffling := (samples_shuffle (by omega)).comp_proj (g := fun (ρ : Role g J m → Fin N) i => ρ (.inr (inner i)))
    (by is_proj)
  have placing := shuffling.map_proj (g := fun p : (Role g J m → Fin N) × (Fin m → Fin N) => withInner p.1 p.2)
    (by unfold withInner; fun_prop)
  refine placing.mono ?_
  calc _ ≤ 1368000 * (3 * 21 + 2929) + 2 := by gcongr; omega
    _ ≤ _ := by norm_num

variable (dim : Dimensions n k L e g J m N) {T : ℕ} (hE : Procedure E ⟨T, 2 ^ 170 + 2 ^ 80, 2 ^ 111, 2 ^ 143⟩)
include dim hE

/-- In the search, a toss costs one run and less than 2 · 10^11, with its share of the merging. -/
theorem procedure_search (few : blocks * 128 ≤ 2 ^ 150) :
    Procedure (fun input : Instance N (k + e + g) =>
        search rule (randomPartition roles) (fun ρ => realCoin E input (ρ, 0, 0)) 128 blocks)
      ⟨10 ^ 10 + (blocks + 1) * (128 * (2 * 10 ^ 11 + T)), 128 * 2 ^ 170 + 2 ^ 120, 2 ^ 119, 2 ^ 143 + 2 ^ 63⟩ := by
  have hN := dim.N_eq
  have : NeZero N := ⟨by omega⟩
  have size : Fintype.card (Role g J m) = 1368000 := by rw [Fintype.card_congr roles, Fintype.card_fin, hN]
  have drawing := (Samples.permutation (α := Instance N (k + e + g)) (by omega) roles.injective).mono (u := 10 ^ 10)
    (by rw [size]; norm_num)
  have tossing := ((procedure_toss dim hE).readsOnly (σ := Unit)).comp_proj
    fun data : (Place J m → Str (k + e)) × Str (k + e) => (data, 0, 0)
  have searching := ReadsOnly.search (B := 128) (N := blocks) rule drawing.procedure.readsOnly
    (computes_merged dim).samples.procedure.readsOnly tossing (by decide) few
  refine (searching.mono ?_).procedure
  have short : len (Role g J m → Fin N) ≤ 1368000 * 21 := by
    rw [len_fun, size]
    exact Nat.mul_le_mul_left _ (len_fin_le (by omega))
  generalize len (Role g J m → Fin N) = bits at short
  count_costs
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _, ?_, ?_, by omega⟩ <;> linarith only [short]

/-- The reading keeps one partition, so it merges only once. -/
theorem procedure_attempt (hd : d = 332) (small : cap < 2 ^ 50) (few : reads ≤ 2 ^ 150) :
    Procedure (fun p : Instance N (k + e + g) × (Role g J m → Fin N) => attempt cell reads cap (realCoin E p.1) p.2)
      ⟨2 ^ 63 + (reads + 1) * (2 * 10 ^ 11 + T), 2 ^ 170 + 2 ^ 129, 2 ^ 112, 2 ^ 143 + 2 ^ 63⟩ := by
  let X := Instance N (k + e + g) × (Role g J m → Fin N)
  let Merged := (Place J m → Str (k + e)) × Str (k + e)
  have shuffling := ((samples_shuffleInner dim).procedure.readsOnly (σ := Unit)).comp_proj (fun p : X => p.2) (by is_proj)
  have merging := (computes_merged dim).samples.procedure.readsOnly (σ := Unit)
  have tossing := ((procedure_toss dim hE).readsOnly (σ := Unit)).comp_proj
    fun p : Merged × Equation d => (p.1, fun i => p.2.1 (cell i), p.2.2)
  have reading := (ReadsOnly.collect_heads (m := reads) tossing (by omega) (by omega) small).comp_proj
    fun p : X × Merged => p.2
  have rest := ((merging.bind reading).map_proj (fun p : X × (Fin cap → Equation d) => (p.1.2, p.2)) (by is_proj)).comp_proj
    (fun p : X × (Role g J m → Fin N) => (p.1.1, p.2)) (by is_proj)
  refine ((shuffling.bind rest).mono ?_).procedure
  unfold Cost.collecting
  count_costs
  exact ⟨by linarith only [Nat.zero_le reads], by norm_num⟩

/-- **The cost of the first phase** is that of its tosses. -/
theorem procedure_firstPhase (hd : d = 332) (small : cap < 2 ^ 50) (few : reads + blocks * 128 ≤ 2 ^ 150) :
    Procedure (fun input : Instance N (k + e + g) => firstPhase roles cell rule blocks reads cap (realCoin E input))
      ⟨2 ^ 64 + (reads + blocks * 128 + 129) * (2 * 10 ^ 11 + T), 130 * 2 ^ 170, 2 ^ 120, 2 ^ 143 + 2 ^ 63⟩ := by
  have both := (procedure_search E roles rule dim hE (blocks := blocks) (by omega)).bind
    (procedure_attempt E cell dim hE (reads := reads) hd small (by omega))
  refine both.mono ?_
  unfold_costs
  exact ⟨by linarith only [], by norm_num⟩

end ConstantNoise.Decoding
