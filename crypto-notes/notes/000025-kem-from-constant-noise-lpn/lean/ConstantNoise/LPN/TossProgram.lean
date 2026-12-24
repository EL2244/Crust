import ConstantNoise.LPN.Buckets
import ConstantNoise.LPN.Column

/-! # The cost of a toss

A toss fills all the buckets, puts them into a table, and runs the test on the first `B` of them. -/

noncomputable section
namespace ConstantNoise.LPN
open Complexity Binary
variable {h z b k R B T : ℕ}

/-- What a run of the experiment may cost. -/
def runCost (T : ℕ) : Cost := ⟨T, 2 ^ 180, 2 ^ 120, 2 ^ 143 + 2 ^ 130⟩

/-- The solver draws the other columns by itself. -/
theorem samples_columns (hk : k = 4032) (hR : R = 1392640) (j : ℕ) : Samples (columns (R := R) (k := k) j) (2 ^ 40) := by
  have product := HasCirc.pi_const fun i : Fin R => HasCirc.op (· + ·)
    (hasCirc_dot (u := fun p : ((Fin R → Str k) × Str k) × Str R => p.1.1 i) (v := (·.1.2)) (by fun_prop) (by fun_prop))
    (((IsProj.apply i).comp IsProj.id.snd).hasCirc (s := 0))
  have noisy : Samples (noisyColumn (R := R) (k := k)) (2 ^ 34) :=
    ((Samples.string k).bind ((Samples.noise (Fin R)).map product.computes)).mono (by rw [Fintype.card_fin, hk, hR]; norm_num)
  refine (Samples.pi (t := 2 ^ 34) fun r => ?_).mono (by norm_num)
  split_ifs
  exacts [noisy, (Samples.string R).mono (by omega)]

/-- The test costs one run of the experiment, and the work of putting its input together. -/
theorem procedure_columnTest (hk : k = 4032) (hR : R = 1392640) {E : (Fin R → Str k) × (Fin R → Str 64) → Law Bool}
    (hE : Procedure E (runCost T)) (j : Fin 64) (χ : F2) (r : ℝ) :
    Procedure (columnTest E j χ r) (runCost T + .ofTime (2 ^ 41)) := by
  have placed : Procedure (inColumn E j) (.ofTime (2 ^ 40) + runCost T) :=
    ((samples_columns hk hR j).comp_proj (g := fun (x : Fin R → Equation k) i => (x i).1) (by fun_prop)).procedure.bind
      (hE.comp_proj (g := fun p : (Fin R → Equation k) × (Fin 64 → Str R) =>
        (fun i => (p.1 i).1, fun i r => Function.update p.2 j (fun i => (p.1 i).2) r i))
        (.prodMk (by fun_prop) (.pi fun i => .pi fun r =>
          (IsProj.apply i).comp ((IsProj.apply r).comp (.update j IsProj.id.snd (by fun_prop))))))
  have relabelled : HasCirc (fun (p : (Fin R → Equation k) × Str k) i => relabel p.2 χ (p.1 i)) _ :=
    HasCirc.pi_const fun i =>
      have sample := (IsProj.apply i).comp (IsProj.id (α := (Fin R → Equation k) × Str k)).fst
      (sample.fst.hasCirc (s := 0)).prodMk
        (HasCirc.op (fun y d => y + (d + χ)) (sample.snd.hasCirc (s := 0)) (hasCirc_dot sample.fst IsProj.id.snd))
  have both := Computes.small (fun p : Bool × Bool => p.1 && p.2) (by count_costs; omega)
  have thinning := (Samples.coin r).map
    (both.comp_proj (g := fun p : ((Fin R → Equation k) × Bool) × Bool => (p.1.2, p.2)) (by fun_prop))
  refine (((Samples.string k).map relabelled.computes).procedure.bind (placed.comp_proj IsProj.id.snd)).bind
    thinning.procedure |>.mono ?_
  simp only [runCost]
  count_costs
  simp only [hk, hR]
  omega

/-- Reducing the samples of a bucket adds little to this. -/
theorem procedure_run (hb : b = 163) (hk : k = 4032) (hR : R = 1392640) {D : Test R k}
    (hD : Procedure D (runCost T + .ofTime (2 ^ 41))) :
    Procedure (fun p : (Batch b k × Equation k) × (Fin R → Equation (b + k)) => run D p.1.1 p.1.2 p.2)
      (runCost T + .ofTime (2 ^ 42)) := by
  have reduced : HasCirc (fun p : ((Batch b k × Equation k) × Equation (b + k)) × F2 => reduce p.1.1.1 p.1.1.2 p.1.2 p.2) _ :=
    HasCirc.add (s := 0) (IsProj.hasCirc (by fun_prop)) (.add
      (HasCirc.sum .univ fun l _ => HasCirc.smul (s := 0) (t := 0)
        ((IsProj.apply l).comp (isProj_front IsProj.id.fst.snd.fst)).hasCirc (IsProj.hasCirc (by fun_prop)))
      (HasCirc.smul (s := 0) (t := 0) IsProj.id.snd.hasCirc (IsProj.hasCirc (by fun_prop))))
  have all := Samples.pi fun i => ((Samples.uniform F2).map reduced.computes).comp_proj
    (g := fun p : (Batch b k × Equation k) × (Fin R → Equation (b + k)) => (p.1, p.2 i)) (by fun_prop)
  refine (all.procedure.bind (hD.comp_proj IsProj.id.snd)).mono ?_
  simp only [runCost, Finset.card_univ]
  count_costs
  simp only [hb, hk, hR]
  omega

/-- Whether one of the first `j` coins shows heads. -/
def anyBelow (coins : ℕ → Law Bool) : (j : ℕ) → Law Bool
  | 0 => .pure false
  | j + 1 => (anyBelow coins j).bind fun seen => (coins j).map fun heads => seen || heads

theorem pr_anyBelow (coins : ℕ → Law Bool) (j : ℕ) :
    (anyBelow coins j).pr (· = true) = 1 - ∏ i : Fin j, (1 - (coins i).pr (· = true)) := by
  induction j with
  | zero => simp [anyBelow, Law.pr_pure]
  | succ j ih =>
    rw [anyBelow, Law.pr_bind, ex_toss, ih, Fin.prod_univ_castSucc]
    simp only [Law.pr_map, Bool.true_or, Bool.false_or, Law.pr_true, Fin.val_castSucc, Fin.val_last]
    ring

/-- Different runs use different buckets, and so they are independent. -/
theorem anyOf_eq_anyBelow {X : Type} (few : B ≤ 2 ^ h) (μ : Law X) (f : X → Law Bool) :
    anyOf B (μ.bind f) = (μ.iid (Str h)).bind fun table => anyBelow (fun j => f (table (bin h j))) B := Law.ext' fun φ => by
  suffices e : ((μ.iid (Str h)).bind fun table => anyBelow (fun j => f (table (bin h j))) B).pr (· = true) =
    (anyOf B (μ.bind f)).pr (· = true) by rw [ex_toss, ex_toss (Law.bind _ _), e]
  have distinct := Law.pi_map_comp (fun _ : Str h => μ) (e := fun j : Fin B => bin h j)
    fun i j e => Fin.ext (bin_injOn (i.2.trans_le few) (j.2.trans_le few) e)
  have product := Law.ex_pi_prod (fun _ : Fin B => μ) fun _ x => 1 - (f x).pr (· = true)
  rw [← distinct, Law.ex_map] at product
  simp only [pr_anyOf, Law.pr_bind, pr_anyBelow, Law.ex_sub, Law.ex_const, product, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Nine tenths of the time go into the runs of the experiment, and the rest into filling the buckets. -/
def tossCost : Cost := ⟨2 ^ 202 + 3664 * 10 ^ 9 * 2 ^ 157, 2 ^ 205, 2 ^ 138, 2 ^ 143 + 2 ^ 137⟩

/-- **The cost of a toss.** -/
theorem readsOnly_toss (hh : h = 103) (hz : z = 54) (hb : b = 163) (hk : k = 4032) (hR : R = 1392640) {D : Test R k}
    (hD : Procedure D (runCost T + .ofTime (2 ^ 41))) (few : B ≤ 2 ^ 103) (time : (B + 1) * T ≤ 2 ^ 202 + 2 ^ 144) :
    ReadsOnly (fun (s : Secret (h + z + (b + k))) (p : Batch b k × Equation k) =>
      anyOf B ((bucket R (back s.value)).bind (run D p.1 p.2))) tossCost := by
  have lookup : ReadsOnly (fun (table : Table (Str h) (Fin R → Equation (b + k))) key => .pure (table key)) _ :=
    Updates.lookup.performs.routine
  have either := (HasCirc.table fun p : Bool × Bool => p.1 || p.2).comp_proj
    (f := fun p : ((Batch b k × Equation k) × Str h × Bool) × Bool => (p.1.2.2, p.2)) (by fun_prop)
  -- Round j looks up bucket j, runs the test on it, and remembers whether some run has shown heads.
  have round := ((lookup.comp_proj fun p : (Batch b k × Equation k) × Str h × Bool => p.2.1).bind
    ((procedure_run hb hk hR hD).readsOnly.comp_proj fun p => (p.1.1, p.2))).map either
  have runs := round.counted (n := B) (d := runCost T + .ofTime (2 ^ 43)) (by omega) false
    (fun table p => anyBelow fun j => run D p.1 p.2 (table (bin h j))) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (by
      simp only [runCost, Fintype.card_prod, Fintype.card_bool]
      count_costs
      simp only [hb, hk, hR]
      omega)
  have fill := (Updates.fill (K := Str h) (V := Fin R → Equation (b + k))).comp_proj
    (IsProj.id (α := (Batch b k × Equation k) × _)).snd
  have all := (fill.performs.routine.bind (runs.comp_proj (·.1.1)).routine).fromBlank HasCapacity.table
  refine (((readsOnly_buckets (d := b + k) hh hz (by omega) hR).bind all.readsOnly).mono ?_).congr
    fun s p => anyOf_eq_anyBelow (h := h) (hh ▸ few) _ _
  simp only [runCost, tossCost, count_table]
  count_costs
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  simp only [hh, hb, hk, hR, Nat.mul_add (B + 1), Nat.mul_one]
  generalize (B + 1) * T = total at time
  omega

end ConstantNoise.LPN
