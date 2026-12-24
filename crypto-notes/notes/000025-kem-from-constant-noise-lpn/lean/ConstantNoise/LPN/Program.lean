import ConstantNoise.Coins.ReadingProgram
import ConstantNoise.Coins.SearchProgram
import ConstantNoise.LPN.Solver
import ConstantNoise.LPN.TossProgram

/-! # The cost of the solver

Nearly all of it is spent on the 1.1 · 10^13 tosses. Scoring all the 2^168 values of every piece costs less than 2^221. -/

noncomputable section
namespace ConstantNoise.LPN
open Complexity Binary
variable {σ α : Type} [Store σ] [Bits α] {h z a b k d p R B N m : ℕ}

open Classical in
/-- Gaussian elimination makes a batch from independent samples. If they are dependent, the other batch is returned. -/
theorem hasCirc_batchOf (hb : b = 163) (hk : k = 4032) :
    HasCirc (fun p : (Fin b → Equation (b + k)) × Batch b k =>
      if LinearIndependent F2 fun j => front (p.1 j).1 then batchOf p.1 else p.2) (2 ^ 42) := by
  have sample (j) : IsProj fun p : (Fin b → Equation (b + k)) × Batch b k => p.1 j := by fun_prop
  have inverse (l j : Fin b) := ((IsProj.apply j).comp (IsProj.apply l)).comp_circ
    (hasCirc_pseudoInverse.comp_proj (IsProj.pi fun j => isProj_front (sample j).fst))
  have rows := HasCirc.pi_const fun l => HasCirc.sum .univ fun j _ => (inverse l j).smul ((sample j).hasCirc (s := 0))
  have units := HasCirc.pi_const fun l => HasCirc.sum .univ fun j _ =>
    (inverse l j).smul ((isProj_front (sample j).fst).hasCirc (s := 0))
  have shorten : IsProj fun (x : Fin b → Equation (b + k)) l => (back (x l).1, (x l).2) :=
    .pi fun l => (isProj_back (IsProj.apply l).fst).prodMk (IsProj.apply l).snd
  refine ((HasCirc.ite (units.eqTest ((IsProj.const fun l : Fin b => (Pi.single l 1 : Str b)).hasCirc (s := 0)))
    (shorten.comp_circ rows) (IsProj.id.snd.hasCirc (s := 0))).mono ?_).congr fun p => if_congr ?_ rfl rfl
  · simp only [Finset.card_univ]
    count_costs
    norm_num [hb, hk]
  · simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact independent_iff_reduces.trans funext_iff.symm

/-- Each sample of a batch takes a whole pass, of which only the bucket with the first part 0 is used. -/
theorem readsOnly_drawBatch (hh : h = 103) (hz : z = 54) (hb : b = 163) (hk : k = 4032) (tries : ℕ) :
    ReadsOnly (fun (s : Secret (h + z + (b + k))) (_ : α) => drawBatch (back s.value) tries)
      ((passCost.times 163 + .gates (2 ^ 42)).times tries) := by
  have zero : bucketName z (0 : Str h) = 0 := append_front_back 0
  have sample : ReadsOnly (fun (s : Secret (h + z + (b + k))) (_ : α) => sampleOff (back s.value) 0) passCost :=
    ((readsOnly_pass hh hz (by omega)).map_proj (·.2 0)).congr fun s _ => by
      rw [Law.pi_map_apply, restOf, zero, zero_dotProduct]
  induction tries with
  | zero => exact (ReadsOnly.circuit (t := 0) (IsProj.const 0).hasCirc).mono (by count_costs; omega)
  | succ tries ih =>
    have choose := (hasCirc_batchOf hb hk).comp_proj
      (f := fun p : (α × (Fin b → Equation (b + k))) × Batch b k => (p.1.2, p.2)) (by fun_prop)
    refine (((ReadsOnly.pi fun _ : Fin b => sample).bind ((ih.comp_proj (·.1)).map choose)).mono ?_).congr
      fun s _ => Law.bind_congr _ fun x => ?_
    · simp only [passCost, hb]
      count_costs
      omega
    · dsimp only
      split_ifs
      exacts [(Law.map_const _ _).symm, rfl]

theorem hasCirc_errorOf {s : α → Str d} {x : α → Equation d} (hs : IsProj s) (hx : IsProj x) :
    HasCirc (fun a => errorOf (s a) (x a)) (0 + 2 * d + 1) :=
  HasCirc.op (· - ·) hx.snd.hasCirc (Binary.hasCirc_dot hx.fst hs)

/-- Scoring all values of a piece. -/
theorem readsOnly_bestVector (short : d ≤ 168) (hm : m = 172 * 10 ^ 9) :
    ReadsOnly (fun (_ : σ) (p : α × (Fin (2 * m) → Equation d)) => .pure (bestVector p.2)) ⟨2 ^ 216, 2 ^ 50, 2 ^ 50, 2 ^ 50⟩ := by
  have best := ReadsOnly.bestVector (σ := σ) (d := d) (cap := 2 * m) (by omega) (by omega)
  refine (best.comp_proj fun p : α × (Fin (2 * m) → Equation d) => p.2).mono ?_
  count_costs
  rw [hm]
  exact ⟨(Nat.mul_le_mul (Nat.succ_le_succ (Nat.pow_le_pow_right two_pos short)) (show _ ≤ 3 * 2 ^ 46 by omega)).trans
    (by norm_num), by omega⟩

/-- Each of the `p` pieces takes `m` tosses and one exhaustive search. -/
theorem readsOnly_thirdPart {coin : σ → α × Equation k → Law Bool} (hcoin : ReadsOnly coin tossCost) (cut : Fin p × Fin d ≃ Fin k)
    (flip : F2) (short : d ≤ 168) (hm : m = 172 * 10 ^ 9) :
    ReadsOnly (fun s batch => readThirdPart cut flip m fun q => coin s (batch, q))
      (((Cost.gates 1 + tossCost).collecting m + ⟨2 ^ 216, 2 ^ 50, 2 ^ 50, 2 ^ 50⟩).times p) := by
  have placed (j) : HasCirc (fun q : α × Equation d => onPiece cut flip j q.2) (0 + 1) :=
    (IsProj.pi fun c => IsProj.ite _ ((IsProj.apply _).comp IsProj.id.snd.fst) (.const 0)).hasCirc.prodMk
      (IsProj.op (· + ·) IsProj.id.snd.snd (.const flip))
  have piece (j) := (((ReadsOnly.circuit (placed j)).bind (hcoin.comp_proj fun q => (q.1.1, q.2))).collect_heads (m := m)
    (cap := 2 * m) (by omega) (by omega) (by omega)).bind (readsOnly_bestVector short hm)
  exact (ReadsOnly.pi piece).map_proj fun q c => q.2 (cut.symm c).1 (cut.symm c).2

/-- The first part takes `m` plain samples and one more exhaustive search. -/
theorem readsOnly_firstPart (ha : a = 157) (hd : d = 4195) (hm : m = 172 * 10 ^ 9) :
    ReadsOnly (fun (s : Secret (a + d)) rest => readFirstPart m s.value rest)
      ((Cost.gates 20000).collecting m + ⟨2 ^ 216, 2 ^ 50, 2 ^ 50, 2 ^ 50⟩) := by
  have sample : ReadsOnly (fun (s : Secret (a + d)) (_ : Str d) => lpnSample s.value) _ := Routine.sample
  have equation := (((isProj_front IsProj.id.snd.fst).hasCirc (s := 0)).prodMk (hasCirc_errorOf (α := Str d × Equation (a + d))
    IsProj.id.fst ((isProj_back IsProj.id.snd.fst).prodMk IsProj.id.snd.snd))).prodMk ((IsProj.const true).hasCirc (s := 0))
  exact (ReadsOnly.collect (c := .gates 20000) (m := m) (cap := 2 * m) ((sample.map equation).mono (by count_costs; omega))
    (by omega) (by omega) (by omega)).bind (readsOnly_bestVector (by omega) hm)

/-- **Cost.** The solver takes the time 1.39 · 2^245, and its memory is below 2^144. -/
theorem readsOnly_solver {D : Test R k} {tries : ℕ} (rule : SearchRule) (cut : Fin p × Fin d ≃ Fin k) (flip : F2)
    (sizes : h = 103 ∧ z = 54 ∧ b = 163 ∧ k = 4032 ∧ p = 24 ∧ d = 168)
    (counts : N = 693 * 10 ^ 10 ∧ m = 172 * 10 ^ 9 ∧ tries = 40)
    (htoss : ReadsOnly (fun (s : Secret (h + z + (b + k))) (p : Batch b k × Equation k) => toss D B (back s.value) p.1 p.2)
      tossCost) :
    ReadsOnly (fun (s : Secret (h + z + (b + k))) (_ : Unit) => solver D B rule cut flip N m tries s.value)
      ⟨178 * 2 ^ 238, 2 ^ 210, 26 * 2 ^ 138, 2 ^ 143 + 2 ^ 138⟩ := by
  obtain ⟨hh, hz, hb, hk, hp, hd⟩ := sizes
  obtain ⟨hN, hm, htries⟩ := counts
  have searching := ReadsOnly.search (B := 1) (N := N) rule (readsOnly_drawBatch (α := Unit) hh hz hb hk tries)
    (ReadsOnly.circuit (t := 0) (IsProj.id (α := Unit × Batch b k)).snd.hasCirc)
    (htoss.comp_proj fun batch : Batch b k => (batch, 0)) Nat.one_pos (by omega)
  have third := (readsOnly_thirdPart htoss cut flip hd.le hm).comp_proj fun q : Unit × Batch b k => q.2
  have second := (IsProj.id.fst.append IsProj.id.snd).comp_circ ((HasCirc.pi_const fun l : Fin b =>
    hasCirc_errorOf (α := (Unit × Batch b k) × Str k) IsProj.id.snd ((IsProj.apply l).comp IsProj.id.fst.snd)).prodMk
      (IsProj.id.snd.hasCirc (s := 0)))
  have first := (readsOnly_firstPart (a := h + z) (d := b + k) (by omega) (by omega) hm).map_proj
    (fun q => Fin.append q.2 q.1) (IsProj.id.snd.append IsProj.id.fst)
  have all := searching.bind (third.bind ((ReadsOnly.circuit second).bind (first.comp_proj (·.2))))
  refine (all.mono ?_).congr fun s _ => by simp only [solver, Law.pure_bind]
  simp only [passCost, tossCost, Cost.collecting]
  count_costs
  norm_num [hb, hk, hp, hN, hm, htries]

end ConstantNoise.LPN
