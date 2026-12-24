import NodeHiding.SmallJoins
import NodeHiding.AttemptDefinition
/-! The attempt is a function of its record. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F
attribute [local irreducible] prover colU least tries
variable {P} {W : ℕ → ℕ → K} {x : Fin 8 → K}

theorem trace_coins {Msg C : Type} (Ps : List C → Prop) (Pv : List C → Msg) (Γ : List Msg → C) (n : ℕ) :
    chal Γ (trace Ps Pv Γ n).1 = (trace Ps Pv Γ n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trace]
    split_ifs
    · simp only [chal, ih]
    · exact ih

theorem trace_len {Msg C : Type} (Ps : List C → Prop) (Pv : List C → Msg) (Γ : List Msg → C) (n : ℕ) :
    (trace Ps Pv Γ n).2.length ≤ n := by
  obtain ⟨m, l, e, -⟩ := trace_run Ps Pv Γ n
  rw [e, run_len]; exact l

theorem run_full [Finite K] [Finite F] (μ : Mask K F) (Γ : List (Option (Vw K F)) → Coin F) (n : ℕ)
    (h : (trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) (n + 1)).2.length = n + 1) :
    let v := trace (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) (n + 1)
    (run ((iop S P).msg x W μ) Γ (n + 1)).2.tail = v.2.tail ∧ InCut S v.2.tail := by
  have a := (run_cut S (P := P) (W := W) (x := x) μ Γ n).2
  have l := trace_len (InCut S) (prover S P W μ) (fun ms => Γ (ms.map some)) n
  simp only [trace, run] at h ⊢
  split_ifs at h ⊢ with g
  · exact ⟨(a.resolve_right fun q => q.2 g).2, g⟩
  · omega

variable [Finite K] [Finite F] {Z By : Type} {e : ℕ} (R : Tail K F Z By e)
omit [Field K] [Field F] [Algebra K F] [Finite K] [Finite F] in
theorem out_congr (q) {n : ℕ} {ms ms' so so'} (a : 42 ≤ n → ms = ms') (b : n = 43 → so = so') :
    R.out q n ms so = R.out q n ms' so' := by
  by_cases h : 42 ≤ n
  · rw [a h]
    by_cases g : n = 43
    · rw [b g]
    · simp only [Tail.out, g, false_and, if_false]
  · simp only [Tail.out, h, show n ≠ 43 by omega, false_and, if_false]

theorem read_prec (I : IOP _ (ℕ → ℕ → K) (Mask K F) _ _ _ _) (d) (q : Pub K Z e)
    (hq : q = (x, d.2.1, fun t => R.H t (d.2.2 t) (I.leaf x W d.1 [] t + hankel d.2.1 (d.2.2 t)))) (v)
    (hv : v = run (I.msg x W d.1) (fun ms => R.strat q ms.reduceOption) I.n) :
    R.read S x (prec I R.hsh x W d) = R.out q (stopAt S (chal (R.strat q) v.1.reduceOption)) v.1.reduceOption
      fun t => if I.opened x v.1 v.2.tail t then some (d.2.2 t) else none := by
  subst hv hq; rfl

theorem iop_n : (iop S P).n = 43 := by simp only [iop]
theorem iop_leaf (μ : Mask K F) (cs t) : (iop S P).leaf x W μ cs t = S.col (colU S (put μ.1 W) (nat μ.2) t) := by
  simp only [iop]
theorem iop_opened (ms cs t) : (iop S P).opened x ms cs t ↔
    cs.length = 42 ∧ InCut S cs ∧ ∃ j, ((feed cs 41).t.map fun e => e j) = some t := by simp only [iop]

theorem attempt_read (d) : R.attempt S P x W d = R.read S x (prec (iop S P) R.hsh x W d) := by
  obtain ⟨q, hq⟩ : ∃ q : Pub K Z e, q = (x, d.2.1, fun t =>
    R.H t (d.2.2 t) (S.col (colU S (put d.1.1 W) (nat d.1.2) t) + hankel d.2.1 (d.2.2 t))) := ⟨_, rfl⟩
  rw [read_prec S R (iop S P) d q (by simp only [iop_leaf, hq]) _ rfl, iop_n, Tail.attempt, ← hq]
  have r : ∀ ms : List (Vw K F), (ms.map some).reduceOption = ms := fun ms => by induction ms <;> simp [*]
  have a := (run_cut S (P := P) (W := W) (x := x) d.1 (fun ms => R.strat q ms.reduceOption) 43).1
  have f := run_full S (P := P) (W := W) (x := x) d.1 (fun ms => R.strat q ms.reduceOption) 42
  obtain ⟨l, o⟩ := stops_fixed S (prover S P W d.1) (R.strat q)
  have k := trace_coins (InCut S) (prover S P W d.1) (R.strat q) 43
  rw [show 42 + 1 = 43 by norm_num] at f
  simp only [r] at a f
  generalize trace (InCut S) (prover S P W d.1) (R.strat q) 43 = v at *
  generalize trace (InLive S) (prover S P W d.1) (R.strat q) 43 = w at *
  generalize run ((iop S P).msg x W d.1) (fun ms => R.strat q ms.reduceOption) 43 = u at *
  rw [a, k, ← l]
  refine out_congr R q (fun g => ?_) fun g => ?_
  · rw [o.resolve_right (by omega)]
  · obtain rfl := o.resolve_right (by omega)
    obtain ⟨b, c⟩ := f g
    simp only [iop_opened, b, c, List.length_tail, g, true_and]
end NodeHiding
