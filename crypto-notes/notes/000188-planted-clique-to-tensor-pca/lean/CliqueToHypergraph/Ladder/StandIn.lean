import CliqueToHypergraph.Ladder.Costs

/-!
# Learning a cheap stand-in for a score (Section 3.2)

The stand-in is `clip q`, where `q` is the sum of what the learning steps have found. The paper clips after every step.
Clipping only once keeps the circuit shallow, and progress is then measured by Huber's loss in place of the mean square.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset Function

variable {h n : ℕ}

/-- The mean square of `f - clip q`, plus a linear penalty where `q` has left `[-1, 1]`. -/
def misfit (f q : Row h n → ℝ) : ℝ :=
  (unif (Row h n)).ex fun y => (f y - clip (q y)) ^ 2 + 2 * ((q y - clip (q y)) * (clip (q y) - f y))

theorem sub_clip_mul_nonneg (x : ℝ) {z : ℝ} (hz : |z| ≤ 1) : 0 ≤ (x - clip x) * (clip x - z) := by
  obtain ⟨_, _⟩ := abs_le.1 hz
  rcases clip_cases x with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · simp
  · exact mul_nonneg (by linarith) (by linarith)

theorem misfit_zero (f : Row h n → ℝ) : misfit f (fun _ => 0) = normSq f := by simp [misfit, normSq]

/-- A stand-in that fits no worse than zero does has at most four times the mean square of the score. -/
theorem normSq_standIn_le {f : Row h n → ℝ} (bounded : ∀ y, |f y| ≤ 1) (q : Row h n → ℝ) :
    (normSq fun y => clip (q y)) ≤ 2 * (normSq f + misfit f q) := by
  rw [normSq, normSq, misfit, ← Law.ex_add, ← Law.ex_const_mul]
  exact Law.ex_mono _ fun y => by linarith [sub_clip_mul_nonneg (q y) (bounded y), sq_nonneg (2 * f y - clip (q y))]

/-- Whatever part of the remainder `ψ` accounts for is taken off the misfit. -/
theorem misfit_add_le (f q ψ : Row h n → ℝ) : misfit f (fun y => q y + 2 * ψ y)
    ≤ misfit f q - 4 * (normSq (remainder f q) - normSq fun y => remainder f q y - ψ y) := by
  rw [normSq, normSq, misfit, misfit, ← Law.ex_sub, ← Law.ex_const_mul, ← Law.ex_sub]
  refine Law.ex_mono _ fun y => ?_
  unfold remainder
  linarith [sub_clip_mul_nonneg (q y) (abs_clip_le (q y + 2 * ψ y)),
    sq_nonneg (2 * ψ y - (clip (q y + 2 * ψ y) - clip (q y)))]

theorem abs_remainder_le {f : Row h n → ℝ} (bounded : ∀ y, |f y| ≤ 1) (q : Row h n → ℝ) (y : Row h n) :
    |remainder f q y| ≤ 1 := by
  obtain ⟨_, _⟩ := abs_le.1 (bounded y)
  obtain ⟨_, _⟩ := abs_le.1 (abs_clip_le (q y))
  exact abs_le.2 ⟨by unfold remainder; linarith, by unfold remainder; linarith⟩

variable {α : ℝ} {run steps : ℕ} (c : Costs α h n run steps)

/-- The function `g` is a stand-in of stage `a`: it is odd and bounded, and cheap from a memory of size `S`. -/
structure StandIn (a S : ℕ) (g : GraphScore h n) : Prop where
  odd : ∀ H, IsOdd a (g H)
  bounded : ∀ H y, |g H y| ≤ 1
  cheap : ∃ mem : Memory h n a S, mem.Gives (c.standIn + 1) g

/-- The state after `j` learning steps at stage `a`: the score `f`, and the sum `q` of `j` pieces. -/
structure Fit (a S j : ℕ) (f q : GraphScore h n) : Prop where
  odd_score : ∀ H, IsOdd a (f H)
  odd_sum : ∀ H, IsOdd a (q H)
  bounded : ∀ H y, |f H y| ≤ 1
  cheap : ∃ mem : Memory h n a S, mem.Gives c.score f ∧ mem.Gives (j * c.piece) q

/-- The ladder starts from the constant 1. -/
theorem standIn_one : StandIn c 0 0 fun _ _ => 1 :=
  ⟨fun _ => ⟨fun _ _ _ => rfl, by simp⟩, by simp,
    ⟨Unit, fun _ => (), (IsProj.const _).hasCirc, fun _ _ _ => rfl⟩,
    fun _ _ => 1, (EasyReal.const 1).mono (by omega), rfl⟩

variable {c} {a S j : ℕ} {f q : GraphScore h n}

/-- Building the next score on a stand-in. -/
theorem StandIn.next {a : Fin h} {g : GraphScore h n} (hg : StandIn c a S g) :
    Fit c (a + 1) S 0 (fun H => nextScore α a (g H) H) fun _ _ => 0 := by
  refine ⟨fun H => (hg.odd H).nextScore α H, fun _ => .zero, fun _ _ => abs_clip_le _, ?_⟩
  obtain ⟨mem, G, easy, rfl⟩ := hg.cheap
  let rows (H : InnerGraph h n) : InnerGraph h n := fun e => if e.1.1.1 = a then H e else true
  have wires : IsProj rows := by fun_prop
  refine ⟨⟨_, fun H => (mem.store H, rows H), mem.small.prodMk (wires.hasCirc (s := 0)), fun H H' same => ?_⟩,
    ⟨fun m => nextScore α a (G m.1) m.2, c.easy_score a easy, ?_⟩, fun _ _ => 0, EasyReal.zero.mono (by omega), rfl⟩
  · refine Prod.ext (mem.reads fun e he => same e (Nat.lt_succ_of_lt he)) (funext fun e => ?_)
    exact ite_congr rfl (fun he => same e (by simp [he])) fun _ => rfl
  · have row (H v) : twist (rows H) (a, v) = twist H (a, v) := by unfold twist; simp [rows]
    funext H y
    simp only [nextScore, twisted, row]

namespace Fit

theorem mono (fit : Fit c a S j f q) {S' j' : ℕ} (hS : S ≤ S') (hj : j ≤ j') : Fit c a S' j' f q :=
  let ⟨mem, hf, hq⟩ := fit.cheap
  { fit with cheap := ⟨{ mem with small := mem.small.mono hS }, hf, hq.mono (Nat.mul_le_mul_right _ hj)⟩ }

/-- Adding a known clique to the graph is free. -/
theorem addClique (fit : Fit c a S j f q) (Y : Finset (Inner h n)) :
    Fit c a S j (fun H => f (addClique Y H)) fun H => q (addClique Y H) := by
  refine ⟨fun _ => fit.odd_score _, fun _ => fit.odd_sum _, fun _ => fit.bounded _, ?_⟩
  obtain ⟨mem, ⟨F, hF, rfl⟩, Q, hQ, rfl⟩ := fit.cheap
  exact ⟨⟨_, _, mem.small.comp_proj (isProj_addClique Y), fun H H' same => mem.reads fun e he => by
    simp only [CliqueToHypergraph.addClique, same e he]⟩, ⟨F, hF, rfl⟩, Q, hQ, rfl⟩

theorem standIn (fit : Fit c a S steps f q) : StandIn c a S fun H y => clip (q H y) := by
  refine ⟨fun H => .comp₂ (fun x _ => clip x) (by simp) (fit.odd_sum H) .zero, fun _ _ => abs_clip_le _, ?_⟩
  obtain ⟨mem, -, Q, hQ, rfl⟩ := fit.cheap
  exact ⟨mem, fun m y => clip (Q m y), (c.easy_standIn hQ).mono (by omega), rfl⟩

theorem _root_.CliqueToHypergraph.Costs.easy_remainder {M : Type} [Bits M] {F Q : M → Row h n → ℝ} (hj : j ≤ steps)
    (hF : EasyReal c.score (uncurry F)) (hQ : EasyReal (j * c.piece) (uncurry Q)) :
    EasyReal c.rung (uncurry fun m => remainder (F m) (Q m)) :=
  ((hF.sub (c.easy_standIn (hQ.mono (Nat.mul_le_mul_right _ hj)))).div_const 2).mono (by unfold Costs.rung; omega)

theorem easy_remainder (fit : Fit c a S steps f q) :
    EasyReal ((2 * c.rung + 1) * (S + 1)) (uncurry fun H => remainder (f H) (q H)) := by
  obtain ⟨mem, ⟨F, hF, rfl⟩, Q, hQ, rfl⟩ := fit.cheap
  exact Memory.Gives.easy (mem := mem) ⟨_, c.easy_remainder le_rfl hF hQ, rfl⟩

/-- **One learning step** lowers the misfit in proportion to the chance that the remainder is predicted. -/
theorem learn {Γ K : ℕ} {predicted : (Row h n → ℝ) → Prop} (fit : Fit c a S j f q) (hj : j ≤ steps)
    (learnable : Learnable Γ run K predicted) (μ : Law (InnerGraph h n)) :
    ∃ q', Fit c a (S + c.rung ^ K) (j + 1) f q' ∧ (μ.ex fun H => misfit (f H) (q' H)) ≤
      (μ.ex fun H => misfit (f H) (q H)) - ((μ.pr fun H => predicted (remainder (f H) (q H))) - 1 / Γ) / Γ ^ 2 := by
  obtain rare | often := le_total (μ.pr fun H => predicted (remainder (f H) (q H))) (1 / Γ)
  · exact ⟨q, fit.mono (by omega) (by omega),
      (le_sub_self_iff _).2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))⟩
  obtain ⟨mem, ⟨F, hF, rfl⟩, Q, hQ, rfl⟩ := fit.cheap
  -- The step reads the memory and not the graph, so its cost does not depend on `S`.
  let M := {m // ∀ y, |F m y| ≤ 1}
  let _ : Bits M := .comap Subtype.val
  let stored (H : InnerGraph h n) : M := ⟨mem.store H, fit.bounded H⟩
  have forget : IsProj fun m : M => m.1 := IsProj.id (α := M)
  have wires : IsProj fun z : M × Row h n => (z.1.1, z.2) := (forget.comp IsProj.id.fst).prodMk IsProj.id.snd
  obtain ⟨ψ, ⟨ι, _, store, eval, small, easy, e⟩, gain⟩ := learnable M (μ.map stored)
    (fun m => remainder (F m.1) (Q m.1)) c.rung (by unfold Costs.rung; omega) ((c.easy_remainder hj hF hQ).rewire wires)
    (fun m => abs_remainder_le m.2 _) often
  -- Make what was learned odd, with the best choice of the signs that it may not read.
  let r (H) := remainder (F (mem.store H)) (Q (mem.store H))
  have odd (H) : IsOdd a (r H) :=
    .comp₂ (fun x y => (x - clip y) / 2) (fun _ _ => by rw [clip_neg]; ring) (fit.odd_score H) (fit.odd_sum H)
  obtain ⟨rest, best⟩ := (unif (Row h n)).exists_le_ex fun rest =>
    μ.ex fun H => normSq fun y => r H y - oddPart a rest (ψ (stored H)) y
  have closer := best.trans <| (Law.ex_comm _ _ _).trans_le <| μ.ex_mono fun H => (odd H).ex_normSq_sub_oddPart_le _
  refine ⟨fun H y => Q (mem.store H) y + 2 * oddPart a rest (ψ (stored H)) y, ⟨fit.odd_score, fun H => ?_, fit.bounded,
    ⟨_, fun H => (mem.store H, store (stored H)), ?_, fun H H' same => ?_⟩, ?_, ?_⟩, ?_⟩
  · exact .comp₂ (· + 2 * ·) (fun _ _ => by ring) (fit.odd_sum H) (isOdd_oddPart _ _ _)
  · exact (((forget.hasCirc (s := 0)).prodMk small).comp (f := stored) mem.small).mono (by omega)
  · simp only [stored, mem.reads same]
  · exact ⟨fun m => F m.1, hF.rewire (IsProj.id.fst.fst.prodMk IsProj.id.snd), rfl⟩
  · refine ⟨fun m y => Q m.1 y + 2 * oddPart a rest (eval m.2) y, ?_, by simp only [e]⟩
    rw [add_one_mul]
    exact (hQ.rewire (IsProj.id.fst.fst.prodMk IsProj.id.snd)).add
      (((c.easy_piece a rest easy).rewire (IsProj.id.fst.snd.prodMk IsProj.id.snd)).const_mul 2)
  · refine (μ.ex_mono fun H => misfit_add_le _ _ _).trans ?_
    have gain : (μ.ex fun H => normSq fun y => r H y - ψ (stored H) y) ≤ (μ.ex fun H => normSq (r H)) - 1 / Γ ^ 2 / 4 :=
      gain.trans_eq (by rw [div_div, mul_comm]; rfl)
    have : ((μ.pr fun H => predicted (r H)) - 1 / Γ) / Γ ^ 2 ≤ 1 / Γ ^ 2 :=
      div_le_div_of_nonneg_right ((sub_le_self _ (by positivity)).trans (μ.pr_le_one _)) (by positivity)
    simp only [Law.ex_sub, Law.ex_const_mul]
    linarith

end Fit

end CliqueToHypergraph
