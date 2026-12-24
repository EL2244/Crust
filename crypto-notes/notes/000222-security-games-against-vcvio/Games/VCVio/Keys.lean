import Games.Layer.Paths
import Games.N000006.Fresh
import Games.N000006.Keys
import Games.N000006.Ordinary
import Games.VCVio.Keyed
/-! The terms for a PRF under many keys in the bounds of notes 000006 and 000008 are sums of VCVio's advantages under one key. -/
open OracleComp OracleSpec Sylvanite References.Oracle PRFScheme
namespace Games.VCVio
variable {K D A : Type} [Fintype K] [Nonempty K] [DecidableEq D] [Fintype A] [Nonempty A] [SampleableType A]

/-- The difference of VCVio's two experiments for `F` under a uniform key. -/
noncomputable def gap (F : K → D → A) (B : PRFAdversary D A) : ℝ :=
  (𝒟[prfRealExp ⟨anyOf K, F⟩ B] {true}).toReal - (𝒟[prfIdealExp B] {true}).toReal

/-- `B` acts as `c` against every oracle and asks it at most `q` times. -/
def Acts (B : PRFAdversary D A) (c : Comp D (fun _ => A) Bool) (q : ℕ) : Prop :=
  Same (comp fair (R := fun _ => A) B) c ∧ B.IsQueryBoundP (· matches .inr _) q

theorem bound_iff {Q α} {R : Q → Type} (oa : OracleComp (unifSpec + hs R) α) (n) :
    oa.IsQueryBoundP (· matches .inr _) n ↔ (dice (toDice oa)).QBound n := by
  refine .trans ?_ (dice_cost (fun _ => true) _ n)
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact Iff.rfl
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    rcases t with i | q
    · simp only [ih]; exact ⟨(·.2), fun h => ⟨by simp, h⟩⟩
    · refine .trans ?_ (Iff.rfl : (1 ≤ n ∧ ∀ r, (toDice (k r)).AtMost (fun _ => true) (n - 1)) ↔ _)
      simp [ih, Nat.succ_le_iff]

theorem exists_acts (F : K → D → A) {c : Comp D (fun _ => A) Bool} (h : Rolls c) {q} (hq : c.QBound q) :
    ∃ B, Acts B c q ∧ gap F B = prfGap (PMF.uniformOfFintype K) F c := by
  obtain ⟨d, e⟩ := h
  refine ⟨ofDice d, ⟨comp_ofDice d ▸ e, (bound_iff ..).2 ((toDice_ofDice d).symm ▸ e.cost hq)⟩, ?_⟩
  rw [gap, evalDist_apply_singleton, evalDist_apply_singleton, pr_law, pr_law, prfReal_eq, prfIdeal_eq, law_uniform]
  erw [toDice_ofDice]
  simp only [prfGap, prfReal, prfIdeal, e.eval, e.rom]

section
open Selection Games.N000008
variable (G : Protocol) (f : Protocol.Prf G) {A : G.Forger} {p q} (hA : Protocol.Bounded p A q) [SampleableType (Protocol.Coins G)] [SampleableType G.Word]

/-- The value `x` is a sum of VCVio's advantages over `n q_p` seeds and `n (n - 1) / 2` pairs, for distinguishers that run `h` themselves. -/
def N000008.Splits {τ} (h : ∀ q, τ → PMF (G.S.All.R q × τ)) (t : τ) (A : G.Forger) (q : Protocol.Budget) (x : ℚ) : Prop := ∃ B B' : ℕ → _,
  (∀ j, Acts (B j) (seedSolver G h t f A j) (G.n * q.presign) ∧ Acts (B' j) (pairSolver G h t f A j) (G.n * q.round1)) ∧
  (x : ℝ) = ∑ j ∈ Finset.range (G.n * q.presign), gap f.coins (B j) + ∑ j ∈ Finset.range (G.n.choose 2), gap f.mask (B' j)

include hA in
/-- Note 000008: the term for the PRF in the bounds on the threshold game, for fixed functions and for random hashes. -/
theorem N000008.prf_keys : (∀ F, N000008.Splits G f (fun q (s : Unit) => PMF.pure (F q, s)) () A q (G.advPrf F f (G.experiment A))) ∧
    ∀ o, N000008.Splits G f (fun q => (fix G.S o q).run (ro (unif _))) [] A q
      (G.S.probROM o (G.withPrf f (G.experiment A)) - G.S.probROM o (G.withRandom (G.experiment A))) := by
  have all {τ} (h t) (F : G.S.Functions) (hh : ∀ q t, Rolled (h q t)) (x : ℚ) (e : (x : ℝ) = (((dice (G.withPrf f (G.experiment A))).run h t).map Prod.fst true).toReal -
      (((dice (G.withRandom (G.experiment A))).run h t).map Prod.fst true).toReal) : N000008.Splits (τ := τ) G f h t A q x := by
    obtain ⟨e', r⟩ := experiment_prf G h t f F hh hA
    choose B hB using fun j => exists_acts f.coins (r j).2.2.1 (r j).1
    choose B' hB' using fun j => exists_acts f.mask (r j).2.2.2 (r j).2.1
    exact ⟨B, B', fun j => ⟨(hB j).1, (hB' j).1⟩, (e.trans e').trans (by simp only [hB, hB']; congr!)⟩
  refine ⟨fun F => all _ _ F (fun _ _ => .pure _) _ ?_, fun o => all _ _ (fun | .other q => o q | .g .. => 0 | .last .. => 0) ?_ _ ?_⟩
  · simp only [Protocol.advPrf, Rat.cast_sub, probWith_eq, eval_eq_run]
  · rintro (_ | _ | _) L
    exacts [.pure _, (rolled_ro (fun _ => .unif _) _ _).bind fun _ => .pure _, (rolled_ro (fun _ => .unif _) _ _).bind fun _ => .pure _]
  · simp only [Rat.cast_sub, probROM_eq, wins, rom, run_subst]
end

section
open Faest Faest.Static Games.N000006
variable {G : Faest.Group} (f : Prf G) (E : Setup G) (strong : Bool) {A : Static.Forger G} {q} (hA : Bounded A q)
  [SampleableType (Group.Coins G)] [SampleableType G.Word]

/-- The same with `n q_p` and `n q₁` terms. -/
def N000006.Splits {τ} (h : Query → τ → PMF (G.C.Ans × τ)) (t : τ) (A : Static.Forger G) (q : Budget) (x : ℚ) : Prop := ∃ B B' : ℕ → _,
  (∀ j, Acts (B j) (seedSolver h t f E strong A j) (G.n * q.presign) ∧ Acts (B' j) (pairSolver h t f E strong A j) (G.n * q.round1)) ∧
  (x : ℝ) = ∑ j ∈ Finset.range (G.n * q.presign), gap f.coins (B j) + ∑ j ∈ Finset.range (G.n * q.round1), gap f.mask (B' j)

include hA in
/-- Note 000006: the same term in the bounds for static corruptions, for a fixed hash function and with four random hashes. -/
theorem N000006.prf_keys (H : Query → G.C.Ans) : N000006.Splits f E strong (fun q (s : Unit) => PMF.pure (H q, s)) () A q (advPrf H f (experiment E strong A)) ∧
    N000006.Splits f E strong (fun q => (chosen BlackBox.isRandom H q).run (ro (unif _))) [] A q
      (BlackBox.probMixed H (withPrf f (experiment E strong A)) - BlackBox.probMixed H (withRandom (experiment E strong A))) := by
  have all {τ} (h t) (hh : ∀ q t, Rolled (h q t)) (x : ℚ) (e : (x : ℝ) = (((dice (withPrf f (experiment E strong A))).run h t).map Prod.fst true).toReal -
      (((dice (withRandom (experiment E strong A))).run h t).map Prod.fst true).toReal) : N000006.Splits (τ := τ) f E strong h t A q x := by
    obtain ⟨e', r⟩ := experiment_prf h t f E strong A hh hA
    choose B hB using fun j => exists_acts f.coins (r j).2.2.1 (r j).1
    choose B' hB' using fun j => exists_acts f.mask (r j).2.2.2 (r j).2.1
    exact ⟨B, B', fun j => ⟨(hB j).1, (hB' j).1⟩, (e.trans e').trans (by simp only [hB, hB']; congr!)⟩
  refine ⟨all _ _ (fun _ _ => .pure _) _ ?_, all _ _ (fun q L => ?_) _ ?_⟩
  · simp only [advPrf, Rat.cast_sub, probWith_eq, eval_eq_run]
  · unfold chosen; split
    exacts [(rolled_ro (fun _ => .unif _) _ _).bind fun _ => .pure _, .pure _]
  · simp only [Rat.cast_sub, (mixed_eq ..).1, rom, run_subst]
end

open Faest Games.N000006 in
/-- Note 000006: the PRF with a fresh key for each of `q` calls. -/
theorem N000006.fresh (C : Ctx) (H D) {q} (h : D.AtMost (fun x : Unmodified.PrfQ => x matches .prf _) q) [SampleableType (Unmodified.Coins C)] :
    ∃ B : ℕ → _, (∀ j, Acts (B j) (hybrid (PMF.uniformOfFintype _) (hashed C H) j (numberedCalls C H D)) q) ∧
      (Unmodified.advPrf C H D : ℝ) = -∑ j ∈ Finset.range q, gap (hashed C H) (B j) := by
  obtain ⟨e, r⟩ := fresh_prf C H D h
  choose B hB using fun j => exists_acts (hashed C H) (r j).2 (r j).1
  exact ⟨B, fun j => (hB j).1, e.trans (by simp only [hB])⟩

end Games.VCVio
