import Choiceless.Runs
/-! Two runs that agree at every step of one of them have the same outcome. -/
namespace Choiceless.Program

variable {τ : Vocabulary} {P : Program τ} {𝔄 𝔄' : FinStructure τ} {n : ℕ}

/-- The two runs are both infinite, or they have the same length, the same number of active objects and the same
answer. -/
structure SameRun (P : Program τ) (𝔄 𝔄' : FinStructure τ) : Prop where
  haltsAt : ∀ n, P.HaltsAt 𝔄 n ↔ P.HaltsAt 𝔄' n
  active : ∀ n, P.HaltsAt 𝔄 n → (P.activeInRun 𝔄).ncard = (P.activeInRun 𝔄').ncard
  accepts : P.Accepts 𝔄 ↔ P.Accepts 𝔄'

theorem HaltsAt.inRun_iff (h : P.HaltsAt 𝔄 n) {i : ℕ} : P.InRun 𝔄 i ↔ i ≤ n :=
  ⟨fun run => not_lt.1 fun lt => run n lt h.2, fun le j lt => h.1 j (lt.trans_le le)⟩

theorem HaltsAt.activeInRun_eq (h : P.HaltsAt 𝔄 n) : P.activeInRun 𝔄 = P.activeUpTo 𝔄 n := by
  ext; simp [activeInRun, activeUpTo, h.inRun_iff]

theorem HaltsAt.active_le (halts : P.HaltsAt 𝔄 n) {i : ℕ} (run : P.InRun 𝔄 i) :
    (active (P.state 𝔄 i)).ncard ≤ (P.activeInRun 𝔄).ncard := by
  refine Set.ncard_le_ncard (fun x hx => ⟨i, run, hx⟩) ?_
  rw [halts.activeInRun_eq]
  exact (Set.finite_le_nat n).biUnion fun i _ => (P.isDomain_active 𝔄 i).finite

theorem SameRun.of_agreesAt (agree : ∀ n, P.InRun 𝔄 n → P.AgreesAt 𝔄 𝔄' n) : P.SameRun 𝔄 𝔄' := by
  have inRun (n : ℕ) : P.InRun 𝔄 n ↔ P.InRun 𝔄' n := by
    induction n with
    | zero => simp [InRun]
    | succ n ih =>
      simp only [InRun, Nat.forall_lt_succ_right]
      exact (and_congr_right fun run => ((agree n run).isTrue _).not).trans (and_congr_left' ih)
  have haltsAt (n : ℕ) : P.HaltsAt 𝔄 n ↔ P.HaltsAt 𝔄' n :=
    (and_congr_right fun run => (agree n run).isTrue _).trans (and_congr_left' (inRun n))
  refine ⟨haltsAt, fun n h => ?_, exists_congr fun n => ?_⟩
  · rw [h.activeInRun_eq, ((haltsAt n).1 h).activeInRun_eq, (agree n h.1).active]
  · exact (and_congr_right fun h => (agree n h.1).isTrue _).trans (and_congr_left' (haltsAt n))

end Choiceless.Program
