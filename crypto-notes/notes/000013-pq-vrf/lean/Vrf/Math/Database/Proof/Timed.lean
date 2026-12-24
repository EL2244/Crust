import Vrf.Math.Database.Proof.Counted
/-! # A count of steps is a cost -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Quantum.Textbook Function
open scoped ENNReal
variable {X Y K B σ ι α : Type} [Fintype Y] [Nonempty Y] {Γ : Game X Y K B σ ι} {N : ℕ} {δ η ε : ℝ}

/-- The game whose state also counts the steps. -/
def Game.timed (Γ : Game X Y K B σ ι) : Game X Y K B (σ × ℕ) ι :=
  ⟨Γ.start.map (·, 0), fun u => Γ.draw u.1, fun u k b => (Γ.next u.1 k b, u.2 + 1), fun u => Γ.wins u.1, fun u => Γ.load u.1, Γ.top⟩
theorem pr_le_one {β : Type} (p : PMF β) (E : β → Prop) : pr p E ≤ 1 := by
  rw [pr_eq]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using avg_le_one p (ind_le E))
theorem Game.Ok.timed (ok : Γ.Ok N δ η ε) : Γ.timed.Priced N δ η fun u => .ofReal ε * u.2 := by
  have mem {u} (h : u ∈ Γ.timed.start.support) : u.1 ∈ Γ.start.support ∧ u.2 = 0 := by
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨hs, rfl⟩
  have next (u : σ × ℕ) (k) : ∑' b, Γ.timed.draw u k b * (.ofReal ε * ((Γ.timed.next u k b).2 : ℕ)) = .ofReal ε + .ofReal ε * u.2 := by
    simp only [Game.timed, tsum_const]; push_cast; ring
  refine ⟨⟨fun u h => ok.empty _ (mem h).1, fun u => ok.grows u.1, fun u => ok.rare u.1, fun u => ok.slow u.1,
    fun u D k t h => ⟨(ok.late u.1 D k t h).1, fun _ => pr_le_one _ _⟩⟩, fun u h => by simp [(mem h).2],
    fun u k => (next u k).ge.trans' le_add_self, fun u D k t h w => (next u k).ge.trans' ?_⟩
  exact add_le_add (ENNReal.ofReal_le_ofReal ((ok.late u.1 D k t h).2 w)) le_rfl
theorem mean_timed (φ : σ → Entries X Y → Prop) (p : Prog (Call X K) (Call.Reply Y B) α) (T : X → Option Y) (s : σ) (i : ℕ) (D) :
    mean (seen Γ.timed) p (T, (s, i), D) (mark fun u => φ u.1) = mean (seen Γ) p (T, s, D) (mark φ) := by
  induction p generalizing T s i D with
  | ret a => rw [mean_ret, mean_ret]; rfl
  | draw q k ih => simp only [mean_draw, ih]
  | ask c k ih =>
    cases c with
    | ask x => cases h : T x with
      | some y => rw [ask_some _ _ _ _ h, ask_some _ _ _ _ h, ih]
      | none => simp only [ask_none _ _ _ _ h, ih]
    | look x => cases h : T x with
      | some y => rw [look_some _ _ _ _ h, look_some _ _ _ _ h, ih]
      | none => simp only [look_none _ _ _ _ h, ih]
    | step c => rw [step_mean, step_mean]; exact tsum_congr fun b => congrArg _ (ih ..)
theorem paid_timed (e : ℝ≥0∞) (p : Prog (Call X K) (Call.Reply Y B) α) {m : ℕ} (hm : Law.Calls (· matches .step _) p m)
    (T : X → Option Y) (s : σ) (i : ℕ) (D) :
    mean (seen Γ.timed) p (T, (s, i), D) (paid fun u => e * u.2) ≤ e * (i + m : ℕ) := by
  induction p generalizing m T s i D with
  | ret a => rw [mean_ret, paid]; gcongr; exact Nat.le_add_right i m
  | draw q k ih => rw [mean_draw]; exact (weighted_le q fun b hb => ih b (hm b hb) ..).trans_eq (tsum_const ..)
  | ask c k ih =>
    cases c with
    | ask x => cases h : T x with
      | some y => rw [ask_some _ _ _ _ h]; exact ih y (hm.2 y) ..
      | none => rw [ask_none _ _ _ _ h]; exact (weighted_le _ fun b _ => ih b (hm.2 b) ..).trans_eq (tsum_const ..)
    | look x => cases h : T x with
      | some y => rw [look_some _ _ _ _ h]; exact ih y (hm.2 y) ..
      | none => rw [look_none _ _ _ _ h]; exact (weighted_le _ fun b _ => ih b (hm.2 b) ..).trans_eq (tsum_const ..)
    | step c =>
      have h1 : 1 ≤ m := hm.1
      rw [step_mean]
      refine (weighted_le _ fun b _ => ih b (hm.2 b) ..).trans_eq ((tsum_const ..).trans ?_)
      exact congrArg (fun j : ℕ => e * j) (show i + 1 + (m - 1) = i + m by omega)
theorem chance_timed (p : σ → Prog (Call X K) (Call.Reply Y B) α) (E : σ → Entries X Y → Prop) :
    chance Γ.timed (fun u => (fun _ => ()) <$> p u.1) (fun u => E u.1) = chance Γ (fun s => (fun _ => ()) <$> p s) E := by
  rw [chance_eq Γ.timed fun u => p u.1, chance_eq]
  exact congrArg _ ((tsum_map_mul' _ _ _).trans (tsum_congr fun s => congrArg _ (mean_timed E ..)))
theorem Pays.resists {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {n m N J top : ℕ} {δ η ε e e' : ℝ}
    (h : Pays o p n N J top δ η (m * ε) e e') : Resists o p n m N J top δ η ε e e' := by
  intro X Y K B σ ι _ _ _ Γ H ok hJ ht hH P
  have := h X Y K B _ ι Γ.timed (fun u => H u.1) _ ok.timed hJ ht (fun u => (hH u.1).1) (by
    rw [spent_eq Γ.timed fun u => (H u.1).run p]
    refine (tsum_map_mul' _ _ _).trans_le ((weighted_le _ fun s _ => paid_timed _ _ (hH s).2 ..).trans_eq ?_)
    rw [tsum_const, zero_add, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm])
  exact ⟨(chance_timed (fun s => (H s).run p) Γ.wins).ge.trans this.1, (chance_timed (fun s => (H s).run p) Γ.Heavy).ge.trans this.2⟩
theorem counted : Counted := fun Q α R o p q n m J top δ η ε hp hδ hη hε _ =>
  (countedPays Q α R o p q n J top δ η (m * ε) hp hδ hη (by positivity)).resists
end Vrf.Database
