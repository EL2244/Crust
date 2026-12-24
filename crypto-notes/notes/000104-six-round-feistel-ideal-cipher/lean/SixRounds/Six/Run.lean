import SixRounds.Six.Respond
import SixRounds.Simulators.Convinces

/-!
# A whole run of the distinguisher

By induction on the distinguisher, every position is safe for the event that it goes on to output `b` in the real world and
for the probability that it does so in the ideal world.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] [DecidableEq K] [DecidableEq W] [Finite K] [Finite W] {M : ℕ}
  (gauss : LinearSystem M → Fin M → F2) (q : ℕ) (b : Bool)

/-- The probability that `D` outputs `b` in the ideal world with the cipher `E`, and that the simulator asks few distinct queries,
counting those it has `asked` already. The simulator has the table `T` and random words for `m` queries. -/
def success (m : ℕ) (D : Distinguisher K W) (T : Table K W) (asked : List (K × Bool × (W × W))) (E : Cipher K W) : ℝ :=
  (unif (Fin m → Fin M → W)).pr fun ρ => (simulator K W gauss q).run (oracleOf E) D (T, List.ofFn ρ) = b ∧
    (asked ++ askedBy (simulator K W gauss q) (oracleOf E) D (T, List.ofFn ρ)).toFinset.card ≤ 2 * M ^ 4

variable {gauss q b}

/-- It is enough to bound that probability from below at the start. -/
theorem convinces_of_success {ε : ℝ} (h : ∀ D : Distinguisher K W, D.AtMost q → ∀ b,
    ((randomOracle _ _).pr fun F => D.run (realWorld F) = b) - ε ≤ (unif (Cipher K W)).ex (success gauss q b q D [] [])) :
    Convinces (simulator K W gauss q) feistel (randomOracle _ _) (idealCipher K (W × W)) q (2 * M ^ 4) ε := by
  refine fun D hD b => (h D hD b).trans_eq <| (unif (Cipher K W)).ex_congr fun E => (unif (Fin q → _ → W)).pr_congr fun ρ => ?_
  exact and_congr_right fun _ =>
    iff_of_eq (congrArg (Finset.card · ≤ _) (Finset.ext fun _ => by simp only [List.mem_toFinset]; rfl))

omit [Finite K] in
theorem success_ret {m} {T : Table K W} {asked : List (K × Bool × (W × W))} (few : asked.toFinset.card ≤ 2 * M ^ 4) :
    success gauss q b m (.ret b) T asked = fun _ => 1 :=
  funext fun _ => Law.pr_eq_one _ fun _ => ⟨rfl, by simpa only [askedBy, List.append_nil] using few⟩

omit [Finite K] in
/-- A round query uses the next `M` random words. -/
theorem success_round {m z k} {T : Table K W} {asked E} : success gauss q b (m + 1) (.ask (.inr z) k) T asked E =
    (unif (Fin M → W)).ex fun ω₀ =>
      success gauss q b m (k (.inr ((((respond gauss T z ω₀).run (oracleOf E)).lookup z).getD 0)))
        ((respond gauss T z ω₀).run (oracleOf E)) (asked ++ (respond gauss T z ω₀).asked (oracleOf E)) E := by
  have split (P : (Fin (m + 1) → Fin M → W) → Prop) :
      (unif _).pr P = (unif _).ex fun ω₀ => (unif _).pr fun ρ => P (Fin.cons ω₀ ρ) := by
    simpa using congrArg (·.pr id) (law_finCons P)
  rw [success, split]
  refine Law.ex_congr _ fun ω₀ => Law.pr_congr _ fun ρ => ?_
  have step : (simulator K W gauss q).step (T, List.ofFn (Fin.cons ω₀ ρ : Fin (m + 1) → Fin M → W)) z =
      (respond gauss T z ω₀).bind fun T => .ret ((T.lookup z).getD 0, T, List.ofFn ρ) := by
    rw [show List.ofFn (Fin.cons ω₀ ρ : Fin (m + 1) → Fin M → W) = ω₀ :: List.ofFn ρ by simp [List.ofFn_succ]]
    rfl
  rw [Simulator.run, askedBy, step]
  simp only [QueryAlg.run_bind, QueryAlg.asked_bind, QueryAlg.run, QueryAlg.asked, List.append_nil, List.append_assoc]

/-- **The induction on the distinguisher.** -/
theorem Safe.run (large : 4 * M ^ 4 ≤ Nat.card W ^ 2) (solver : IsSolver gauss) (S : (Point K W → W) → Finset (Point K W))
    {m : ℕ} {D : Distinguisher K W} (hD : D.AtMost m) (T A failed asked) :
    Safe M S (fun F => Suspected F (S F) asked ∧ D.run (realWorld F) = b ∧ ∀ z ∈ D.asked (realWorld F), Covers F (S F) z)
      T A failed (success gauss q b m D T asked) := by
  induction D generalizing m T A failed asked with
  | ret a =>
    refine .of_possible (fun _ => Law.pr_nonneg _ _) fun F _ ⟨few, output, _⟩ con => ?_
    have : asked.toFinset.card ≤ 2 * M ^ 4 := calc
      _ ≤ ((suspects F (S F)).image (·.1.query)).card :=
        Finset.card_le_card fun z hz => Finset.mem_image.2 (few z (List.mem_toFinset.1 hz))
      _ ≤ 2 * (S F).card ^ 4 := Finset.card_image_le.trans (card_suspects _)
      _ ≤ 2 * M ^ 4 := by gcongr; exact con.small
    rw [show a = b from output, success_ret this]
    exact .one
  | ask z k ih =>
    obtain _ | m := m
    · exact hD.elim
    rcases z with z | z
    · -- A cipher query.
      have answer (y) : ((Side.ofQuery z).opposite y).query.2.2 = y := by simp [Side.opposite]
      rw [show success gauss q b (m + 1) (.ask (.inl z) k) T asked =
          fun E => success gauss q b (m + 1) (k (.inl (across E (.ofQuery z)).query.2.2)) T asked E from
        funext fun E => by rw [across, answer, Side.query_ofQuery]; rfl]
      refine .query (Y := fun s => success gauss q b (m + 1) (k (.inl s.query.2.2)) T asked) (fun F hF => hF.2.2 _ (.head _))
        (fun _ _ => Law.pr_nonneg _ _) fun s A' _ _ => (ih _ ((hD _).mono m.le_succ) _ _ _ _).mono ?_
      rintro F _ ⟨⟨few, output, covers⟩, rfl⟩ -
      rw [← Side.opposite_feistel, answer, Side.query_ofQuery]
      exact ⟨few, output, fun x hx => covers x (.tail _ hx)⟩
    · -- A round query.
      rw [show success gauss q b (m + 1) (.ask (.inr z) k) T asked = _ from funext fun _ => success_round]
      refine .run_respond large solver
        (Y := fun T later => success gauss q b m (k (.inr ((T.lookup z).getD 0))) T (asked ++ later))
        (fun _ _ _ => Law.pr_nonneg _ _) (fun F hF => hF.2.2 (.inr z) (.head _))
        fun T later A failed => (ih _ (hD _) _ _ _ _).mono ?_
      rintro F _ ⟨⟨few, output, covers⟩, few', answered⟩ con
      obtain ⟨y, hy⟩ := answered.exists_lookup
      obtain rfl : F z = y := (con.entries _ (mem_of_lookup hy)).1
      rw [hy]
      exact ⟨List.forall_mem_append.2 ⟨few, few'⟩, output, fun x hx => covers x (.tail _ hx)⟩

end SixRounds.Six
