import ShannonKEM.Quantum.Planting.Shares
import ShannonKEM.Quantum.Programs.Widen
/-!
# The last game

Once every slot fits a challenge, the attacker can only search its messages through the hash chain.
With one challenge this bounds her advantage. With many, it bounds the total probability that a
detector catches her at one of the pre-keys.
-/
set_option exponentiation.threshold 2000
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum Function Params Chain Reprogramming Planting
variable {L : QuantumLevel} {S : ℕ} {r : Resources} (X : L.params.Implementation)

namespace Planting

variable (L S) in
/-- The seed, ζ, and the salts and messages. -/
def setting : Law (Seed × Seed × (Fin S → L.params.Point)) :=
  (unif _).bind fun seed => (unif _).bind fun ζ => (unif _).map fun xs => (seed, ζ, xs)

theorem ex_setting (F : (Fin S → L.params.Point) → ℝ) :
    (setting L S).ex (fun s => F s.2.2) = (unif _).ex F :=
  (Law.ex_congr _ fun _ => Law.ex_const ..).trans (Law.ex_const (unif Seed) ((unif _).ex F))

theorem ex_setting_newMessage (n : Fin S) (F : Seed → Seed → (Fin S → L.params.Point) → ℝ) :
    (setting L S).ex (fun s => (newMessage n s.2.2).ex (F s.1 s.2.1)) =
      (setting L S).ex fun s => F s.1 s.2.1 s.2.2 :=
  (unif Seed).ex_congr fun seed => (unif Seed).ex_congr fun ζ => ex_newMessage n (F seed ζ)

/-- The detector's flags: the pre-key in focus, and the others. -/
def detectorRule : FlagRule 2 := ![fun own _ => own, fun own other => (own ∨ other) ∧ ¬ own]

/-- Flags that treat all challenges alike. -/
def evenRule : FlagRule 2 := ![fun _ _ => False, fun own other => own ∨ other]

theorem blind_detectorRule : detectorRule.blind = evenRule.blind := by
  funext i _ other
  fin_cases i <;> simp [FlagRule.blind, detectorRule, evenRule]

theorem own_or_other (n : Fin S) (A : Fin S → Prop) : (A n ∨ ∃ s, s ≠ n ∧ A s) = ∃ s, A s :=
  propext ⟨fun h => h.elim (⟨n, ·⟩) (Exists.imp fun _ => And.right),
    fun ⟨s, h⟩ => (eq_or_ne s n).imp (fun (e : s = n) => e ▸ h) (⟨s, ·, h⟩)⟩

theorem flaggedBy_detectorRule (n : Fin S) (st final) : flaggedBy X n detectorRule st final =
    withFlags (st.oracles X final) (st.flags X (.one n) ∘ Fin.castSucc) := by
  refine congrArg (withFlags _) (funext fun i => funext fun k => funext fun q => ?_)
  fin_cases i
  exacts [rfl, congrArg (· ∧ _) (own_or_other n (st.usesPreKey X · k q))]

theorem flaggedBy_evenRule (n : Fin S) (st final) : flaggedBy X n evenRule st final =
    withFlags (st.oracles X final) (st.flags X .all ∘ ![1, 0]) := by
  refine congrArg (withFlags _) (funext fun i => funext fun k => funext fun q => ?_)
  fin_cases i
  exacts [rfl, own_or_other n (st.usesPreKey X · k q)]

/-- In the game with a uniform key, the shares of the challenges add up to hardly more than 1. -/
theorem sum_uniform_shares (hS : S ≤ 2 ^ 20) (real : Bool)
    {D : QuantumProgram (L.queries.flagged 2) (L.params.Challenge S) Unit} (hD : D.Within r) :
    ∑ n, (setting L S).ex (fun s =>
      share r D (uniformKeyViews X n evenRule real s.1 s.2.1 s.2.2) (s.2.2 n ∘ inl)) ≤
    1001 / 1000 * totalLoad r L.params.κ := by
  have total := totalLoad_nonneg hD L.params.κ
  rcases isEmpty_or_nonempty (Fin S) with _ | ⟨⟨first⟩⟩
  · rw [Finset.sum_eq_zero fun n _ => isEmptyElim n]
    linarith
  obtain ⟨game, one_game⟩ : ∃ game, ∀ n : Fin S, uniformKeyViews X n evenRule real = game := by
    refine ⟨uniformKeyViews X first evenRule real, fun n => ?_⟩
    funext seed ζ xs
    simp only [uniformKeyViews, views, flaggedBy_evenRule]
  simp only [one_game]
  rw [← Law.ex_sum]
  refine ((setting L S).ex_mono fun s => sum_share_le s.2.2 hD (game s.1 s.2.1 s.2.2)).trans ?_
  rw [Law.ex_mul_const, Law.ex_add, Law.ex_const, Law.ex_sum]
  have few := Finset.sum_le_sum (s := .univ) fun (n : Fin S) _ =>
    (ex_setting (L := L) (clashes n)).trans_le (ex_clashes n hS)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at few
  have : (S : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hS
  exact mul_le_mul_of_nonneg_right (by linarith) total

end Planting

/-- **With one challenge, the planted game hides whether its key is real.** -/
theorem planted_advantage (hL : L.IsSpecified) (X : L.params.Implementation) {f : L.Observer 1}
    (hf : IsProgramWithin r f) :
    |plantedGame 0 (play X f .nothing true) - plantedGame 0 (play X f .nothing false)| ≤
      3 * √(r.chainWork L.params.κ / 2 ^ L.params.m) + 1 / 2 ^ 140 := by
  obtain ⟨E, hE, eq⟩ := hf
  obtain rfl : f = fun O F x => E.accepts (withFlags O F) x := by funext O F x; exact eq O F x
  let φ : FlagRule 3 := fun _ _ _ => False
  have u0 : 0 ≤ unitWeight L.params.κ / 2 ^ L.params.m := div_nonneg (unitWeight_nonneg _) (by positivity)
  have work := div_nonneg (chainWork_nonneg hE L.params.κ) (show (0 : ℝ) ≤ 2 ^ L.params.m by positivity)
  have near (real) : Near (3 / 2 * √(r.chainWork L.params.κ / 2 ^ L.params.m) + 1 / 2 ^ 141)
      (plantedGame 0 (play X (fun O F x => E.accepts (withFlags O F) x) .nothing real))
      ((setting L 1).ex fun s =>
        (detachedViews X 0 φ.blind real s.1 s.2.1 s.2.2).ex fun u => E.accepts u.1 u.2) := by
    have similar := Similar.ex (setting L 1) fun s =>
      (message_is_hidden X 0 φ real s.1 s.2.1 s.2.2 hL (by decide) hE).mono
        (add_le_add le_rfl ((guess_le_share hE _ _).trans (mul_le_mul_of_nonneg_left
          (add_le_add (share_le hE _ _) le_rfl) u0)))
    rw [Law.ex_add, Law.ex_const, ex_setting (slip 0)] at similar
    have near := similar.near' (.ex fun _ => .ex fun _ => E.isProbability ..)
      (.ex fun _ => .ex fun _ => E.isProbability ..)
    simp only [Law.ex_bind (newMessage ..)] at near
    rw [ex_setting_newMessage 0 fun seed ζ xs =>
      (plantedViews X 0 φ real seed ζ xs).ex fun u => E.accepts u.1 u.2] at near
    refine Near.mono near ((Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity)))
    linarith [ex_slip (L := L) (0 : Fin 1) (by decide), guess_le_chainWork hE, Real.sq_sqrt work,
      Real.sqrt_nonneg (r.chainWork L.params.κ / 2 ^ L.params.m)]
  have same (seed ζ xs) : detachedViews X (0 : Fin 1) φ.blind true seed ζ xs =
      detachedViews X 0 φ.blind false seed ζ xs := by
    have alone (s : Fin 1) : (s ≠ 0) = False := eq_false fun ne => ne (Subsingleton.elim ..)
    simp only [detachedViews, detached, alone, false_and]
  have real := near true
  simp only [same] at real
  linarith [(real.trans (near false).symm).abs_le]

/-- **With many challenges, detections are rare in the planted games.** The detector is silent unless
its first flag is set somewhere, and `d` is what planting changes for a halted run. -/
theorem planted_detection (hL : L.IsSpecified) (X : L.params.Implementation) (hS : S ≤ 2 ^ 20)
    (D : QuantumProgram (L.queries.flagged 2) (L.params.Challenge S) Unit) (hD : D.Within r)
    (silent : ∀ (O : L.queries.Oracles) B x, D.accepts (withFlags O ![fun _ _ => False, B]) x = 0)
    (small : r.chainWork L.params.κ / 2 ^ L.params.m ≤ 1 / 2 ^ 13) (real : Bool) {d : ℝ}
    (slots : ∀ g : L.Observer S, IsProgramWithin r.halted.watched g → ∀ n seed ζ x,
      √(plantedAt seed ζ x n (play X g .all real)) ≤ √(uniformKeyAt seed ζ x (play X g .all real)) + d) :
    ∑ n, plantedGame n (play X (fun O F => D.accepts (withFlags O (F ∘ Fin.castSucc))) (.one n) real) ≤
      r.chainWork L.params.κ / 2 ^ L.params.m * (106 / 100 + 70 * S * d ^ 2) + 1 / 2 ^ 270 := by
  -- In the detached game the detector never fires.
  have never (n : Fin S) (seed ζ xs) :
      (detachedViews X n evenRule.blind real seed ζ xs).ex (fun u => D.accepts u.1 u.2) = 0 := by
    have quiet (st final x) : D.accepts (flaggedBy X n evenRule.blind st final) x = 0 := by
      rw [← silent (st.oracles X final) (fun k q => False ∨ ∃ s, s ≠ n ∧ st.usesPreKey X s k q) x]
      refine congrArg (fun F => D.accepts (withFlags _ F) x) (funext fun i => ?_)
      fin_cases i <;> rfl
    simp only [detachedViews, Law.ex_bind, Law.ex_map, detached, quiet, Law.ex_const]
  -- So it fires in the planted game only in proportion to the share of the challenge.
  have each (n : Fin S) (seed ζ xs) := ((never n seed ζ xs ▸ blind_detectorRule ▸
    message_is_hidden X n detectorRule real seed ζ xs hL hS hD).mono
    (guess_le_uniform_share X n evenRule real seed ζ xs hD hL hS small (d := d) fun G within xs => by
      obtain ⟨G', within', same⟩ := exists_widened (I := L.queries)
        ⟨rfl, fun k => le_trans (by decide) (hashGates_le_cost hL k), ⟨(0 : Fin 1088)⟩⟩ within ![1, 0]
        (by decide)
      simp only [plantedViews, uniformKeyViews, views, flaggedBy_evenRule]
      exact slots (fun O F => G.accepts (withFlags O (F ∘ ![1, 0]))) ⟨G', within', same⟩
        n seed ζ xs)).le_of_zero
  have sum := Finset.sum_le_sum (s := .univ) fun n _ =>
    (setting L S).ex_mono fun s => each n s.1 s.2.1 s.2.2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (sum.trans ?_)
  · refine Eq.trans ?_ (ex_setting_newMessage n fun seed ζ xs =>
      (plantedViews X n detectorRule real seed ζ xs).ex fun u => D.accepts u.1 u.2).symm
    simp only [plantedViews, views, flaggedBy_detectorRule]
    rfl
  clear sum each
  have redraw (n : Fin S) := ex_setting_newMessage n fun seed ζ xs =>
    share r D (uniformKeyViews X n evenRule real seed ζ xs) (xs n ∘ inl)
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, redraw, Finset.sum_add_distrib, ← Finset.mul_sum]
  have slips := Finset.sum_le_sum (s := .univ) fun (n : Fin S) _ =>
    (ex_setting (L := L) _).trans_le (ex_slip n hS)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at slips ⊢
  have u0 : 0 ≤ unitWeight L.params.κ / 2 ^ L.params.m := div_nonneg (unitWeight_nonneg _) (by positivity)
  have : (S : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hS
  have spread : 0 ≤ S * d ^ 2 := by positivity
  have total := mul_nonneg u0 (totalLoad_nonneg hD L.params.κ)
  have work := guess_le_chainWork hD
  generalize unitWeight L.params.κ / 2 ^ L.params.m = u at *
  generalize r.chainWork L.params.κ / 2 ^ L.params.m = w at *
  linarith [mul_le_mul_of_nonneg_left (sum_uniform_shares X hS real hD) u0,
    mul_le_mul_of_nonneg_left work spread, mul_nonneg spread total,
    mul_le_mul_of_nonneg_right this total]

end ShannonKEM.KEM
