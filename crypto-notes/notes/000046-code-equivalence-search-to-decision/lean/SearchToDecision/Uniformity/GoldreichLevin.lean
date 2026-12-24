import SearchToDecision.Uniformity.Isolation
import SearchToDecision.Circuits.Threshold
import SearchToDecision.Circuits.Tests
import SearchToDecision.Labels.Guessing

/-!
# The algorithm of Goldreich and Levin

A randomized circuit outputs any given heavy frequency `b` with noticeable probability. It draws vectors `H` that, with luck,
isolate `b`, and a vector `x` that, with luck, has `b · x = 1`. Then `b · z = 0` exactly when hardly any weight is orthogonal to
`H` but not to `z`, and testing this for `z = e - c x` reveals the coordinate `b · e`.
-/

noncomputable section
namespace SearchToDecision
open Complexity
open Fintype (card)

variable {F V α σ τ : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Paired F V] [Fintype V]

/-- The weight that is orthogonal to `H` but not to `z`. -/
def weightOff (f : V → ℝ) (H : τ → V) (z : V) : ℝ := weightWhere f fun b => Orthogonal H b ∧ ¬pair b z = 0

/-- Reads off each coordinate from the tests of its possible values. -/
def readCoordinates (wrong : σ × F → Bool) (i : σ) : F := ∑ c, if wrong (i, c) then 0 else c

/-- If both draws are lucky and all the tests are right, the coordinates of `b` are read correctly. -/
theorem Isolates.readCoordinates_eq {f : V → ℝ} {κ : ℝ} {b x : V} {H : τ → V} (isolates : Isolates f (κ / 2) b H)
    (heavy : κ ≤ fourierWeight f b) (one : pair b x = 1) (e : σ → V) (wrong : σ × F → Bool)
    (right : ∀ z : σ × F, (weightOff f H (e z.1 - z.2 • x) / 2 ≤ 3 * κ / 8 - κ / 8 → wrong z = false) ∧
      (3 * κ / 8 + κ / 8 ≤ weightOff f H (e z.1 - z.2 • x) / 2 → wrong z = true)) :
    readCoordinates wrong = fun i => pair b (e i) := by
  have value (i c) : pair b (e i - c • x) = 0 ↔ pair b (e i) = c := by simp [one, sub_eq_zero]
  funext i
  rw [readCoordinates, Fintype.sum_eq_single (pair b (e i))]
  · have small : weightOff f H (e i - pair b (e i) • x) < κ / 2 := by
      refine lt_of_le_of_lt (weightWhere_mono f fun b' h => ⟨fun multiple => h.2 ?_, h.1⟩) isolates.2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 multiple
      rw [LinearMap.map_smul₂, (value i _).2 rfl, smul_zero]
    exact ite_eq_right (Bool.ne_true_of_eq_false ((right (i, pair b (e i))).1 (by linarith only [small])))
  · intro c ne
    have large : fourierWeight f b ≤ weightOff f H (e i - c • x) :=
      fourierWeight_le_weightWhere f ⟨isolates.1, mt (value i c).1 ne.symm⟩
    exact ite_eq_left ((right (i, c)).2 (by linarith only [heavy, large]))

variable [Bits F] [Bits α] {M : Machine F} {Φ : α → V → ℝ} {s : ℝ}

theorem Machine.Estimates.orthogonalWeight [Fintype τ] {H : α → τ → V}
    (hΦ : ∀ x (c : τ → F), M.Estimates (fun a => Φ a (x + ∑ l, c l • H a l)) s) :
    M.Estimates (fun a => weightWhere (Φ a) (Orthogonal (H a))) (s + s + 1) := by
  classical
  refine (Estimates.ex (unif (τ → F)) fun c => .ex (unif V) fun x => (hΦ x 0).mul (hΦ x c)).congr fun a => ?_
  simp [weightWhere_orthogonal]

theorem Machine.Estimates.weightOff [Fintype τ] (hΦ : ∀ x, M.Estimates (fun a => Φ a x) s) (H : τ → V) (z : V) :
    M.Estimates (fun a => weightOff (Φ a) H z / 2) (s + s + 1 + 1) := by
  refine ((Estimates.orthogonalWeight (Φ := Φ) (H := fun _ => H) fun _ _ => hΦ _).half_sub
    (.orthogonalWeight (Φ := Φ) (H := fun _ (l : Option τ) => l.elim z H) fun _ _ => hΦ _)).congr fun a => ?_
  have both (b : V) : Orthogonal (fun l : Option τ => l.elim z H) b ↔ Orthogonal H b ∧ pair b z = 0 :=
    Option.forall.trans and_comm
  rw [weightWhere_congr _ both, weightWhere_split (Φ a) (Orthogonal H) (pair · z = 0), add_sub_cancel_left]
  rfl

/-- **Goldreich–Levin.** If a circuit estimates each value of `Φ`, then another outputs the coordinates `b · e i` of any given
frequency `b ≠ 0` of weight `κ` with probability `κ / 16q²`. -/
theorem Machine.Estimates.goldreich_levin [Fintype σ] [M.Fits σ] [M.Fits F] (hΦ : ∀ x, M.Estimates (fun a => Φ a x) s)
    (hs : 1 ≤ s) (e : σ → V) {κ : ℝ} (pos : 0 < κ) (small : κ ≤ 1) :
    ∃ out : α → Law (σ → F), M.Samples out (300 * card (σ × F) ^ 2 / (κ / 8) ^ 2 * (4 * s) + 1) ∧
      ∀ a b, b ≠ 0 → κ ≤ fourierWeight (Φ a) b → κ / (16 * card F ^ 2) ≤ (out a).pr (· = fun i => pair b (e i)) := by
  -- The circuit draws `ν + 1` vectors, which is just enough.
  obtain ⟨ν, enough, not_too_many⟩ := exists_nat_pow_near_of_lt_one (x := κ / 2 / 2) (y := 1 / card F) (by positivity)
    (by linarith) (by positivity) ((div_lt_one (by positivity)).2 (Nat.one_lt_cast.2 Fintype.one_lt_card))
  choose test samples right using fun (H : Fin (ν + 1) → V) (x : V) => Estimates.compare_all (δ := κ / 8)
    (fun z : σ × F => (Estimates.weightOff hΦ H (e z.1 - z.2 • x)).mono (t := 4 * s) (by linarith)) (by linarith)
    (fun _ => 3 * κ / 8) (by linarith) (by linarith)
  have bits : M.Poly (fun x : α × (σ × F → Bool) => x.2) 0 := Poly.id.snd
  have reading := Poly.pi fun i => Poly.sum fun c : F => (bits.apply (i, c)).isTrue.ite (.const 0) (.const c)
  refine ⟨_, .mix (unif _) fun H => .mix (unif _) fun x => (samples H x).map (fun _ => readCoordinates) reading.computes,
    fun a b nonzero heavy => ?_⟩
  have lucky := le_pr_isolates (τ := Fin (ν + 1)) (Φ a) (fun x => (hΦ x).abs_le a) nonzero (ε := κ / 2)
  rw [Fintype.card_fin] at lucky
  simp only [Law.pr_bind, Law.pr_map]
  calc κ / (16 * card F ^ 2)
      = κ / 2 / 2 * (1 / card F) / 2 * (1 / card F * (1 / 2)) := by ring
    _ ≤ ℙ[H : Fin (ν + 1) → V, Isolates (Φ a) (κ / 2) b H] * (ℙ[x : V, pair b x = 1] * (1 / 2)) := by
        grw [pr_pair_eq nonzero, ← lucky enough.le, not_too_many, pow_succ]
    _ ≤ _ := pr_mul_le_ex_of_le _ (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) fun H isolates =>
        pr_mul_le_ex_of_le _ (fun _ => Law.pr_nonneg _ _) fun x one =>
          (right H x a).trans (Law.pr_mono _ (isolates.readCoordinates_eq heavy one e))

end SearchToDecision
