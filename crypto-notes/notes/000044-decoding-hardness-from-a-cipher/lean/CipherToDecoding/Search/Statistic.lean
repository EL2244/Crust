import CipherToDecoding.Search.Trial
import CipherToDecoding.Search.Estimate
import CipherToDecoding.Search.View
import CipherToDecoding.Cipher.Circuits

/-!
# The statistic is the mean of a small random circuit

We now start from a distinguisher for the cipher, and check that a trial can be carried out from the public matrices,
some known pairs and three guesses: `κ₀` for the final key near the position 0, `c` for the last round key above `j`,
and `κ` for the final key near `j` and `p`.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Function Matrix

variable {E : Cipher} {q S N : ℕ}

/-! ## Circuits for changing a ciphertext under a guess -/

theorem hasCirc_undo : HasCirc (fun x : Block E.n × Block E.n => undo x.1 x.2) (2 * E.n ^ 3) := by
  refine ((hasCirc_chiInv.comp ((IsProj.id.snd.hasCirc (s := 0)).add (IsProj.id.fst.hasCirc (s := 0)))).congr
    fun x : Block E.n × Block E.n => ?_).mono ?_
  · rw [← chiInv_chi E.odd (undo x.1 x.2), ← add_add_cancel_right (chi _) x.1, chi_undo]
  · have := E.three_le
    rw [len_block]
    nlinarith [Nat.mul_le_mul_left (E.n * E.n) this]

/-- Undo the last step, apply an affine map, and redo the last step. -/
theorem hasCirc_redo {A : Block E.n × Block E.n → Block E.n} (affine : IsAffine A) :
    HasCirc (fun x : Block E.n × Block E.n × Block E.n => chi (A (x.1, undo x.2.1 x.2.2)) + x.2.1) (4 * E.n ^ 3) := by
  refine ((hasCirc_chi.comp (affine.hasCirc.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
    (hasCirc_undo.comp_proj IsProj.id.snd)))).add (IsProj.id.snd.fst.hasCirc (s := 0))).mono ?_
  have := E.three_le
  simp only [len_prod, len_block]
  nlinarith [Nat.mul_le_mul_left (E.n * E.n) this]

theorem Site.hasCirc_convert (σ : Site E) (X : Square E) (b : F2) :
    HasCirc (fun x : Block E.n × Block E.n × Block E.n => σ.convert x.1 x.2.1 X b x.2.2) (4 * E.n ^ 3) :=
  hasCirc_redo (A := fun x => x.2 + σ.shift x.1 X b x.2) <| IsAffine.id.snd.add <|
    ((IsAffine.of_additive (mulVec_add (σ.mix X))).comp (IsAffine.id.snd.add IsAffine.id.fst)).add (.const _)

theorem hasCirc_mul_last (A : Square E) :
    HasCirc (fun M : Fin E.rounds → Square E => update M E.last (A * M E.last)) (E.n ^ 3) := by
  have product : HasCirc (fun M : Square E => A * M) _ :=
    HasCirc.pi_const (f := fun (M : Square E) a b => ∑ x, A a x * M x b) fun a => .pi_const fun b =>
      .sum _ fun x _ => IsProj.hasCirc (s := 0) <| .const_mul _ <|
        (IsProj.apply (δ := fun _ => F2) b).comp (IsProj.apply (δ := fun _ => ZMod E.n → F2) x)
  exact ((IsProj.id.fst.update E.last IsProj.id.snd).comp_circ ((IsProj.id.hasCirc (s := 0)).prodMk
    (product.comp_proj (IsProj.apply (δ := fun _ => Square E) E.last)))).mono (by simp [pow_succ, mul_assoc])

open Classical in
theorem isMean_shows (T : Finset (ZMod E.n)) (v : Block E.n) :
    IsMean (fun u => if Shows T v u then 1 else 0) (E.n + 1) := by
  have equal : ∀ x y : F2, x = y ↔ x + y + 1 = 1 := by decide
  have product := HasCirc.prod_unary T (fun a b => b + v a + 1) fun a _ =>
    (IsProj.apply (δ := fun _ => F2) a).hasCirc (s := 0)
  exact .indicator <| (product.congr fun u =>
    F2.prod_eq_ite (c := Shows T v u) T _ <| forall₂_congr fun a _ => equal (u a) (v a)).mono
      (by simpa using card_positions_le T)

/-! ## The predictor of a distinguisher -/

/-- A random circuit of size `S` that is given the matrices and `q` pairs, and outputs a sign. -/
structure Distinguisher (E : Cipher) (q S : ℕ) where
  verdict : E.View q → ℝ
  isMean : IsMean verdict S

/-- The guesses `κ₀`, `c` and `κ`, and the public matrices. -/
abbrev Guesses (E : Cipher) : Type := (Block E.n × Block E.n × Block E.n) × (Fin E.rounds → Square E)

/-- The size of two trials, if `N` bounds the block length and the distinguisher. -/
def statisticSize (N : ℕ) : ℕ := 2 * (N + (4 * N + 13) * N ^ 3) + 1

namespace Distinguisher
variable (D : Distinguisher E q S) (ω : E.Instance)

/-- The mean verdict on known pairs of the instance `ω`, minus that on uniform pairs. -/
def advantage : ℝ :=
  ((unif _).ex fun P => D.verdict (view ω P)) - (unif _).ex fun pairs => D.verdict (E.entries ω.2, pairs)

variable [NeZero q]

/-- The predictor that the hybrid argument makes of `D`, for the matrices `M`. -/
abbrev hybrid (M : Fin E.rounds → Square E) : Predictor (Block E.n) q :=
  .hybrid (fun pairs => D.verdict (M, pairs)) fun _ => D.isMean.abs_le_one _

/-- The instance `ω` without its last matrix, and the predictor for the bit `j`. -/
def target (j : ZMod E.n) (κ₀ : Block E.n) : Target E q where
  G := E.beforeLast ω
  bijective := E.beforeLast_bijective ω
  k := E.finalKey ω.1
  k' := E.roundKey E.last.succ ω.1
  predictor A := (D.hybrid (update (E.entries ω.2) E.last A)).redrawn j.val κ₀

/-- The target does not depend on the last matrix. -/
theorem target_update (K : Block E.n) (L : E.Matrices) (A : GL (ZMod E.n) F2) :
    D.target (K, update L E.last A) = D.target (K, L) := by
  have before : E.beforeLast (K, update L E.last A) = E.beforeLast (K, L) :=
    funext fun P => congrArg sboxes (E.state_congr K P fun j hj => update_of_ne (Fin.ne_of_lt hj) _ _)
  have others (M) : update (E.entries (update L E.last A)) E.last M = update (E.entries L) E.last M :=
    funext fun i => by by_cases h : i = E.last <;> simp [h, Cipher.entries]
  funext j κ₀
  simp only [target, before, others]

theorem target_rounds (j : ZMod E.n) (κ₀ : Block E.n) :
    (D.target ω j κ₀).rounds (ω.2 E.last) = fun P => E.state ω P E.rounds := by
  funext P
  have step := E.state_succ ω P E.last
  rw [show E.last.val + 1 = E.rounds from Nat.sub_add_cancel E.rounds_pos] at step
  exact step.symm

theorem target_k (j : ZMod E.n) (κ₀ : Block E.n) : (D.target ω j κ₀).k = E.finalKey ω.1 := rfl

theorem target_predictor (j : ZMod E.n) (κ₀ : Block E.n) (A : Square E) :
    (D.target ω j κ₀).predictor A = (D.hybrid (update (E.entries ω.2) E.last A)).redrawn j.val κ₀ := rfl

/-- The correlation of the predictor with the bit `u j`, on known pairs of the instance `ω`. -/
def correlation (j : ZMod E.n) (κ₀ : Block E.n) : ℝ := (D.target ω j κ₀).ideal j (ω.2 E.last) 0

/-- **An advantage gives a correlation** with some bit before the last step, if `κ₀` is right near the position 0. -/
theorem exists_correlation {κ₀ : Block E.n} {ℓ : ℕ} (keys : AgreeOn κ₀ (E.finalKey ω.1) 0 (-2) (0 + 2 * ℓ))
    (fits : 2 * ℓ ≤ E.n) : ∃ j, D.advantage ω / q / E.n - 8 / 2 ^ ℓ ≤ D.correlation ω j κ₀ := by
  obtain ⟨j, h⟩ := (D.hybrid (E.entries ω.2)).exists_correlation (E.state_bijective ω E.rounds) keys fits
  have matrices : update (E.entries ω.2) E.last (ω.2 E.last).val = E.entries ω.2 := update_eq_self _ _
  rw [Predictor.hybrid_advantage] at h
  refine ⟨j, ?_⟩
  rw [advantage, correlation, Target.ideal, target_predictor, matrices, target_rounds, target_k]
  simpa only [view, Cipher.encrypt, zero_add] using h

theorem isMean_predictor (j : ℕ) :
    IsMean (fun x : Block E.n × (Fin E.rounds → Square E) × E.Pairs q × Block E.n × Block E.n =>
      ((D.hybrid x.2.1).redrawn j x.1).score x.2.2.1 x.2.2.2) (S + 4 * E.n ^ 3) := by
  have hybrid : IsMean (fun x : ((Fin E.rounds → Square E) × E.Pairs q × Block E.n) × Block E.n =>
      (D.hybrid x.1.1).score x.1.2.1 (x.1.2.2, x.2)) S :=
    .ex _ fun i => .ex _ fun U => D.isMean.comp (T := 0) (IsProj.hasCirc (by fun_prop))
  refine .ex _ fun r => ?_
  have redo := (hasCirc_redo (A := fun x => redraw j r x.2) (IsProj.isAffine (by unfold redraw; fun_prop))).comp_proj
    (f := fun x : Block E.n × (Fin E.rounds → Square E) × E.Pairs q × Block E.n × Block E.n => (x.1, x.1, x.2.2.2.2))
    (by fun_prop)
  exact (hybrid.comp (((IsProj.id.snd.fst.prodMk (IsProj.id.snd.snd.fst.prodMk IsProj.id.snd.snd.snd.fst)).hasCirc
    (s := 0)).prodMk redo)).mono (by omega)

/-! ## Carrying out the trials -/

variable (σ : Site E) (X : Square E) (b : F2) (T : Finset (ZMod E.n)) (v : Block E.n)

open Classical in
/-- The score of a trial on `q + 1` pairs, of which the first is the test pair. -/
def trialScore (x : Guesses E × E.Pairs (q + 1)) : ℝ :=
  (if Shows T v (undo x.1.1.2.2 (x.2 0).2) then 1 else 0) * (unif F2).ex fun β => bitSign β *
    ((D.hybrid (update x.1.2 E.last ((σ.mixer X).val * x.1.2 E.last))).redrawn σ.j.val x.1.1.1).score
      (fun i => ((x.2 i.succ).1, σ.convert x.1.1.2.1 x.1.1.2.2 X (b + 0) (x.2 i.succ).2))
      ((x.2 0).1, σ.convert x.1.1.2.1 x.1.1.2.2 X (b + β) (x.2 0).2)

theorem ex_trialScore (κ₀ c κ : Block E.n) :
    ((unif _).ex fun P => D.trialScore σ X b T v (((κ₀, c, κ), E.entries ω.2), (view ω P).2)) =
      (D.target ω σ.j κ₀).trial σ c κ (ω.2 E.last) X b T v := by
  rw [Target.trial, Predictor.correlation_eq_ex, target_predictor, target_rounds, target_k]
  exact Law.ex_congr _ fun P => rfl

theorem isMean_trialScore : IsMean (D.trialScore σ X b T v) (S + (4 * q + 13) * E.n ^ 3) := by
  have pair (i : Fin (q + 1)) (β : F2) : HasCirc (fun x : Guesses E × E.Pairs (q + 1) =>
      ((x.2 i).1, σ.convert x.1.1.2.1 x.1.1.2.2 X (b + β) (x.2 i).2)) (0 + 4 * E.n ^ 3) :=
    .prodMk (IsProj.hasCirc (by fun_prop)) ((σ.hasCirc_convert X (b + β)).comp_proj
      (f := fun x : Guesses E × E.Pairs (q + 1) => (x.1.1.2.1, x.1.1.2.2, (x.2 i).2)) (by fun_prop))
  have selected := (isMean_shows T v).comp (hasCirc_undo.comp_proj
    (f := fun x : Guesses E × E.Pairs (q + 1) => (x.1.1.2.2, (x.2 0).2)) (by fun_prop))
  have score (β : F2) := (IsMean.const (S := 0) (abs_bitSign β).le).mul <| (D.isMean_predictor σ.j.val).comp <|
    (IsProj.id.fst.fst.fst.hasCirc (s := 0)).prodMk <|
      ((hasCirc_mul_last (σ.mixer X).val).comp_proj IsProj.id.fst.snd).prodMk <|
        (HasCirc.pi_const fun i : Fin q => pair i.succ 0).prodMk (pair 0 β)
  refine (selected.mul (.ex (unif F2) score)).mono ?_
  have := E.three_le
  rw [Fintype.card_fin]
  linarith [Nat.le_self_pow (n := 3) (by omega) E.n]

/-- The product of two trials on different pairs, with the same mixing. -/
def statisticScore (d : ℕ) (x : Guesses E × (Fin 2 → E.Pairs (q + 1))) : ℝ := (unif (Square E × F2)).ex fun θ =>
  D.trialScore σ θ.1 θ.2 ∅ 0 (x.1, x.2 0) * D.trialScore σ θ.1 θ.2 σ.scrambled (σ.pattern d) (x.1, x.2 1)

/-- On known pairs, the mean of this score is the statistic. -/
theorem ex_statisticScore (d : ℕ) (κ₀ c κ : Block E.n) :
    ((unif (Fin 2 → Fin (q + 1) → Block E.n)).ex fun P =>
      D.statisticScore σ d (((κ₀, c, κ), E.entries ω.2), fun i => (view ω (P i)).2)) =
      (D.target ω σ.j κ₀).statistic σ c κ (ω.2 E.last) d := by
  have independent (f g : (Fin (q + 1) → Block E.n) → ℝ) :
      ((unif (Fin 2 → _)).ex fun P => f (P 0) * g (P 1)) = (unif _).ex f * (unif _).ex g := by
    simpa [Fin.prod_univ_two] using ex_unif_prod fun i : Fin 2 => if i = 0 then f else g
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun θ => ?_)
  rw [← ex_trialScore, ← ex_trialScore, ← independent]

/-- The score is the mean output of a small random circuit. -/
theorem isMean_statisticScore (hn : E.n ≤ N) (hq : q ≤ N) (hS : S ≤ N) (d : ℕ) :
    IsMean (D.statisticScore σ d) (statisticSize N) := by
  have trial (X b T v) (i : Fin 2) : IsMean (fun x : Guesses E × (Fin 2 → E.Pairs (q + 1)) =>
      D.trialScore σ X b T v (x.1, x.2 i)) (N + (4 * N + 13) * N ^ 3) :=
    ((D.isMean_trialScore σ X b T v).mono (T := N + (4 * N + 13) * N ^ 3) (by gcongr)).comp (T := 0)
      (IsProj.id.fst.prodMk ((IsProj.apply i).comp IsProj.id.snd)).hasCirc
  exact .ex _ fun θ => ((trial _ _ _ _ 0).mul (trial _ _ _ _ 1)).mono (by rw [statisticSize]; omega)

end Distinguisher

end CipherToDecoding.Search
