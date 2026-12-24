import LogDepthKeys.Puzzle.Backwards
import LogDepthKeys.Security.Hidden

/-!
# The puzzle is a one-way permutation (Remark 9.4)

The puzzle of the universal function hides its secret, for the same reason as the protocol. An inverter would find the
secret, and can tell when it has succeeded.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

/-- An inverter gives a predictor: use the preimage if it is right, and otherwise guess the better constant. -/
theorem exists_predictor {ℓ v d e : ℕ} {F E : Str ℓ → Str ℓ} {secret : Str ℓ → F2} (injective : Function.Injective F)
    (hℓ : Fintype.card (Fin ℓ) ≤ 2 ^ v) (hF : ∀ i, HasDepth (coords _) d (F · i))
    (hsecret : HasDepth (coords _) d secret) (hE : ∀ i, HasDepth (coords _) e (E · i)) :
    ∃ G, HasDepth (coords _) (e + d + 1 + v + 1) G ∧
      ((unif (Str ℓ)).pr fun x => F (E (F x)) = F x) ≤ 2 * advantage (law fun x => (F x, secret x)) G := by
  let G (b : F2) (y : Str ℓ) := if F (E y) = y then secret (E y) else b
  have test : HasDepth (coords _) (e + d + 1 + v) fun y => if F (E y) = y then 1 else 0 :=
    (HasDepth.prod (s := .univ) hℓ fun i _ => .gate (· + · + 1) ((hF i).apply hE) (.coord i)).congr
      fun y => (F2.prod_add_add_one ..).symm
  have shallow (b : F2) : HasDepth (coords _) (e + d + 1 + v + 1) (G b) :=
    (HasDepth.gate (fun ok s => if ok = 1 then s else b) test ((hsecret.apply hE).mono (by omega))).congr (by simp [G])
  have total :
      ((unif (Str ℓ)).pr fun x => G 0 (F x) = secret x) + ((unif (Str ℓ)).pr fun x => G 1 (F x) = secret x) =
        ((unif (Str ℓ)).pr fun x => F (E (F x)) = F x) + (unif (Str ℓ)).ex fun _ => 1 := by
    rw [Law.pr_eq, Law.pr_eq, Law.pr_eq, ← Law.ex_add, ← Law.ex_add]
    refine Law.ex_congr _ fun x => ?_
    by_cases h : F (E (F x)) = F x
    · simp [G, injective h]
    · rcases F2.eq_zero_or_one (secret x) with s | s <;> simp [G, h, s]
  rw [Law.ex_const] at total
  by_contra! worse
  have zero := worse _ (shallow 0)
  have one := worse _ (shallow 1)
  simp only [advantage, pr_law] at zero one
  linarith

/-- A shallow permutation with a shallow hard-core bit is one-way. -/
theorem HiddenFromNC1.oneWay {ℓ : ℕ → ℕ} {F : ∀ n, Str (ℓ n) → Str (ℓ n)} {secret : ∀ n, Str (ℓ n) → F2} {I : Set ℕ}
    (hidden : HiddenFromNC1 (fun n => law fun x => (F n x, secret n x)) I) (injective : ∀ n, Function.Injective (F n))
    {C : ℕ} (shallow : ∀ᶠ n : ℕ in atTop,
      HasCircuit (secret n) (n ^ C) (logb 2 n) ∧ ∀ i, HasCircuit (F n · i) (n ^ C) (logb 2 n + 1)) :
    OneWayAgainstNC1 F I := by
  intro K
  filter_upwards [hidden (K + 2 * C + 4), shallow, eventually_ge_atTop 2] with n hidden ⟨hsecret, hF⟩ hn mem E hE
  obtain ⟨G, depth, predicts⟩ := exists_predictor (injective n) (hsecret.card_le.trans (pow_le_two_pow_natLog hn C))
    (fun i => (hF i).hasDepth) (hsecret.mono le_rfl (by linarith)).hasDepth fun i => hasCircuitOfDepth_iff.1 (hE i)
  have fails := hidden mem G <| hasCircuitOfDepth_iff.2 <| depth.mono <| Nat.le_floor <| by
    have floor := natLog_two_le_logb n
    have one : 1 ≤ logb 2 n := (Nat.one_le_cast.2 (Nat.log_pos one_lt_two hn)).trans floor
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ K * logb 2 n), Nat.floor_le (by positivity : 0 ≤ logb 2 n + 1),
      mul_le_mul_of_nonneg_left floor C.cast_nonneg]
  have two : (2 : ℝ) ≤ n ^ (2 * C + 4) := by exact_mod_cast hn.trans (Nat.le_self_pow (by omega) n)
  calc _ < 2 * (1 / (n : ℝ) ^ (K + 2 * C + 4)) := by linarith
    _ = 2 / n ^ (2 * C + 4) * (1 / n ^ K) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 two)

/-- Every short chain of decoders gives a puzzle. -/
theorem puzzleReduction_of_chains (chains : ShortChains) : PuzzleReduction := by
  obtain ⟨c, hc, C, chains⟩ := chains 0.005 (by norm_num)
  have room : ∀ᶠ u : ℕ in atTop, (u : ℝ) ^ (0.005 : ℝ) + 1 ≤ (u : ℝ) ^ (0.01 : ℝ) := by growth
  refine ⟨c, hc, C + 5, ?_⟩
  filter_upwards [chains, room, eventually_ge_atTop 1] with u chains room hu ℓ f circuit
  obtain ⟨r, few, chain⟩ := chains ℓ f circuit 1 (Nat.one_le_pow _ _ hu) (Fin 1) Nat.one_le_two_pow
  obtain ⟨P, links, length, shallow, backwards⟩ := chain.exists_chain (.refl _)
  obtain ⟨E, solver, solves⟩ := shallow.exists_solver 0
  have hu' : (1 : ℝ) ≤ u := Nat.one_le_cast.2 hu
  replace links : P.links ≤ (u : ℝ) ^ (0.01 : ℝ) := by rw [links]; push_cast; linarith
  have size : P.length + (P.length + 1) * 2 ^ (1 + u) ≤ 2 ^ ((C + 5) * u) := by
    have hr : r ≤ u := Nat.cast_le.1 (few.trans (rpow_le_self_of_one_le hu' (by norm_num)))
    have short : P.length ≤ 2 ^ u * 2 ^ (C * u) :=
      length.trans (Nat.mul_le_mul_right _ (hr.trans_lt Nat.lt_two_pow_self))
    have : 0 < 2 ^ u * 2 ^ (C * u) := by positivity
    calc _ ≤ 2 * (2 ^ u * 2 ^ (C * u)) * 2 ^ (1 + u) + 2 * (2 ^ u * 2 ^ (C * u)) * 2 ^ (1 + u) :=
          Nat.add_le_add (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
            (Nat.mul_le_mul_right _ (by omega))
      _ = 2 ^ (C * u + 2 * u + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [add_mul]; omega)
  have small {k g} (h : HasDepth (coords (Fin P.length)) k g) (hk : k ≤ 1 + u) : HasCircuit g (2 ^ ((C + 5) * u)) k :=
    h.hasCircuit.mono (le_trans (Nat.add_le_add (Fintype.card_fin _).le
      ((Nat.pow_le_pow_right two_pos hk).trans (Nat.le_mul_of_pos_left _ P.length.succ_pos))) size) le_rfl
  refine ⟨P, ⟨links, small (shallow.hasDepth_secret 0) (by omega), fun i => ?_⟩, backwards.disguises,
    E, solver.mono size ?_, solves⟩
  · exact_mod_cast small (shallow.hasDepth_publish i) (by omega)
  · calc _ ≤ (u : ℝ) ^ (0.01 : ℝ) * (u + u) := by push_cast; gcongr
      _ = 2 * (u : ℝ) ^ (1 + 0.01 : ℝ) := by rw [rpow_one_add' u.cast_nonneg (by norm_num)]; ring
      _ ≤ _ := mul_le_mul (by exact_mod_cast (by omega : 2 ≤ C + 5)) (by norm_num) (by positivity) (by positivity)

/-- **Remark 9.4.** The puzzle for the size `n` is that of the universal function for `u = ⌊log n⌋`. -/
theorem PuzzleReduction.puzzle (reduction : PuzzleReduction) : Puzzle := by
  obtain ⟨c, hc, C, puzzles⟩ := reduction
  have each : ∀ᶠ n : ℕ in atTop, ∃ P : Chain 1,
      (P.links ≤ logb 2 n ^ (0.01 : ℝ) ∧ HasCircuit (P.secret · 0) (n ^ C) (logb 2 n) ∧
        ∀ i, HasCircuit (P.publish · i) (n ^ C) (logb 2 n + 1)) ∧
      (∃ (m : ℕ) (f : Str m → F2), IsUniversal c (Nat.log 2 n) f ∧ Disguises P.puzzle f (1 / 2 ^ Nat.log 2 n ^ 2)) ∧
      ∃ E, HasCircuit E (n ^ C) (C * logb 2 n ^ (1.01 : ℝ)) ∧ ∀ x, E (P.publish x) = P.secret x 0 := by
    have log := Nat.tendsto_log_atTop one_lt_two
    filter_upwards [log.eventually puzzles, log.eventually (exists_universal hc), eventually_ge_atTop 1]
      with n puzzles ⟨m, f, circuit, universal⟩ hn
    obtain ⟨P, ⟨links, secret, publish⟩, disguises, E, solver, solves⟩ := puzzles m f circuit
    have floor := natLog_two_le_logb n
    have size := two_pow_natLog_le_pow hn C
    exact ⟨P, ⟨links.trans (by gcongr), secret.mono size floor, fun i => (publish i).mono size (by linarith)⟩,
      ⟨m, f, universal, disguises.imp fun _ h z => (h z).mono (by positivity)⟩, E, solver.mono size (by gcongr), solves⟩
  obtain ⟨P, hP⟩ := each.choice
  have injective (n) := (P n).publish_injective
  refine ⟨P, fun n => Finite.injective_iff_bijective.1 (injective n), ⟨C, hP.mono fun _ h => h.1⟩, fun separation => ?_,
    ⟨C, hP.mono fun _ h => h.2.2⟩⟩
  obtain ⟨I, infinite, hidden⟩ := DisguisesAll.hidden (hP.mono fun _ h => h.2.1) hc separation
  exact ⟨I, infinite, hidden, hidden.oneWay injective (hP.mono fun _ h => h.1.2)⟩

end LogDepthKeys
