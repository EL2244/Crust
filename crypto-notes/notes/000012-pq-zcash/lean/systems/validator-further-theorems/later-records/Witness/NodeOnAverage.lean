import NodeStrings.LateClaim.SideReadings
import NodeStrings.NodeTheorem
/-! The node's readings in bits, with the prices of pairs and the gaps taken on average over the coins of the loads. -/
open Classical Finset
namespace ByteValidator.Witness
variable {W : Warden} {n : Node} {ι : List ByteArray → W.Files} {δ U L T N : ℕ} (Z : Pg 0 (Σ h : Str, (Fin U → Str) → Pg U (Life U (fun m => W.hm (ι (ghost m).fl) = h) L [])))
theorem mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) : mean (fun x => f x + g x) = mean f + mean g := (congrArg (· / _) sum_add_distrib).trans (add_div ..)
theorem ten {T : ℝ} {a : ℕ} {y : ℝ} (y0 : 0 ≤ y) (t : T ^ 10 ≤ 2 ^ a) (h : (2 : ℝ) ^ a ≤ y ^ 10) : T ≤ y := le_of_pow_le_pow_left₀ (by norm_num) y0 (t.trans h)
set_option exponentiation.threshold 1300 in
theorem node_broken_mean (b : Bounds W) (l : Late W n ι δ) (t : (T : ℝ) ^ 10 ≤ 2 ^ 1202) (hN : 2 ^ 140 ≤ N) :
    let X := fun ρ => (lives (n := n) (δ := δ) Z T N ρ).again
    (mean fun ρ => (X ρ).short 0) ≤ T / 2 ^ 127 →
    (mean fun ρ => (X ρ).wide 0 false) ≤ T * (1 + mean fun ρ => (X ρ).reruns 0 false) / (0.7071 * 2 ^ 240) →
    (mean fun ρ => (lives (n := n) (δ := δ) Z T N ρ).pr 0 Play.Broken) ≤ L / 2 ^ 109 + 1 / 2 := fun s w => by
  have n0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine (l U L T N Z fun c bs N _ _ => ∀ ch ∈ parse c bs, N.Fits ∧ (ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch)).1.trans (add_le_add le_rfl ?_)
  have r := mean_le (Ω := Fin L → Coin) (x := T / 4) (f := fun ρ => (lives (n := n) (δ := δ) Z T N ρ).again.reruns 0 false) fun ρ => (b U (lives (n := n) (δ := δ) Z T N ρ).again n0).1.1
  refine (mono fun ρ => (b U (lives (n := n) (δ := δ) Z T N ρ).again n0).1.2.1).trans ?_
  rw [add, add]
  have c := mean_le (Ω := Fin L → Coin) (f := fun _ => (T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + T / (4 * N) : ℝ)) fun _ => le_rfl
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have y : (T : ℝ) ≤ 1.1487 * 2 ^ 120 := ten (by positivity) t (by norm_num)
  have N0 : (2 : ℝ) ^ 140 ≤ N := by exact_mod_cast hN
  have q : (T : ℝ) / (4 * N) ≤ 1.1487 * 2 ^ 120 / (4 * 2 ^ 140) := by gcongr
  have w' : T * (1 + mean fun ρ => (lives (n := n) (δ := δ) Z T N ρ).again.reruns 0 false) / (0.7071 * 2 ^ 240) ≤
      1.1487 * 2 ^ 120 * (1 + 1.1487 * 2 ^ 120 / 4) / (0.7071 * 2 ^ 240) := by
    have : (mean fun ρ => (lives (n := n) (δ := δ) Z T N ρ).again.reruns 0 false) ≤ 1.1487 * 2 ^ 120 / 4 := r.trans (by show (T : ℝ) / 4 ≤ _; linarith)
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (by linarith) T0).trans (mul_le_mul_of_nonneg_right y (by positivity))) (by positivity)
  have e : (32 * (T + 1) ^ 2 / 2 ^ 256 : ℝ) ≤ 32 * (1.1487 * 2 ^ 120 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have f : (T / 2 ^ 130 : ℝ) ≤ 1.1487 * 2 ^ 120 / 2 ^ 130 := by gcongr
  have g : (T / 2 ^ 127 : ℝ) ≤ 1.1487 * 2 ^ 120 / 2 ^ 127 := by gcongr
  refine (add_le_add (add_le_add (c.trans (add_le_add (add_le_add (add_le_add f e) le_rfl) q)) (s.trans g)) (w.trans w')).trans ?_
  norm_num
set_option exponentiation.threshold 1300 in
theorem node_thf_mean (b : Bounds W) (l : Late W n ι δ) {M} (m : Z.Tries M) (t : (T : ℝ) ^ 10 ≤ 2 ^ 1142) (u : U ≤ 2 ^ 100) (hN : 2 ^ 140 ≤ N) :
    let X := fun ρ => (lives (n := n) (δ := δ) Z T N ρ).again
    (mean fun ρ => (X ρ).short 6) ≤ T / 2 ^ 127 →
    (mean fun ρ => (X ρ).wide 6 true) ≤ T * (1 + mean fun ρ => (X ρ).reruns 6 true) / (0.7071 * 2 ^ 240) →
    (mean fun ρ => (lives (n := n) (δ := δ) Z T N ρ).thf 0) ≤ L / 2 ^ 109 + (1 / 2 + (mean fun ρ => (X ρ).gaps) + M * U / 2 ^ 119) := fun s w => by
  have n0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have l := l U L T N Z fun c bs N Y k => ∀ ch ∈ parse c bs, N.Fits ∧ N.Thf c ch fun y m => ∃ u, y = Y u ∧ ∀ n, k n → n.u ≠ u ∨ n.m ≠ m
  refine l.1.trans (add_le_add le_rfl ?_)
  have r := mean_le (Ω := Fin L → Coin) (x := 1025 * T) (f := fun ρ => (lives (n := n) (δ := δ) Z T N ρ).again.reruns 6 true) fun ρ =>
    (b U (lives (n := n) (δ := δ) Z T N ρ).again n0).2.1
  refine (mono (g := fun ρ => (T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * T / N + M * U / 2 ^ 119 : ℝ) +
    (lives (n := n) (δ := δ) Z T N ρ).again.short 6 + (lives (n := n) (δ := δ) Z T N ρ).again.wide 6 true + (lives (n := n) (δ := δ) Z T N ρ).again.gaps) fun ρ => ?_).trans ?_
  · have := ((b U (lives (n := n) (δ := δ) Z T N ρ).again n0).2.2 M (l.2 M ρ m)).1
    change (lives Z T N ρ).again.thf 0 ≤ _
    change _ ≤ (T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * T / N : ℝ) + _ + _ at this
    linarith
  rw [add, add, add]
  have c := mean_le (Ω := Fin L → Coin) (f := fun _ => (T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * T / N + M * U / 2 ^ 119 : ℝ)) fun _ => le_rfl
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have y : (T : ℝ) ≤ 1.1487 * 2 ^ 114 := ten (by positivity) t (by norm_num)
  have N0 : (2 : ℝ) ^ 140 ≤ N := by exact_mod_cast hN
  have U0 : (U : ℝ) ≤ 2 ^ 100 := by exact_mod_cast u
  have q : 1025 * (T : ℝ) / N ≤ 1025 * (1.1487 * 2 ^ 114) / 2 ^ 140 := by gcongr
  have w' : T * (1 + mean fun ρ => (lives (n := n) (δ := δ) Z T N ρ).again.reruns 6 true) / (0.7071 * 2 ^ 240) ≤
      1.1487 * 2 ^ 114 * (1 + 1025 * (1.1487 * 2 ^ 114)) / (0.7071 * 2 ^ 240) :=
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (by linarith) T0).trans (mul_le_mul_of_nonneg_right y (by positivity))) (by positivity)
  have e : (128 * (T + U + 1) ^ 2 / 2 ^ 256 : ℝ) ≤ 128 * (1.1487 * 2 ^ 114 + 2 ^ 100 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have f : (T / 2 ^ 125 : ℝ) ≤ 1.1487 * 2 ^ 114 / 2 ^ 125 := by gcongr
  have g : (T / 2 ^ 127 : ℝ) ≤ 1.1487 * 2 ^ 114 / 2 ^ 127 := by gcongr
  have z : (1.1487 * 2 ^ 114 / 2 ^ 125 + 128 * (1.1487 * 2 ^ 114 + 2 ^ 100 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * (1.1487 * 2 ^ 114) / 2 ^ 140 : ℝ) +
    1.1487 * 2 ^ 114 / 2 ^ 127 + 1.1487 * 2 ^ 114 * (1 + 1025 * (1.1487 * 2 ^ 114)) / (0.7071 * 2 ^ 240) ≤ 1 / 2 := by norm_num
  have := s.trans g; have := w.trans w'
  linarith
end ByteValidator.Witness
#print axioms ByteValidator.Witness.node_broken_mean
#print axioms ByteValidator.Witness.node_thf_mean
