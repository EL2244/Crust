import BlockCiphers.LargeSBoxes.CircularSecurity.StretchLemmas
import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit

/-! A generator and a hard instance with short strings give hardness of the hint problem with long strings. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Classical

theorem str_main {r v l N S T s s' Z Z' : ℕ} {ε η : ℝ} {f : V r × V v → Fin v → V l} {i₀ : Fin v} (hf : HasCirc f S)
    (G : KeyedGenerator l N T s ε) (hv : v ≤ N) (size : S + v * (T + (5 * l + 2)) + (T + r + v * (2 * l)) ≤ N ^ 3) (hs : s' + (2 * s' + 1) * T ≤ s)
    (hZ : Z + v * T ≤ s') (hZ' : Z + v * (2 * l) ≤ Z') (hη : η + (v * 2 : ℕ) * ε ≤ 1 / Z) (hard : ¬Solved f i₀ Z' η) :
    ¬Notions.HintSolved N (N ^ 3) Z := fun solved => by
  obtain ⟨W, _, _, _, Ω, _, _, κ, X, w, x, prf⟩ := G
  let g (d : (W × V r) × (Fin v → F2 → V l)) (c : Fin v → F2) (a : Fin v) : V N := X (d.1.1, d.2 a (c a) + f (d.1.2, c) a)
  have hg : HasCirc (fun p : ((W × V r) × (Fin v → F2 → V l)) × (Fin v → F2) => g p.1 p.2) (S + v * (T + (5 * l + 2))) := str_circ x hf
  obtain ⟨Ω', _, _, A, hA, find⟩ := Kdm.Coord.Finds.of_hintSolved solved (g := g) hg (by simpa using hv) (by
    have : len ((W × V r) × (Fin v → F2 → V l)) = len W + r + v * (2 * l) := by simp
    omega) i₀
  have so : Solved (fun p : ((W × V r) × (Fin v → F2 → V l)) × (Fin v → F2) => g p.1 p.2) i₀ Z (1 / Z) := by
    refine ⟨Ω', inferInstance, inferInstance, A, hA, fun d c => ?_⟩
    have := find d c
    simp only [ne_eq, Law.pr_not, Kdm.Coord.plant_two] at this
    linarith
  have sh' := str_shared (v := v) κ x hs prf
  refine hard ((so.of_reduction (φ := f) (v₀ := i₀) (s := Z) (T := v * (2 * l)) (ε := (v * 2 : ℕ) * ε) le_rfl (Ω := W × (Fin v → F2 → Ω))
    (Ξ := ((Fin v → Ω) × (Fin v → F2 → V l)) × W)
    (M := fun y p => (((y.1, p.1), p.2 + fun a b => κ (y.2 a b)), fun a b => X (y.1, κ (y.2 a b)))) (fun y => ?_) fun ρ c =>
    ⟨fun q => (((q.2, ρ), plant₂ (fun a => f (ρ, c) a + κ (q.1.1 a)) c q.1.2), c), fun _ => rfl, ?_⟩).mono hZ' (by linarith))
  · exact str_red _ _ _
  · have act (k : Fin v → Ω) (z : Fin v → F2 → V l) (y : W) :
        (fun a => X (y, κ (k a))) = g ((y, ρ), plant₂ (fun a => f (ρ, c) a + κ (k a)) c z) c := funext fun a => by
      show _ = X (y, (if c a = c a then f (ρ, c) a + κ (k a) else z a (c a)) + f (ρ, c) a)
      rw [ite_eq_left rfl, add_comm (f (ρ, c) a), add_assoc, ZModModule.add_self, add_zero]
    have main := str_close κ x hZ sh' ρ c (f (ρ, c))
    have e : (law fun p : (((Fin v → Ω) × (Fin v → F2 → V l)) × W) × (Fin v → F2 → V N) =>
        (((p.1.2, ρ), plant₂ (fun a => f (ρ, c) a + κ (p.1.1.1 a)) c p.1.1.2), plant₂ (fun a => X (p.1.2, κ (p.1.1.1 a))) c p.2)) =
        law fun p : (((Fin v → Ω) × (Fin v → F2 → V l)) × W) × (Fin v → F2 → V N) =>
        (((p.1.2, ρ), plant₂ (fun a => f (ρ, c) a + κ (p.1.1.1 a)) c p.1.1.2),
          plant₂ (g ((p.1.2, ρ), plant₂ (fun a => f (ρ, c) a + κ (p.1.1.1 a)) c p.1.1.2) c) c p.2) :=
      law_congr fun p => by rw [← act]
    rw [e] at main
    exact main

theorem longStringsStep : LongStringsStep := fun m g t y κ hm room G hard solved => by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨r, v, f, i₀, hr, hv, hf, ns⟩ := hard
  have T1 : 2 ^ (y + g) ≤ 2 ^ (2 * y) := pw (by omega)
  have vy : v ≤ 2 ^ y := hv.trans (pw (by omega))
  have vT : v * 2 ^ (y + g) ≤ 2 ^ (2 * y) := (Nat.mul_le_mul_right _ hv).trans (by rw [← pow_add]; exact pw (by omega))
  have vm : v * m ≤ 2 ^ (2 * y) := (Nat.mul_le_mul hv hm).trans (by rw [← pow_add]; exact pw (by omega))
  have cu : 2 ^ t ≤ 2 ^ (2 * y) := pw (by omega)
  have k1 : 2 ^ κ ≤ 2 ^ (κ + 2 * y) := pw (by omega)
  have k2 : 2 ^ (2 * y) ≤ 2 ^ (κ + 2 * y) := pw (by omega)
  have k3 : 4 * 2 ^ (κ + 2 * y) ≤ 2 ^ (κ + 3 * y) := le_trans (le_of_eq (by ring)) (pw (show κ + 2 * y + 2 ≤ _ by omega))
  have e2 : v * (2 * m) = 2 * (v * m) := by ring
  refine str_main (s' := 2 ^ (κ + 3 * y)) (Z := 2 ^ κ) hf G vy ?_ ?_ (by omega) (by omega) ?_ ns (LongLabels.hintSolved_back' solved)
  · have : 16 * 2 ^ (2 * y) ≤ (2 ^ y) ^ 3 := by
      rw [← pow_mul]; exact le_trans (le_of_eq (by ring)) (pw (show 2 * y + 4 ≤ _ by omega))
    have e : v * (2 ^ (y + g) + (5 * m + 2)) = v * 2 ^ (y + g) + 5 * (v * m) + 2 * v := by ring
    omega
  · have p := Nat.two_pow_pos (κ + 3 * y)
    have a : (2 * 2 ^ (κ + 3 * y) + 1) * 2 ^ (y + g) ≤ (3 * 2 ^ (κ + 3 * y)) * 2 ^ (2 * y) := Nat.mul_le_mul (by omega) T1
    have b : 2 ^ (κ + 3 * y) ≤ 2 ^ (κ + 3 * y) * 2 ^ (2 * y) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have e : 4 * (2 ^ (κ + 3 * y) * 2 ^ (2 * y)) ≤ 2 ^ (κ + 6 * y) := le_trans (le_of_eq (by ring)) (pw (show κ + 5 * y + 2 ≤ _ by omega))
    rw [mul_assoc 3] at a; omega
  · have a : (1 : ℝ) / 2 ^ (κ + 3 * y) ≤ 1 / 2 ^ (κ + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have b : ((v * 2 : ℕ) : ℝ) * (1 / 2 ^ (κ + 2 * y)) ≤ 1 / 2 ^ (κ + 1) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : v * 2 * 2 ^ (κ + 1) ≤ 2 ^ (κ + 2 * y) :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ vy)).trans (le_trans (le_of_eq (by ring)) (pw (show κ + y + 2 ≤ _ by omega)))
      exact_mod_cast this
    have e : (1 : ℝ) / ((2 ^ κ : ℕ) : ℝ) = 1 / 2 ^ (κ + 1) + 1 / 2 ^ (κ + 1) := by
      push_cast; rw [pow_succ, ← div_div]; exact (add_halves _).symm
    rw [e]; exact add_le_add a b

end BlockCiphers.LargeSBoxes
