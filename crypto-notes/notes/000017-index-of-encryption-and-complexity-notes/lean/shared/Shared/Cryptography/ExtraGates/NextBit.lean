import Shared.Cryptography.ExtraGates.XorLemma

/-!
# Predicting the next bit, and the XOR lemma for strings

A string looks uniform if and only if no bit of it can be predicted from other bits. One direction loses a factor of the
length. The XOR lemma pays for this factor, so the sum of independent strings that look somewhat uniform looks very uniform.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {G : GateSet} {Ω X I : Type} [Bits X] [Fintype I] [DecidableEq I] {s s' M N : ℕ} {θ ρ ε : ℝ}

/-- The bits of `y` in `U`, with zeros elsewhere. -/
def shownBits (U : Finset I) (y : I → F2) : I → F2 := fun j => if j ∈ U then y j else 0

/-- Given the view and any other bits of the string `y`, circuits have correlation at most `ρ` with each bit of `y`. -/
def NextBitsUncorrelated (G : GateSet) (s : ℕ) (ρ : ℝ) (μ : Law Ω) (view : Ω → X) (y : Ω → I → F2) : Prop :=
  ∀ (U : Finset I) (i), i ∉ U → UncorrelatedWith G s ρ μ (fun ω => (view ω, shownBits U (y ω))) (y · i)

variable {μ : Law Ω} {view : Ω → X} {y : Ω → I → F2}

theorem IndistWith.abs_ex_bitSign_sub_le {μ ν : Law X} (h : μ ≈[G; s, ε] ν) {D : X → F2} (hD : HasCircWith G D s) :
    |(μ.ex fun x => bitSign (D x)) - ν.ex fun x => bitSign (D x)| ≤ 2 * ε := by
  have close := abs_le.1 (h D hD)
  simp only [bitSign_zmod, Law.ex_ite]
  exact abs_le.2 ⟨by linarith [close.2], by linarith [close.1]⟩

/-- No bit of a string that looks uniform can be predicted. -/
theorem IndistWith.nextBits (h : (μ.map fun ω => (view ω, y ω)) ≈[G; s + 1, ε] (μ.map view).prod (unif (I → F2))) :
    NextBitsUncorrelated G s (2 * ε) μ view y := by
  intro U i hi C hC
  have test : HasCircWith G (fun p : X × (I → F2) => C (p.1, shownBits U p.2) + p.2 i) (s + 1) :=
    (hC.comp_proj (f := fun p : X × (I → F2) => (p.1, shownBits U p.2)) (by unfold shownBits; fun_prop)).op (· + ·)
      (IsProj.with (s := 0) (f := fun p : X × (I → F2) => p.2 i) (by fun_prop))
  have unseen (r : I → F2) (b : F2) : shownBits U (Function.update r i b) = shownBits U r := funext fun j => by
    rcases eq_or_ne j i with rfl | ne <;> simp [shownBits, *]
  have fair (x : X) : ((unif (I → F2)).ex fun r => bitSign (C (x, shownBits U r) + r i)) = 0 := by
    rw [unif_fun, Law.iid, Law.ex_pi_update _ i]
    simp [unseen, ex_unif_F2, bitSign_add, bitSign_one]
  simpa only [Law.ex_map, Law.ex_prod, fair, Law.ex_const, sub_zero] using h.abs_ex_bitSign_sub_le test

namespace NextBitsUncorrelated

theorem mono (h : NextBitsUncorrelated G s θ μ view y) (hs : s' ≤ s) (hρ : θ ≤ ρ) :
    NextBitsUncorrelated G s' ρ μ view y := fun U i hi => (h U i hi).mono hs hρ

/-- **Yao's next-bit test.** The bits are replaced by uniform ones, one at a time. -/
theorem indistWith (h : NextBitsUncorrelated G s ρ μ view y) :
    (μ.map fun ω => (view ω, y ω)) ≈[G; s, Fintype.card I * (ρ / 2)] (μ.map view).prod (unif (I → F2)) := by
  let hybrid (U : Finset I) := (unif (I → F2)).bind fun r => μ.map fun ω => (view ω, fun j => if j ∈ U then y ω j else r j)
  have step (i : I) (U : Finset I) (hi : i ∉ U) : hybrid (insert i U) ≈[G; s, ρ / 2] hybrid U := by
    have filled := IndistWith.bind (unif (I → F2)) fun r => (h U i hi).indistWith.map_proj
      (f := fun p => (p.1.1, fun j => if j ∈ U then p.1.2 j else Function.update r i p.2 j))
      (.prodMk (by fun_prop) (.pi fun j => .ite _ (by fun_prop)
        ((IsProj.apply j).comp (IsProj.update i (.const r) IsProj.id.snd))))
    refine (congrArg₂ (IndistWith G s _) ?_ ?_).mp filled
    · refine Law.bind_congr _ fun r => μ.map_congr fun ω => congrArg (Prod.mk _) (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | ne
      · simp [hi]
      · by_cases hj : j ∈ U <;> simp [shownBits, ne, hj]
    · refine Law.ext' fun φ => ?_
      simp only [hybrid, Law.ex_bind, Law.ex_map, Law.ex_prod]
      conv_rhs => rw [unif_fun, Law.iid, Law.ex_pi_update _ i]
      rw [unif_fun]
      refine Law.ex_congr _ fun r => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun b => Law.ex_congr _ fun ω => ?_)
      exact congrArg (fun z => φ (view ω, z)) (funext fun j => by by_cases hj : j ∈ U <;> simp [shownBits, hj])
  have real : hybrid univ = μ.map fun ω => (view ω, y ω) := by simp [hybrid]
  have ideal : hybrid ∅ = (μ.map view).prod (unif (I → F2)) := by
    simp only [hybrid, notMem_empty, ite_false]
    exact Law.bind_comm _ μ fun r ω => .pure (view ω, r)
  have all := IndistWith.chain_insert (fun _ => 0) (H := hybrid) (fun i U hi _ => step i U hi) univ
  rwa [real, ideal, sum_const, card_univ, nsmul_eq_mul] at all

/-- In a sum of `N` independent strings, the correlation with the next bit is raised to the power `N`. -/
theorem xor (h : NextBitsUncorrelated G ((s + 1) * (2 * M) ^ 6) θ μ view y) (hθ : θ ≤ 1) (hM : 0 < M)
    (few : N * Fintype.card I ≤ M) :
    NextBitsUncorrelated G s (θ ^ N + N / M) (μ.iid (Fin N)) (fun ω m => view (ω m)) fun ω => ∑ m, y (ω m) := by
  intro U i hi
  have size : M ^ 2 * (s + M + 1) + (M ^ 2 + 2) ^ 3 ≤ (s + 1) * (2 * M) ^ 6 := by
    have le (a : ℕ) : a ≤ 6 → M ^ a ≤ M ^ 6 := Nat.pow_le_pow_right hM
    calc _ = s * M ^ 2 + (M ^ 6 + 6 * M ^ 4 + M ^ 3 + 13 * M ^ 2 + 8) := by ring
      _ ≤ s * (64 * M ^ 6) + 64 * M ^ 6 := by
        have := le 4; have := le 3; have := le 2; have := Nat.pow_pos (n := 6) hM
        exact Nat.add_le_add (Nat.mul_le_mul_left s (by omega)) (by omega)
      _ = _ := by ring
  have add : HasCirc (fun p : Fin N → X × (I → F2) => (fun m => (p m).1, ∑ m, (p m).2)) M :=
    ((IsProj.hasCirc (s := 0) (f := fun (p : Fin N → X × (I → F2)) m => (p m).1) (by fun_prop)).prodMk
      (HasCirc.sum (s := 0) (f := fun m (p : Fin N → X × (I → F2)) => (p m).2) univ fun m _ =>
        IsProj.hasCirc (by fun_prop))).mono (by simpa using few)
  have shown (z : Fin N → I → F2) : ∑ m, shownBits U (z m) = shownBits U (∑ m, z m) := funext fun j => by
    by_cases hj : j ∈ U <;> simp [shownBits, hj]
  simpa only [shown, Finset.sum_apply] using (((h U i hi).mono size le_rfl).xor hM hθ N).map add le_rfl

/-- **The XOR lemma for strings.** The sum looks uniform once `θ ^ N` is well below the inverse of the length. -/
theorem sum_indistWith {L E a b : ℕ} (h : NextBitsUncorrelated G (2 ^ (L + 6 * (a + b + E) + 7)) θ μ view y) (hθ : θ ≤ 1)
    (length : Fintype.card I ≤ 2 ^ a) (copies : N ≤ 2 ^ b) (small : θ ^ N ≤ 1 / 2 ^ (a + E)) :
    ((μ.iid (Fin N)).map fun ω => (fun m => view (ω m), ∑ m, y (ω m))) ≈[G; 2 ^ L, 1 / 2 ^ E]
      ((μ.map view).iid (Fin N)).prod (unif (I → F2)) := by
  have size : (2 ^ L + 1) * (2 * 2 ^ (a + b + E)) ^ 6 ≤ 2 ^ (L + 6 * (a + b + E) + 7) :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.two_pow_pos L) _)).trans_eq (by ring)
  have few : N * Fintype.card I ≤ 2 ^ (a + b + E) :=
    (Nat.mul_le_mul copies length).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have sampling : (N / (2 ^ (a + b + E) : ℕ) : ℝ) ≤ 1 / 2 ^ (a + E) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ (a + E)) copies).trans_eq (show _ = 2 ^ (a + b + E) by ring)
  have next := ((h.mono size le_rfl).xor hθ (by positivity) few).mono le_rfl (add_le_add small sampling)
  rw [Law.iid, Law.iid, Law.pi_map _ fun _ => view]
  refine next.indistWith.mono le_rfl ?_
  calc _ ≤ (2 ^ a * ((1 / 2 ^ (a + E) + 1 / 2 ^ (a + E)) / 2) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast length) (by positivity)
    _ = _ := by rw [pow_add]; field_simp; norm_num

end NextBitsUncorrelated
end Cryptography
