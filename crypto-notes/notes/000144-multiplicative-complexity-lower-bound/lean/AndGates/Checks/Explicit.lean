import AndGates.Circuits
import AndGates.Statements
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.LinearAlgebra.GrowthTactic

/-!
# What the word "explicit" excludes

Explicit families need only polynomially many AND gates, while some functions need about `2 ^ (n/2)`, because there are
too few circuits with fewer.
-/

namespace AndGates

open Complexity Filter

variable {n A : ℕ}

/-! ## Explicit families are cheap -/

/-- Any gate of two arguments is a polynomial with one product, so it takes at most one AND gate. -/
theorem MC_le_of_hasCirc {f : Vec n → 𝔽₂} {s : ℕ} (h : HasCirc f s) : MC f ≤ s := by
  obtain ⟨k, hk, S, gates, output⟩ := h
  have reach : ∃ W, Reaches (affine (Vec n)) k W ∧ S ⊆ W := by
    clear hk output
    induction gates with
    | start =>
      refine ⟨_, .start, ?_⟩
      rintro _ (⟨⟨i, _⟩, rfl⟩ | ⟨c, rfl⟩)
      exacts [linear_mem_affine (.proj i : Vec n →ₗ[𝔽₂] 𝔽₂), const_mem_affine c]
    | @gate _ _ a b op _ ha hb ih =>
      obtain ⟨W, hW, sub⟩ := ih
      refine ⟨_, hW.gate (sub ha) (sub hb), Set.insert_subset ?_ fun w hw => Submodule.mem_sup_left (sub hw)⟩
      have polynomial : (fun x => op (a x) (b x)) = (fun _ => op 0 0) + (op 0 0 + op 1 0) • a + (op 0 0 + op 0 1) • b +
          (op 0 0 + op 0 1 + op 1 0 + op 1 1) • (a * b) := funext fun x =>
        (by decide : ∀ (op : 𝔽₂ → 𝔽₂ → 𝔽₂) (a b : 𝔽₂), op a b = op 0 0 + (op 0 0 + op 1 0) * a + (op 0 0 + op 0 1) * b +
          (op 0 0 + op 0 1 + op 1 0 + op 1 1) * (a * b)) op _ _
      rw [polynomial]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (W.add_mem (W.add_mem (hW.le (const_mem_affine _))
        (W.smul_mem _ (sub ha))) (W.smul_mem _ (sub hb)))) (Submodule.smul_mem _ _ (gate_mem W _))
  obtain ⟨W, hW, sub⟩ := reach
  exact MC_le_iff.2 (hasAnds_iff.2 ⟨W, hW.mono hk, sub (output ())⟩)

theorem explicit_is_cheap : ExplicitIsCheap := fun f h =>
  (PolyTime.hasCirc (f := f) h).imp fun _ h n => MC_le_of_hasCirc (h n)

/-! ## Some functions are expensive -/

/-- A circuit with `A` AND gates has at most `2 ^ (n + 1 + A)` wires. -/
theorem Reaches.card_le {W : Submodule 𝔽₂ (Vec n → 𝔽₂)} (h : Reaches (affine (Vec n)) A W) :
    Nat.card W ≤ 2 ^ (n + 1 + A) := by
  induction h with
  | start =>
    refine (Nat.card_le_card_of_surjective
      (fun p : Vec n × 𝔽₂ => (⟨_, mem_affine_iff.2 ⟨p.1, p.2, fun _ => rfl⟩⟩ : affine (Vec n))) fun ⟨w, hw⟩ => ?_).trans_eq
      (by simp [pow_succ])
    obtain ⟨a, c, eq⟩ := mem_affine_iff.1 hw
    exact ⟨(a, c), Subtype.ext (funext eq).symm⟩
  | @gate A W u v _ _ _ ih =>
    refine (Nat.card_le_card_of_surjective (fun p : W × 𝔽₂ => (⟨p.1 + p.2 • (u * v),
      Submodule.add_mem _ (Submodule.mem_sup_left p.1.2) (Submodule.smul_mem _ _ (gate_mem W _))⟩ : ↥(W ⊔ 𝔽₂ ∙ u * v)))
      fun ⟨w, hw⟩ => ?_).trans ?_
    · obtain ⟨w', hw', c, rfl⟩ := exists_eq_add_smul hw
      exact ⟨(⟨w', hw'⟩, c), rfl⟩
    · rw [Nat.card_prod, Nat.card_zmod, ← add_assoc, pow_succ]
      gcongr

/-- Each gate chooses two wires. -/
theorem card_reaches_le (A : ℕ) : {W | Reaches (affine (Vec n)) A W}.ncard ≤ 2 ^ (2 * A * (n + A)) := by
  induction A with
  | zero => exact (Set.ncard_le_ncard (t := {affine (Vec n)}) fun W h => by cases h; rfl).trans (by simp)
  | succ A ih =>
    let step (p : Σ W : {W | Reaches (affine (Vec n)) A W}, W.1 × W.1) : Submodule 𝔽₂ (Vec n → 𝔽₂) :=
      p.1.1 ⊔ 𝔽₂ ∙ p.2.1.1 * p.2.2.1
    have sub : {W | Reaches (affine (Vec n)) (A + 1) W} ⊆ Set.range step := by
      rintro _ (_ | ⟨hW, hu, hv⟩)
      exact ⟨⟨⟨_, hW⟩, ⟨_, hu⟩, ⟨_, hv⟩⟩, rfl⟩
    have := Fintype.ofFinite {W | Reaches (affine (Vec n)) A W}
    refine (Set.ncard_le_ncard sub).trans ((Finite.card_range_le step).trans ?_)
    rw [Nat.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (n + 1 + A) * 2 ^ (n + 1 + A)) fun W _ => ?_).trans ?_
    · rw [Nat.card_prod]
      exact Nat.mul_le_mul W.2.card_le W.2.card_le
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, ← pow_add]
      refine (Nat.mul_le_mul_right _ ih).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)

/-- If there are fewer circuits than functions, then some function is missed. -/
theorem exists_lt_MC (few : 2 * A * (n + A) + (n + 1 + A) < 2 ^ n) : ∃ f : Vec n → 𝔽₂, A < MC f := by
  by_contra! cheap
  let wire (p : Σ W : {W | Reaches (affine (Vec n)) A W}, W.1) : Vec n → 𝔽₂ := p.2.1
  have onto : Function.Surjective wire := fun f =>
    let ⟨W, hW, hf⟩ := hasAnds_iff.1 (MC_le_iff.1 (cheap f))
    ⟨⟨⟨W, hW⟩, ⟨f, hf⟩⟩, rfl⟩
  have := Fintype.ofFinite {W | Reaches (affine (Vec n)) A W}
  have count := Nat.card_le_card_of_surjective wire onto
  rw [Nat.card_sigma] at count
  replace count := count.trans (Finset.sum_le_card_nsmul _ _ _ fun W _ => W.2.card_le)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul] at count
  replace count := count.trans (Nat.mul_le_mul_right _ (card_reaches_le A))
  rw [← pow_add] at count
  simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at count
  exact absurd ((Nat.pow_le_pow_iff_right one_lt_two).1 count) few.not_ge

theorem tendsto_half : Tendsto (fun n : ℕ => n / 2 - 1) atTop atTop :=
  (tendsto_sub_atTop_nat 1).comp (Nat.tendsto_div_const_atTop two_ne_zero)

theorem hard_functions_exist : HardFunctionsExist := by
  have large : ∀ᶠ j : ℕ in atTop, 1 ≤ j ∧ 6 * j + 9 < 2 ^ j := by growth
  filter_upwards [tendsto_half.eventually large] with n ⟨pos, large⟩
  refine exists_lt_MC ?_
  generalize hj : n / 2 - 1 = j at *
  have below : 2 ^ (2 * j + 2) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
  have : n ≤ 2 * j + 3 := by omega
  rw [pow_add, pow_mul'] at below
  nlinarith

end AndGates
