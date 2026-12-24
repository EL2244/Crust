import AnyHardCode.Exponential.Layouts.Active
import AnyHardCode.Exponential.Layouts.Likely

/-! # A random layout finds a false symmetry

If a code has a false symmetry, then with probability 1 / polylog a random layout gives both ends of a staircase: its first
line hides, and its last line can be read. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

section
variable (F : Type) [Field F] [Fintype F] [Coded F]

/-- Circuits of polynomial size can test whether a given word is in a code. -/
theorem exists_seesWords : ∃ s : ℕ → ℕ, PBound enc s ∧ ∀ n (x : Code F n) S γ, s n ≤ S → γ < 1 → SeesWords x S γ := by
  obtain ⟨s, hs, same⟩ := PDec.iff_of_alike (e := (enc : ℕ → Tree)) (p := fun n (w : Fin n → F) (x : Code F n) => w ∈ x)
    (by polytime) (by polytime) (by polytime)
  refine ⟨s, hs, fun n x S γ large gap Z g looks w hw zero => ?_⟩
  have invariant (y : Code F n) :
      ∀ z ∈ (masked (Mask.on (F := F) Zᶜ) y).support, g.onWords w ∈ z ↔ g.onWords w ∈ y := fun z hz => by
    obtain ⟨h, hh, rfl⟩ := mem_support_masked.1 hz
    rw [Mask.mem_smul, Mask.onWords_eq_self (inv_mem hh) fun i hi => mem_wordsOn.1 zero i (mem_compl.1 hi)]
  exact (same n (g.onWords w) (Alike.mono looks large le_rfl) gap (invariant _) (invariant _)).2 (Mask.onWords_mem_smul.2 hw)

/-- Codes that look alike still do so when they are masked by a larger group. -/
theorem exists_alike_of_le : ∃ s : ℕ → ℕ, PBound enc s ∧ ∀ n (x y : Code F n) S γ (K H : Subgroup (Mask F n)), K ≤ H →
    Alike (S + s n) γ (masked K x) (masked K y) → Alike S γ (masked H x) (masked H y) := by
  obtain ⟨s, hs, alike⟩ := PTime.alike_advice (e := (enc : ℕ → Tree)) (f := fun n (g : Mask F n) (x : Code F n) => g • x)
    (by polytime) (by polytime) (by polytime)
  refine ⟨s, hs, fun n x y S γ K H le h => ?_⟩
  have twice (x : Code F n) : masked H x = (unif H).bind fun g => (masked K x).map ((g : Mask F n) • ·) := by
    refine ((Law.bind_comm _ _ _).trans ((Law.bind_congr_support _ fun z hz => ?_).trans (Law.bind_const _ _))).symm
    obtain ⟨k, hk, rfl⟩ := mem_support_masked.1 hz
    exact masked_smul (le hk) x
  rw [twice x, twice y]
  exact .bind _ fun g => alike n g h

end

namespace Layout
variable {F : Type} [Field F] [Fintype F] [Coded F] {n y : ℕ} (L : Layout F n y) (x : Code F n) (S : ℕ) (γ : ℝ)

/-- For every column `p`, circuits of size `S` cannot refute the claim that some symmetry is `(o₁ o₂ i)` on the named columns
and fixes `p`. The paper's group `H_p` is the least `H`. -/
def SeemsTwin (i : Fin n) : Prop :=
  ∀ (p : Fin n) (H : Subgroup (Mask F n)), Mask.on L.free ≤ H → Mask.on (L.rest.erase p) ≤ H →
    Alike S γ (masked H x) (masked H (L.cycle (L.anchor 0) (L.anchor 1) i • x))

/-- The claims that these circuits cannot refute satisfy formula (12.8), and hence our first line, which asks for less. -/
structure Hides : Prop where
  anchors : ∀ k, k ≠ 0 → k ≠ 1 → L.SeemsTwin x S γ (L.anchor k)
  cells : ∀ j, ∃ i ∈ L.cell j, L.SeemsTwin x S γ i

/-- **Lemmas 16.2, 16.6 and 16.7.** -/
theorem active_and_hides (F : Type) [Field F] [Fintype F] [Coded F] : ∃ s : ℕ → ℕ, PBound enc s ∧
    ∀ (n y ℓ d A S : ℕ) [NeZero n] [NeZero A] (γ : ℝ) (x : Code F n),
      Parameters F n y ℓ d A → γ < 1 → FalseSymmetry x ℓ d (S + s n) γ →
        1 / (A : ℝ) ^ (13 * ℓ + 27) ≤ (random F n y ℓ A).pr fun L => L.Active ℓ (A ^ (ℓ + 3)) x ∧ L.Hides x S γ := by
  obtain ⟨s₁, hs₁, sees⟩ := exists_seesWords F
  obtain ⟨s₂, hs₂, widen⟩ := exists_alike_of_le F
  refine ⟨fun n => s₁ n + s₂ n, hs₁.add hs₂, fun n y ℓ d A S _ _ γ x h gap 𝒟 => ?_⟩
  refine (good_likely h 𝒟).trans (Law.pr_mono _ fun L ⟨valid, good⟩ => ?_)
  have twin {i} (hi : L.Suitable 𝒟 i) (ne₀ : L.anchor 0 ≠ i) (ne₁ : L.anchor 1 ≠ i) : L.SeemsTwin x S γ i := by
    intro p H free rest
    obtain ⟨r, hr, looks⟩ := looks_cycled (Z := insert p (L.named ∪ L.free)) (good.anchors 0) (good.anchors 1) hi
      (valid.anchor_injective.ne (by decide)) ne₀ ne₁ ((card_insert_le _ _).trans (by have := good.small; omega))
    rw [← masked_smul (free hr) (_ • x), ← mul_smul]
    exact widen n _ _ S γ _ H ((Mask.on_le_on fun j => by simp [Layout.rest]).trans rest) (Alike.mono looks (by lia) le_rfl)
  exact ⟨⟨valid, good.not_resembles valid (sees n x _ γ (by lia) gap) h.few⟩,
    fun k ne₀ ne₁ => twin (good.anchors k) (valid.anchor_injective.ne ne₀.symm) (valid.anchor_injective.ne ne₁.symm),
    fun j => (good.cells j).imp fun i ⟨hi, suitable⟩ => ⟨hi, twin suitable
      (fun eq => valid.anchor_notMem_cell 0 j (eq ▸ hi)) fun eq => valid.anchor_notMem_cell 1 j (eq ▸ hi)⟩⟩

end Layout
end AnyHardCode
