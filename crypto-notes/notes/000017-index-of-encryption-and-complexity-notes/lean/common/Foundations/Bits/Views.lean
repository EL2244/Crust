import Mathlib
import Foundations.Bits.Basic

/-! Defines the F2-span of functions depending on a single value `val k z`. Proves that n-fold products lie in
the corresponding span for n-tuples, and that the span lies within that of value indicators. -/

noncomputable section

namespace Pke

variable {κ κ' W V V' : Type}

/-- The span of the functions that depend only on a single value `val k z`. -/
def fnsOf (val : κ → W → V) : Submodule F2 (W → F2) :=
  Submodule.span F2 (Set.range fun (p : κ × (V → F2)) z => p.2 (val p.1 z))

theorem comp_mem_fnsOf (val : κ → W → V) (k : κ) (ψ : V → F2) : (fun z => ψ (val k z)) ∈ fnsOf val :=
  Submodule.subset_span ⟨(k, ψ), rfl⟩

theorem fnsOf_le {val : κ → W → V} {C : Submodule F2 (W → F2)} (h : ∀ k (ψ : V → F2), (fun z => ψ (val k z)) ∈ C) :
    fnsOf val ≤ C :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun p => h p.1 p.2)

/-- The product of functions of n values is a function of the tuple of these values. -/
theorem fnsOf_pow_le (val : κ → W → V) (n : ℕ) : fnsOf val ^ n ≤ fnsOf fun (p : Fin n → κ) z k => val (p k) z := by
  rw [fnsOf, Submodule.span_pow, Submodule.span_le]
  intro Φ hΦ
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 hΦ
  choose p hp using hf
  have prod : ∏ k, f k = fun z => ∏ k, (p k).2 (val (p k).1 z) := funext fun z => by simp [← hp]
  exact prod ▸ comp_mem_fnsOf (fun (p : Fin n → κ) z k => val (p k) z) (fun k => (p k).1) fun η => ∏ k, (p k).2 (η k)

/-- Functions of a single value lie in the span of the indicators of the values. -/
theorem fnsOf_le_span [Finite V] [DecidableEq V] (val : κ → W → V) :
    fnsOf val ≤ Submodule.span F2 (Set.range fun (u : κ × V) z => if val u.1 z = u.2 then 1 else 0) :=
  fnsOf_le fun k ψ => by
    have := Fintype.ofFinite V
    have sum : (fun z => ψ (val k z)) = ∑ η, ψ η • fun z => if val k z = η then (1 : F2) else 0 := by
      funext z
      simp
    exact sum ▸ Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, η), rfl⟩)

end Pke
