import MinRankToLPN.Conventions

/-! # The bits of a ring of characteristic two are closed under linear combinations -/

namespace MinRankToLPN
open Complexity

variable {R ι : Type} [CommRing R] {x : R}

theorem IsBit.const (h : IsBit x) : IsBit fun _ : ι => x :=
  Or.imp (fun e => funext fun _ => e) (fun e => funext fun _ => e) h

variable [Algebra F2 R]

theorem isBit_iff : IsBit x ↔ ∃ b : F2, x = b • 1 := by
  constructor
  · rintro (rfl | rfl)
    exacts [⟨0, (zero_smul _ _).symm⟩, ⟨1, (one_smul _ _).symm⟩]
  · rintro ⟨b, rfl⟩
    rcases F2.eq_zero_or_one b with rfl | rfl
    exacts [.inl (zero_smul _ _), .inr (one_smul _ _)]

theorem IsBit.smul (b : F2) (h : IsBit x) : IsBit (b • x) := by
  obtain ⟨c, rfl⟩ := isBit_iff.1 h
  exact isBit_iff.2 ⟨b * c, smul_smul ..⟩

theorem IsBit.sum_smul [Fintype ι] (b : ι → F2) {x : ι → R} (h : ∀ i, IsBit (x i)) : IsBit (∑ i, b i • x i) := by
  choose c hc using fun i => isBit_iff.1 ((h i).smul (b i))
  exact isBit_iff.2 ⟨∑ i, c i, by simp only [hc, Finset.sum_smul]⟩

end MinRankToLPN
