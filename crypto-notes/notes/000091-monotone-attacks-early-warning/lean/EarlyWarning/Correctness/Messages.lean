import EarlyWarning.Background.Parameters

/-! # The messages of an attempt, as functions of the matrix -/

noncomputable section
namespace EarlyWarning
open Matrix

abbrev Square := Matrix (Fin k) (Fin k) 𝔽

/-- The syndromes `A sᵢ + sᵢ'` of one party. -/
def syndromes (A : Square) (e : Fin J → ErrorVector) : Vectors := fun i => A *ᵥ (e i ∘ .inl) + e i ∘ .inr

/-- `ct₀`, for the recipient's syndromes `b`. -/
def bodyOf (A : Square) (b : Vectors) (P : Secret) (f : Fin J → ErrorVector) : Body :=
  (syndromes Aᵀ f, fun i j => (f j ∘ .inl) ⬝ᵥ b i + encode P i j)

/-- The right side of equation (8.1). It does not depend on the matrix. -/
def noisyEntries (e : Fin J → ErrorVector) (P : Secret) (f : Fin J → ErrorVector) : Entries :=
  fun i j => encode P i j + ((f j ∘ .inl) ⬝ᵥ (e i ∘ .inr) - (e i ∘ .inl) ⬝ᵥ (f j ∘ .inr))

end EarlyWarning
