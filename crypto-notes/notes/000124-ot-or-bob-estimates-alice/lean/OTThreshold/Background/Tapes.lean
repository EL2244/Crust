import OTThreshold.Background.Predictors

/-! # A randomized algorithm is a function of a long enough tape -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

/-- A number that is computed in unary from an efficiently drawn sample has one polynomial bound for all samples. -/
theorem exists_bound_on_support {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {μ : ∀ a, Law (X a)}
    (hμ : PSample e μ) {m : ∀ a, X a → ℕ} (hm : PTime (ext e X) fun p => m p.1 p.2) :
    ∃ b : α → ℕ, PTime e b ∧ ∀ a, ∀ x ∈ (μ a).support, m a x ≤ b a := by
  obtain ⟨r, g, hr, hg, eq⟩ := hμ
  have onCoins : PTime (ext e fun a => Str (r a)) fun p => m p.1 (g p.1 p.2) := hm.substAlong (f := m) _ ptree_ext hg
  obtain ⟨b, hb, le⟩ := onCoins.pbound.exists_forall_le (by ptime)
  obtain ⟨n, hn, le'⟩ := hb.exists_ptime
  refine ⟨n, hn, fun a x hx => ?_⟩
  obtain ⟨ρ, rfl⟩ := mem_support_law.1 (eq a ▸ hx)
  exact (le ⟨a, ρ⟩).trans (le' a)

/-- On the inputs that `ν` can produce, a PPT algorithm is an efficient function of any tape of at least `n κ` fair coins. -/
theorem exists_tape {V Z : Type} [Coded V] [Coded Z] {f : ℕ → V → Law Z} (hf : PPT f) {ν : ℕ → Law V} (hν : Samplable ν) :
    ∃ (n : ℕ → ℕ) (g : ℕ → V × Tape → Z), PolyTime n ∧ Efficient g ∧
      ∀ κ, ∀ v ∈ (ν κ).support, ∀ m ≥ n κ, ((randomTape m).map fun r => g κ (v, r)) = f κ v := by
  obtain ⟨r, g, hr, hg, eq⟩ := ppt_iff.1 hf
  obtain ⟨n, hn, le⟩ := exists_bound_on_support (samplable_iff.1 hν) (m := fun κ v => r ⟨κ, v⟩) hr
  refine ⟨n, fun κ p => g ⟨κ, p.1⟩ fun i => p.2.getD i.val 0, hn.polyTime, by efficient, fun κ v hv m hm => ?_⟩
  have fits : r ⟨κ, v⟩ ≤ m := (le κ v hv).trans hm
  refine .trans ?_ ((law_comp (law_coordinates (Fin.castLE_injective fits)) _).trans (eq ⟨κ, v⟩).symm)
  exact law_congr fun ρ => congrArg (g _) (funext fun i => by simp [i.2.trans_le fits, Fin.castLE])

end OTThreshold
