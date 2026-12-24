import Vrf.Symmetric.Statement.AsconClaims
import Vrf.Math.Sumcheck
/-! # Relations with no further round, and degrees on lines -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vole Math.Sumcheck

theorem flat_plain {K W St NQ NH : Type} [Fintype NQ] [Fintype NH] (quad : St → NQ → (W → K) → K) (high : St → NH → (W → K) → K) :
    Flat (plain quad high) := ⟨inferInstance, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
section
variable {K W P : Type} [Field K] [Algebra F2 K]
theorem exists_bit {x : K} (h : x ^ 2 = x) : ∃ b : F2, algebraMap F2 K b = x := by
  have : x * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by rw [map_one, sub_eq_zero.1 h]⟩
theorem exists_up [IsEmpty P] {x : W ⊕ P → K} (h : ∀ i, x (.inl i) ^ 2 = x (.inl i)) : ∃ w, ∀ u, up w u = x := by
  choose w hw using fun i => exists_bit (h i)
  exact ⟨w, fun u => funext fun | .inl i => hw i | .inr p => isEmptyElim p⟩
theorem Flat.holds {R : Rel K W P} (h : Flat R) {s m l a w u} (q : ∀ k, R.quad s m k (up w u) = 0)
    (d : ∀ k, R.high s m l k (up w u) = 0) : R.Holds (s, a) w := fun u' => by
  have := h.pad
  obtain rfl : u' = u := Subsingleton.elim _ _
  exact ⟨fun k => h.quad s m _ ▸ q k, fun _ _ k => h.high s m _ l _ ▸ d k⟩
/-- The plain case in plain words. -/
theorem holds_plain {St NQ NH : Type} [Fintype NQ] [Fintype NH] (quad : St → NQ → (W → K) → K) (high : St → NH → (W → K) → K) s a w :
    (plain quad high).Holds (s, a) w ↔ (∀ k, quad s k (algebraMap F2 K ∘ w) = 0) ∧ ∀ k, high s k (algebraMap F2 K ∘ w) = 0 :=
  ⟨fun h => ⟨(h Empty.elim).1, (h Empty.elim).2 [()] rfl⟩, fun h _ => ⟨h.1, fun _ _ => h.2⟩⟩
omit [Algebra F2 K] in
theorem lineDeg_iff {ι : Type} {d : ℕ} {φ : (ι → K) → K} : LineDeg d φ ↔ ∀ w v, Math.Sumcheck.IsPoly d fun t => φ (w + t • v) := Iff.rfl
omit [Algebra F2 K] in
theorem graded_plain {St NQ NH : Type} [Fintype NQ] [Fintype NH] {quad : St → NQ → (W → K) → K} {high : St → NH → (W → K) → K} {d : ℕ}
    (hq : ∀ s k, LineDeg 2 (quad s k)) (hh : ∀ s k, LineDeg d (high s k)) : (plain quad high).Graded d :=
  ⟨fun s _ k w v => hq s k (w ∘ .inl) (v ∘ .inl), fun s _ _ k w v => hh s k (w ∘ .inl) (v ∘ .inl)⟩
omit [Algebra F2 K] in
theorem isPoly_coord {ι : Type} (w v : ι → K) (i : ι) : Math.Sumcheck.IsPoly 1 fun t => (w + t • v) i :=
  (Math.Sumcheck.IsPoly.const 1 (w i)).add (Math.Sumcheck.IsPoly.id.mul (Math.Sumcheck.IsPoly.const 0 (v i)))
end

theorem flatSound : FlatSound := fun S R h a hb => by
  have := h.pad
  refine ⟨fun s hs m a' _ c x => ?_, fun s m c a' l w u _ hf => ?_, ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
    fun s w hw y hy => ?_, fun s w hw y hy => ?_⟩
  · by_contra hf
    simp only [Rel.Doom.Fails, failing, not_or, not_exists, not_not] at hf
    obtain ⟨w, hw⟩ := exists_up (hb _ _ _ _ hf.1 hf.2)
    exact hs ⟨w, h.holds (u := isEmptyElim) (hw _ ▸ hf.1) (hw _ ▸ hf.2)⟩
  · simp only [Rel.Doom.Fails, failing, not_or, not_exists, not_not] at hf
    exact ⟨w, rfl, h.holds hf.1 hf.2⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact hw
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact hw.1
end Vrf.Symmetric
