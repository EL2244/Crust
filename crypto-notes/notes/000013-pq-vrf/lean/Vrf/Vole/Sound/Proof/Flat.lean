import Vrf.Vole.Statement.Numbers
/-! # The plain case meets the premises on rounds -/
noncomputable section
namespace Vrf.Vole
open Classical Common

theorem plain_flat {K W St NQ NH : Type} [Fintype NQ] [Fintype NH] (quad : St → NQ → (W → K) → K) (high : St → NH → (W → K) → K) :
    (plain quad high).Flat := ⟨inferInstance, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
/-- With no further round, a point is doomed if it fails a constraint. -/
def Rel.flatDoom {K W P : Type} [Field K] (R : Rel K W P) (h : R.more = 0) (ε : ℝ) : R.Doom ε where
  doomed s m x l := ∃ k, R.high s m l k x ≠ 0
  step _ _ _ _ _ a b := by omega
  last _ _ _ _ d _ := d
/-- An element of K with x² = x is a bit. -/
theorem exists_bit {K : Type} [Field K] [Algebra F2 K] {x : K} (h : x ^ 2 = x) : ∃ b : F2, algebraMap F2 K b = x := by
  by_cases e : x = 0
  · exact ⟨0, by simp [e]⟩
  · exact ⟨1, by rw [map_one]; exact mul_left_cancel₀ e (by rw [mul_one, ← sq, h])⟩
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} (h : R.Flat) (a : R.Say) (ε : ℝ)
theorem holds_of_not_fails {s m c l w u} (n : ¬ (R.flatDoom h.more ε).Fails s m c l (up w u)) : R.Holds (s, a) w := fun u' => by
  have := h.pads
  obtain rfl : u = u' := Subsingleton.elim _ _
  simp only [Rel.Doom.Fails, Rel.flatDoom, not_or, not_exists, not_not] at n
  exact ⟨fun k => h.quad s m a.1 ▸ n.1 k, fun l' _ k => h.high s m a.1 _ _ ▸ n.2 k⟩
theorem fixed_reads : (Outer.fixed R a).Reads (R.flatDoom h.more ε) :=
  fun _ _ _ _ _ w _ _ n => ⟨w, rfl, holds_of_not_fails h a ε n⟩
theorem fixed_dooms (b : R.Boolean) : (Outer.fixed R a).Dooms (R.flatDoom h.more ε) := fun s n m l _ c x => by
  by_contra f
  have f' := f
  simp only [Rel.Doom.Fails, Rel.flatDoom, not_or, not_exists, not_not] at f'
  choose w hw using fun i => exists_bit (b _ _ _ x f'.1 f'.2 i)
  have e : up w (fun p => x (.inr p)) = x := funext fun | .inl i => hw i | .inr _ => rfl
  exact n ⟨w, holds_of_not_fails h a ε (e ▸ f)⟩
theorem fixed_carries : (Outer.fixed R a).Carries := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
end Vrf.Vole
