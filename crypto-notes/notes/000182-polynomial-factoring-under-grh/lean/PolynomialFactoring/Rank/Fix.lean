import PolynomialFactoring.Rank.Blocks

/-!
# Fixing a tuple of points

`M.fix W` is the coloring over `W`. It is a coloring with the same constants, so nothing is lost however often this is
done, as long as the depth lasts. To fix an object, fix one of its codes.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C β : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] {h l : ℕ}

/-- Every class of `M'` lies in a class of `M`. -/
def Refines (M' M : Coloring Ω) : Prop := ∀ ⦃ι : Type⦄ ⦃u v : ι → Ω⦄, M'.Rel u v → M.Rel u v

variable {M M' M'' : Coloring Ω} {a a' : A} {b : B}

theorem Refines.trans (h : M''.Refines M') (k : M'.Refines M) : M''.Refines M := fun _ _ _ r => k (h r)

theorem Refines.short (finer : M'.Refines M) (h : ℕ) (A : Type) [Coding Ω A] [short : M.Short h A] : M'.Short h A :=
  ⟨short.len_le, fun r => short.invariant (finer r)⟩

theorem Refines.same (finer : M'.Refines M) : M'.Same a a' → M.Same a a' :=
  fun ⟨_, _, _, r, within⟩ => ⟨_, _, _, finer r, within⟩

theorem Refines.invariant (finer : M'.Refines M) {f : A → β} (h : M.Invariant b f) : M'.Invariant b f :=
  fun _ _ same => h (finer.same same)

theorem Refines.invariantMap (finer : M'.Refines M) {f : A → C} (h : M.InvariantMap b f) : M'.InvariantMap b f :=
  ⟨finer.invariant h.graph⟩

theorem Refines.determines (finer : M'.Refines M) (h : M.Determines b a) : M'.Determines b a :=
  ⟨fun _ same => h.eq (finer.same same)⟩

variable (M) (W : Fin l → Ω) [M.Short 0 (Fin l → Ω)] (deep : 0 < M.depth)

/-- The coloring over the short tuple `W`. -/
def fix : Coloring Ω where
  Rel := M.Rel.given W
  depth := M.depth - 1
  staysRegular := by
    have stays := M.staysRegular
    rw [← Nat.sub_add_cancel deep] at stays
    exact stays.2 l (M.len_le (Fin l → Ω)) W
  le_slack := M.le_slack

theorem depth_fix : (M.fix W deep).depth + 1 = M.depth := Nat.sub_add_cancel deep

theorem fix_refines : (M.fix W deep).Refines M := fun _ _ _ r => M.regular.parts r Sum.inr

variable {M W deep}

instance Short.fix [M.Short h A] : (M.fix W deep).Short h A := (M.fix_refines W deep).short h A

theorem same_fix : (M.fix W deep).Same a a' ↔ M.Same (a, W) (a', W) := by
  constructor
  · rintro ⟨_, x, y, r, π, codes⟩
    exact ⟨_, Sum.elim W x, Sum.elim W y, r, within_pair.2 ⟨⟨.inr ∘ π, codes⟩, .inl, rfl, rfl⟩⟩
  · rintro ⟨_, x, y, r, within⟩
    obtain ⟨first, ρ, hx, hy⟩ := within_pair.1 within
    exact ⟨_, x, y, rel_of_entries (M := M) r
      (Sum.rec (fun i => ⟨ρ i, congrFun hx i, congrFun hy i⟩) fun i => ⟨i, rfl, rfl⟩), first⟩

theorem same_over_fix : (M.fix W deep).Same (a, b) (a', b) ↔ M.Same (a, b, W) (a', b, W) :=
  same_fix.trans ⟨fun h => by rearrange h, fun h => by rearrange h⟩

theorem invariant_fix {f : A → β} : (M.fix W deep).Invariant b f ↔ M.Invariant (b, W) f := by
  simp only [Invariant, same_over_fix]

theorem determines_fix : (M.fix W deep).Determines b a ↔ M.Determines (b, W) a :=
  ⟨fun h => ⟨fun _ same => h.eq (same_over_fix.2 same)⟩, fun h => ⟨fun _ same => h.eq (same_over_fix.1 same)⟩⟩

theorem rk_fix : (M.fix W deep).rk a b = M.rk a (b, W) := by simp only [rk, dim, same_over_fix]

theorem rank_fix : (M.fix W deep).rank a = M.rk a W := by
  have (a' : A) : M.Same (a, (), W) (a', (), W) ↔ M.Same (a, W) (a', W) :=
    ⟨fun h => by rearrange h, fun h => by rearrange h⟩
  simp only [rank, rk, dim, same_over_fix, this]

end PolynomialFactoring.Coloring
