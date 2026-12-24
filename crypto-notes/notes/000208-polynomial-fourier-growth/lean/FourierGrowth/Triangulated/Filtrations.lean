import FourierGrowth.Triangulated.Classes
/-!
# Harder–Narasimhan filtrations

An object has such a filtration if it is built from pieces of strictly decreasing phase. Here `P φ` is the class of
the pieces of phase `φ`. This file has the ways to construct a filtration: by concatenation and by direct sums.
-/
namespace FourierGrowth
open CategoryTheory Limits Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The class P(φ₁) * ⋯ * P(φₛ). -/
def HasFactors (P : ℝ → ObjectProperty C) : List ℝ → ObjectProperty C
  | [], E => IsZero E
  | φ :: rest, E => ∃ X Y, IsExtension X E Y ∧ P φ X ∧ HasFactors P rest Y

/-- `E` is built from pieces of strictly decreasing phases, all of which lie in `I`. -/
def HasFiltration (P : ℝ → ObjectProperty C) (I : Set ℝ) (E : C) : Prop :=
  ∃ phases : List ℝ, phases.Pairwise (· > ·) ∧ (∀ φ ∈ phases, φ ∈ I) ∧ HasFactors P phases E

variable {P : ℝ → ObjectProperty C} {I J : Set ℝ} {φ : ℝ} {l l' : List ℝ} {X Y E E' A B : C}

namespace HasFactors

theorem congr (e : E ≅ E') : ∀ {l}, HasFactors P l E → HasFactors P l E'
  | [], zero => IsZero.of_iso zero e.symm
  | _ :: _, ⟨X, Y, t, rest⟩ => ⟨X, Y, t.congr (.refl X) e (.refl Y), rest⟩

theorem append [IsTriangulated C] (t : IsExtension X E Y) (hX : HasFactors P l X) (hY : HasFactors P l' Y) :
    HasFactors P (l ++ l') E := by
  induction l generalizing X E with
  | nil => exact hY.congr (t.isoRight hX).symm
  | cons φ l ih =>
    obtain ⟨A, B, t', hA, hB⟩ := hX
    obtain ⟨V, tA, tB⟩ := t'.regroup_right t
    exact ⟨A, V, tA, hA, ih tB hB⟩

variable [∀ φ, ExtClosed (P φ)]

/-- More phases can be listed, with zero as their pieces. -/
theorem sublist (h : HasFactors P l E) (sub : l.Sublist l') : HasFactors P l' E := by
  induction sub generalizing E with
  | slnil => exact h
  | cons _ _ ih => exact ⟨_, E, .zero_self E, ExtClosed.zero _ (isZero_zero C), ih h⟩
  | cons_cons _ _ ih =>
    obtain ⟨X, Y, t, hX, hY⟩ := h
    exact ⟨X, Y, t, hX, ih hY⟩

theorem sum : ∀ {l A B}, HasFactors P l A → HasFactors P l B → HasFactors P l (A ⊞ B)
  | [], _, _, hA, hB => (biprod_isZero_iff _ _).2 ⟨hA, hB⟩
  | _ :: _, _, _, ⟨X, _, t, hX, hY⟩, ⟨X', _, t', hX', hY'⟩ =>
    ⟨_, _, t.biprod t', ExtClosed.extension _ (.of_biprod X X') hX hX', sum hY hY'⟩

end HasFactors

namespace HasFiltration

theorem mono (h : HasFiltration P I E) (sub : I ⊆ J) : HasFiltration P J E :=
  h.imp fun _ ⟨sorted, mem, factors⟩ => ⟨sorted, fun φ hφ => sub (mem φ hφ), factors⟩

theorem congr (h : HasFiltration P I E) (e : E ≅ E') : HasFiltration P I E' :=
  h.imp fun _ ⟨sorted, mem, factors⟩ => ⟨sorted, mem, factors.congr e⟩

theorem zero (zero : IsZero E) : HasFiltration P I E := ⟨[], .nil, by simp, zero⟩

theorem single (hE : P φ E) (mem : φ ∈ I) : HasFiltration P I E :=
  ⟨[φ], by simp, by simpa, E, _, .self_zero E, hE, isZero_zero C⟩

/-- A direct sum of objects with filtrations has a filtration: use the same phases for both. -/
theorem sum [∀ φ, ExtClosed (P φ)] : HasFiltration P I A → HasFiltration P I B → HasFiltration P I (A ⊞ B) := by
  rintro ⟨l, sorted, mem, hA⟩ ⟨l', sorted', mem', hB⟩
  have both := (l ++ l').toFinset.sortedGT_sort.pairwise
  refine ⟨_, both, by simpa [or_imp, forall_and] using ⟨mem, mem'⟩, (hA.sublist ?_).sum (hB.sublist ?_)⟩
  · exact List.sublist_of_subperm_of_pairwise (sorted.nodup.subperm fun _ h => by simp [h]) sorted both
  · exact List.sublist_of_subperm_of_pairwise (sorted'.nodup.subperm fun _ h => by simp [h]) sorted' both

variable [IsTriangulated C]

/-- Two filtrations can be concatenated if all phases of the first exceed all phases of the second. -/
theorem append (t : IsExtension X E Y) (hX : HasFiltration P I X) (hY : HasFiltration P J Y)
    (apart : ∀ φ ∈ I, ∀ ψ ∈ J, ψ < φ) : HasFiltration P (I ∪ J) E := by
  obtain ⟨l, sorted, mem, hX⟩ := hX
  obtain ⟨l', sorted', mem', hY⟩ := hY
  exact ⟨l ++ l', List.pairwise_append.2 ⟨sorted, sorted', fun φ h ψ h' => apart φ (mem φ h) ψ (mem' ψ h')⟩,
    fun φ h => (List.mem_append.1 h).imp (mem φ) (mem' φ), hX.append t hY⟩

theorem append_Ioc {a b : ℝ} (t : IsExtension X E Y) (hX : HasFiltration P (Ioc φ b) X)
    (hY : HasFiltration P (Ioc a φ) Y) (lower : a ≤ φ) (upper : φ ≤ b) : HasFiltration P (Ioc a b) E :=
  (hX.append t hY fun _ high _ low => low.2.trans_lt high.1).mono <|
    union_subset (Ioc_subset_Ioc lower le_rfl) (Ioc_subset_Ioc le_rfl upper)

end HasFiltration

end FourierGrowth
