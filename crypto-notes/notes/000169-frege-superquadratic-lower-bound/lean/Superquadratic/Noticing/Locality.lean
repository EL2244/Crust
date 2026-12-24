import Superquadratic.Hiding.Buckets
import Superquadratic.Noticing.Flips
/-!
# Flips are local, and they preserve equations (Lemmas 10.2 and 10.3)

The windows grow by a factor of seven from each level to the next. So a flip at level t depends only on tiles within
distance ρ t, and on the lowest rows of λ₀.
-/
namespace Superquadratic

theorem negateOn_eq {V : Type} {A : Set (Atom V)} {a : Atom V → Bool} {α : Atom V} {c : Bool} (h : α ∈ A ↔ c ≠ a α) :
    negateOn A a α = c := by
  rw [negateOn]
  cases c <;> cases ha : a α <;> simp [h, ha]

namespace Scene
variable [Parameters] {S S' : Scene} {E : Expression Variable} {α : Atom Variable} {l l' : Labeling} {x : Site} {t : ℕ}

theorem value_congr {A A' : Set (Atom Variable)} (h : ∀ α ∈ E.atoms, α ∈ A ↔ α ∈ A') : S.value E A = S.value E A' :=
  Expression.eval_congr fun α hα => negateOn_congr (h α hα) rfl

theorem notices_congr (h : ∀ α ∈ E.atoms, S.Flips α l x ↔ S'.Flips α l' x) : S.Notices E l x ↔ S'.Notices E l' x :=
  exists_congr fun α => and_congr_right (h α)

/-- Two scenes differ only in tiles of λ₀ above the height h. -/
structure AgreeUpTo (h : ℕ) (S S' : Scene) : Prop where
  tables_eq : S.tables = S'.tables
  background_eq : S.background = S'.background
  tile_eq : ∀ y : Site, y.height.val ≤ h → tile S.planted y = tile S'.planted y

/-- **Lemma 10.2.** At level t, a base value is determined by the tiles of λ₀ up to height ρ t. Whether the atom flips at
(l, x) is determined by these and by the tiles of l within distance ρ t of x. -/
theorem locality (level : α.level ≤ t) (agree : AgreeUpTo (ρ t) S S') :
    S.base α = S'.base α ∧
      ∀ l l' (x : Site), (∀ y, x.dist y ≤ ρ t → tile l y = tile l' y) → (S.Flips α l x ↔ S'.Flips α l' x) := by
  induction α using Atom.induction generalizing t with
  | var v =>
    simp only [base_var, flips_var, agree.tables_eq, agree.background_eq, true_and]
    exact fun l l' x same => and_congr_right fun hv => by rw [assignment_insert_of_tile_eq hv (same x (by simp))]
  | bracket E ih =>
    have grow : 7 * ρ E.level ≤ ρ t := ρ_succ _ ▸ ρ_mono level
    have child (α) (hα : α ∈ E.atoms) := ih α hα (Expression.level_le_of_mem_atoms hα)
      ⟨agree.tables_eq, agree.background_eq, fun y hy => agree.tile_eq y (by omega)⟩
    have low_iff (α) (hα : α ∈ E.atoms) : α ∈ S.low E.level ↔ α ∈ S'.low E.level :=
      exists_congr fun y => and_congr_right fun hy => (child α hα).2 _ _ y fun z hz =>
        agree.tile_eq z (by have := y.height_le z; omega)
    have base_eq : S.value E (S.low E.level) = S'.value E (S'.low E.level) :=
      Expression.eval_congr fun α hα => negateOn_congr (low_iff α hα) (child α hα).1
    refine ⟨by rwa [base_bracket, base_bracket], fun l l' x same => ?_⟩
    have flips_iff (α) (hα : α ∈ E.atoms) (y) (hy : x.dist y ≤ 3 * ρ E.level) : S.Flips α l y ↔ S'.Flips α l' y :=
      (child α hα).2 _ _ y fun z hz => same z (by have := x.dist_triangle y z; omega)
    have window_eq : S.value E (S.low E.level ∪ S.near E.level l x) =
        S'.value E (S'.low E.level ∪ S'.near E.level l' x) :=
      Expression.eval_congr fun α hα => negateOn_congr
        (or_congr (low_iff α hα) (exists_congr fun y => and_congr_right (flips_iff α hα y))) (child α hα).1
    rw [flips_bracket, flips_bracket, base_eq, window_eq, notices_congr fun α hα => flips_iff α hα x (by simp)]

/-- Up to level s, a flip at x depends only on the tiles within distance R of x. -/
theorem flips_congr (level : α.level ≤ s) (same : ∀ y, x.dist y ≤ R → tile l y = tile l' y) :
    S.Flips α l x ↔ S.Flips α l' x :=
  (locality level ⟨rfl, rfl, fun _ _ => rfl⟩).2 l l' x fun y hy =>
    same y (by have := seven_mul_ρ_le_R le_rfl; omega)

/-- The atoms that flip somewhere when each site x is shown the labeling `shown x`. -/
def flipping (S : Scene) (shown : Site → Labeling) : Set (Atom Variable) := {α | ∃ x, S.Flips α (shown x) x}

/-- Applying the flips of a labeling to a variable is the same as adding the labeling to the background. -/
theorem negateOn_flipping_var (S : Scene) (l : Labeling) (v : Variable) :
    negateOn (S.flipping fun _ => l) S.base (.var v) = assignment S.tables (insert l S.background) v := by
  have flips_iff : (.var v ∈ S.flipping fun _ => l) ↔
      assignment S.tables (insert l S.background) v ≠ assignment S.tables S.background v := by
    refine ⟨fun ⟨_, flips⟩ => (flips_var.1 flips).2, fun changed => by_contra fun still => changed ?_⟩
    exact assignment_insert_of_miss (fun B hB _ => still ⟨B.site, flips_var.2 ⟨⟨B, hB, rfl⟩, changed⟩⟩) _
  exact negateOn_eq (by rwa [base_var])

/-- **Lemma 10.3.** Suppose that the window around each place that E notices adds to Low either nothing, or all the atoms
that flip anywhere. Then the flips at all the places together preserve the equation of [E]. -/
theorem equation_preserved (shown : Site → Labeling)
    (windows : ∀ x, S.Notices E (shown x) x →
      (∀ α ∈ E.atoms, α ∈ S.near E.level (shown x) x → α ∈ S.low E.level) ∨
      ∀ α ∈ E.atoms, α ∉ S.low E.level → (α ∈ S.near E.level (shown x) x ↔ α ∈ S.flipping shown)) :
    negateOn (S.flipping shown) S.base (.bracket E) = S.value E (S.low E.level ∪ S.flipping shown) := by
  have adds_nothing {A} (h : ∀ α ∈ E.atoms, α ∈ A → α ∈ S.low E.level) :
      S.value E (S.low E.level ∪ A) = S.value E (S.low E.level) :=
    value_congr fun α hα => or_iff_left_of_imp (h α hα)
  have adds_all {A} (h : ∀ α ∈ E.atoms, α ∉ S.low E.level → (α ∈ A ↔ α ∈ S.flipping shown)) :
      S.value E (S.low E.level ∪ A) = S.value E (S.low E.level ∪ S.flipping shown) :=
    value_congr fun α hα => by have := h α hα; simp only [Set.mem_union]; tauto
  suffices key : .bracket E ∈ S.flipping shown ↔
      S.value E (S.low E.level ∪ S.flipping shown) ≠ S.value E (S.low E.level) from
    negateOn_eq (by rwa [base_bracket])
  constructor
  · rintro ⟨x, flips⟩
    obtain ⟨notices, changed⟩ := flips_bracket.1 flips
    obtain nothing | everything := windows x notices
    · exact (changed (adds_nothing nothing)).elim
    · rwa [← adds_all everything]
  · -- If the value changes, then some atom outside Low flips, and the window around that flip adds everything.
    refine fun changed => by_contra fun still => changed (adds_nothing ?_)
    rintro α hα ⟨x, flips⟩
    obtain nothing | everything := windows x ⟨α, hα, flips⟩
    · exact nothing α hα ⟨x, by simp, flips⟩
    · exact (still ⟨x, flips_bracket.2 ⟨⟨α, hα, flips⟩, by rwa [adds_all everything]⟩⟩).elim

end Scene
end Superquadratic
