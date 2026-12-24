import Superquadratic.Noticing.Locality
/-!
# Flips add up to the effect of the whole decoy (Lemma 10.4)

If all the flips of a node's inputs lie close together, they fall inside one window, and the edge of the window is
invisible. The node then flips exactly when the whole decoy changes it. This is what lets Khrapchenko's bound, which is
about whole decoys, say something about flips.
-/
namespace Superquadratic
variable [Parameters]

/-- Some bucket receives a tile from both labelings. -/
def Collides (l l' : Labeling) : Prop := ∃ B, SendsTo l B ∧ SendsTo l' B

namespace Scene
variable (S : Scene) (δ : Labeling)

/-- The scene with δ added to the background. -/
noncomputable def add : Scene := ⟨S.tables, insert δ S.background, S.planted⟩

/-- E notices a place of δ, and also a distant place of δ or a place of λ₀ a little above the bottom. -/
def Tears (E : Expression Variable) : Prop :=
  ∃ x y : Site, (3 * ρ E.level < x.dist y ∧ S.Notices E δ x ∧ S.Notices E δ y) ∨
    (3 * ρ E.level < y.height.val ∧ y.height.val ≤ R) ∧ S.Notices E δ x ∧ S.Notices E S.planted y

/-- The flips of the atom at the places of δ tell what adding the whole of δ does to it. -/
structure Predicts (α : Atom Variable) : Prop where
  /-- (a) The base value changes exactly if the atom flips at some place of δ. -/
  base_add : (S.add δ).base α = negateOn (S.flipping fun _ => δ) S.base α
  /-- (b) Its flips at the low places of λ₀ stay the same, -/
  flips_add : ∀ x : Site, x.height.val + ρ α.level ≤ R → ((S.add δ).Flips α S.planted x ↔ S.Flips α S.planted x)
  /-- and if there is such a flip, then the atom flips at no place of δ. -/
  not_both : ∀ x : Site, x.height.val + ρ α.level ≤ R → S.Flips α S.planted x → α ∉ S.flipping fun _ => δ

variable {S δ} {E : Expression Variable}

/-- The bucket of a variable receives a tile from at most one of δ and λ₀. -/
theorem predicts_var (free : ¬Collides δ S.planted) (v : Variable) : S.Predicts δ (.var v) := by
  have base_add := (base_var (S := S.add δ)).trans (S.negateOn_flipping_var δ v).symm
  by_cases miss : ∀ B, v.bucket = some B → ¬SendsTo δ B
  · have same := assignment_insert_of_miss (T := S.tables) miss
    exact ⟨base_add, by simp [add, flips_var, Finset.insert_comm S.planted δ, same], by simp [flips_var, flipping, same]⟩
  · push Not at miss
    obtain ⟨B, hB, sends⟩ := miss
    have same := assignment_insert_of_miss (T := S.tables) (l := S.planted) (v := v) fun B' hB' sends' =>
      free ⟨B, sends, Option.some.inj (hB'.symm.trans hB) ▸ sends'⟩
    exact ⟨base_add, by simp [add, flips_var, same], by simp [flips_var, same]⟩

/-- The atoms that flip at a place of λ₀ in the region U. -/
def plantedFlips (S : Scene) (U : Site → Prop) : Set (Atom Variable) := {α | ∃ y, U y ∧ S.Flips α S.planted y}

theorem low_union_near_planted (S : Scene) (t : ℕ) (x : Site) :
    S.low t ∪ S.near t S.planted x = S.plantedFlips fun y => y.height.val ≤ 6 * ρ t ∨ x.dist y ≤ 3 * ρ t := by
  ext α
  simp only [low, near, plantedFlips, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

/-- **Equation (10.1).** Values in the enlarged scene are values in the old one with the flips on δ applied as well. -/
theorem value_add (children : ∀ α ∈ E.atoms, S.Predicts δ α) (U : Site → Prop)
    (low : ∀ y, U y → y.height.val + ρ E.level ≤ R) :
    (S.add δ).value E ((S.add δ).plantedFlips U) = S.value E (S.plantedFlips U ∪ S.flipping fun _ => δ) := by
  refine Expression.eval_congr fun α hα => ?_
  have low' (y) (hy : U y) : y.height.val + ρ α.level ≤ R :=
    (Nat.add_le_add_left (ρ_mono (Expression.level_le_of_mem_atoms hα)) _).trans (low y hy)
  have same : α ∈ (S.add δ).plantedFlips U ↔ α ∈ S.plantedFlips U :=
    exists_congr fun y => and_congr_right fun hy => (children α hα).flips_add y (low' y hy)
  have disjoint : α ∈ S.plantedFlips U → α ∉ S.flipping fun _ => δ :=
    fun ⟨y, hy, flips⟩ => (children α hα).not_both y (low' y hy) flips
  by_cases h : α ∈ S.plantedFlips U
  · simp [negateOn, same, (children α hα).base_add, h, disjoint h]
  · rw [negateOn, ite_eq_right (mt same.1 h), (children α hα).base_add]
    exact negateOn_congr (or_iff_right h).symm rfl

theorem predicts_bracket (level : E.level ≤ s) (whole : ¬S.Tears δ E) (children : ∀ α ∈ E.atoms, S.Predicts δ α) :
    S.Predicts δ (.bracket E) := by
  have room := seven_mul_ρ_le_R level
  have radius : ρ (Atom.bracket E).level = 7 * ρ E.level := ρ_succ _
  -- At the very bottom the window adds nothing to Low, so a bracket can flip on λ₀ only higher up.
  have high {S : Scene} {x : Site} (flips : S.Flips (.bracket E) S.planted x) : 3 * ρ E.level < x.height.val :=
    by_contra fun low => (flips_bracket.1 flips).2 <| value_congr fun α _ => or_iff_left_of_imp
      fun ⟨y, hy, h⟩ => ⟨y, by have := x.height_le y; omega, h⟩
  -- If E notices λ₀ there, then it does not notice δ, for otherwise δ would tear it.
  have blind {x : Site} (hx : 3 * ρ E.level < x.height.val ∧ x.height.val ≤ R) (notices : S.Notices E S.planted x) (y) :
      ¬S.Notices E δ y := fun h => whole ⟨y, x, .inr ⟨hx, h, notices⟩⟩
  refine ⟨?_, fun x hx => ?_, fun x hx flips ⟨y, flips'⟩ => ?_⟩
  · rw [base_bracket, equation_preserved]
    · exact value_add children (·.height.val ≤ 6 * ρ E.level) fun y hy => by omega
    · -- Since E is not torn, the window around any place that it notices holds all the flips on δ.
      refine fun x notices => .inr fun α hα _ => ⟨fun ⟨y, _, h⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨y, ?_, h⟩⟩
      exact not_lt.1 fun far => whole ⟨x, y, .inl ⟨far, notices, α, hα, h⟩⟩
  · have notices_iff : (S.add δ).Notices E S.planted x ↔ S.Notices E S.planted x :=
      notices_congr fun α hα => (children α hα).flips_add x
        (by have := ρ_mono (Expression.level_le_of_mem_atoms hα); omega)
    by_cases above : 3 * ρ E.level < x.height.val
    swap
    · exact iff_of_false (fun h => above (high (S := S.add δ) h)) fun h => above (high h)
    rw [flips_bracket, flips_bracket, notices_iff]
    refine and_congr_right fun notices => ?_
    have same (U : Site → Prop) (low : ∀ y, U y → y.height.val + ρ E.level ≤ R) :
        (S.add δ).value E ((S.add δ).plantedFlips U) = S.value E (S.plantedFlips U) :=
      (value_add children U low).trans <| value_congr fun α hα =>
        or_iff_left fun ⟨y, h⟩ => blind ⟨above, by omega⟩ notices y ⟨α, hα, h⟩
    refine not_congr (Eq.congr ?_ (same (·.height.val ≤ 6 * ρ E.level) fun y hy => by omega))
    rw [low_union_near_planted S, ← same _ fun y hy => by have := x.height_le y; omega]
    exact congrArg _ (low_union_near_planted (S.add δ) _ x)
  · exact blind ⟨high flips, by omega⟩ (flips_bracket.1 flips).1 y (flips_bracket.1 flips').1

/-- **Lemma 10.4.** If δ does not collide with λ₀ and tears no bracket in an atom, then adding δ to the background changes
the base value of the atom exactly if the atom flips at some place of δ. -/
theorem whole_decoy {α : Atom Variable} (free : ¬Collides δ S.planted) (level : α.level ≤ s)
    (whole : ∀ F ∈ α.enclosed, ¬S.Tears δ F) : S.Predicts δ α := by
  induction α using Atom.induction with
  | var v => exact predicts_var free v
  | bracket E ih =>
    have level : E.level ≤ s := Nat.le_of_succ_le level
    refine predicts_bracket level (whole E (Finset.mem_insert_self _ _)) fun α hα => ?_
    exact ih α hα ((Expression.level_le_of_mem_atoms hα).trans level) fun F hF =>
      whole F (Finset.mem_insert_of_mem (Expression.mem_enclosed_iff.2 ⟨α, hα, hF⟩))

end Scene
end Superquadratic
