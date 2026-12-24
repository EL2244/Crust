import SemiHonest.Decomposable.SmallTables

/-!
# Boolean functions of long inputs (Section 8.9)

A protocol with the oracle makes every part of the table with two rows and two columns decomposable. For a Boolean function this
leaves only the form `g x ⊕ h y`, as in the zero-one law of Chor and Kushilevitz. Alice then sends `g x`, and Bob sends `h y`.
-/

namespace SemiHonest
open Classical Cryptography Shared Filter Deterministic Communication.Protocol

/-- A decomposable table of four bits has an even number of ones. -/
theorem Decomposable.even {f : Bool → Bool → Bool} (h : Decomposable f) :
    f true true = (f true false ^^ (f false true ^^ f false false)) := by
  have whole {I I' : Set Bool} (union : I ∪ I' = .univ) :
      I = .univ ∨ I' = .univ ∨ (false ∈ I ∧ true ∈ I') ∨ (true ∈ I ∧ false ∈ I') := by
    simp only [Set.eq_univ_iff_forall, Bool.forall_bool, Set.mem_union] at union ⊢
    tauto
  have rows : ∀ a b c d : Bool, d ≠ b → c ≠ a → a = (b ^^ (c ^^ d)) := by decide
  have columns : ∀ a b c d : Bool, d ≠ c → b ≠ a → a = (b ^^ (c ^^ d)) := by decide
  suffices ∀ I J, DecomposableOn f I J → I = .univ → J = .univ →
      f true true = (f true false ^^ (f false true ^^ f false false)) from this _ _ h rfl rfl
  intro I J h
  induction h with
  | constant o same => rintro rfl rfl; simp [same _ trivial _ trivial]
  | rows safe _ _ ih ih' =>
    rintro union rfl
    obtain e | e | ⟨e, e'⟩ | ⟨e, e'⟩ := whole union
    exacts [ih e rfl, ih' e rfl, rows _ _ _ _ (safe _ e _ e' false trivial) (safe _ e _ e' true trivial),
      rows _ _ _ _ (safe _ e _ e' false trivial).symm (safe _ e _ e' true trivial).symm]
  | columns safe _ _ ih ih' =>
    rintro rfl union
    obtain e | e | ⟨e, e'⟩ | ⟨e, e'⟩ := whole union
    exacts [ih rfl e, ih' rfl e, columns _ _ _ _ (safe _ e _ e' false trivial) (safe _ e _ e' true trivial),
      columns _ _ _ _ (safe _ e _ e' false trivial).symm (safe _ e _ e' true trivial).symm]

theorem exists_perfect_xor {X Y : Type} (g : X → Bool) (h : Y → Bool) :
    ∃ P : Protocol X Y Bool Bool, P.Perfect (fun x y => g x ^^ h y) ∧ P.messages ≤ 5 :=
  CutsSafely.exists_perfect (T := .alice g fun a => .bob h fun b => .output (a ^^ b))
    ⟨by intros; rfl, by simp [transcript], by simp [transcript]⟩

theorem boolean_iff_xor : BooleanIffXor := fun X Y f hX hY => by
  refine ⟨fun ⟨P, performs⟩ => ?_, fun h => oracle_never_hurts _ _ _ _ _ ?_⟩
  · obtain ⟨R, -, perfect⟩ := (ComputesPrivately.of_performs performs).perfect_on_small hX hY
    filter_upwards [perfect _ (.const 4)] with κ perfect
    obtain ⟨x₀⟩ := (hX.1 κ).2
    obtain ⟨y₀⟩ := (hY.1 κ).2
    refine ⟨(f κ · y₀), fun y => f κ x₀ y ^^ f κ x₀ y₀, fun x y => ?_⟩
    obtain ⟨Q, perfect, -⟩ := perfect Bool Bool (cond · x x₀) (cond · y y₀) (by simp)
    exact Decomposable.even (perfect.decomposableOn _ _)
  · let Good κ := ∃ (g : X κ → Bool) (h : Y κ → Bool), ∀ x y, f κ x y = (g x ^^ h y)
    have each (κ) : ∃ Q : Protocol (X κ) (Y κ) Bool Bool, Q.messages ≤ 5 ∧
        Q.NoOracle ∧ Q.Secure (evaluation (f κ) (f κ)) 0 (if Good κ then 0 else 1) := by
      split_ifs with good
      · obtain ⟨g, h, e⟩ := good
        rw [show f κ = fun x y => g x ^^ h y from funext₂ e]
        exact (exists_perfect_xor g h).imp fun _ => And.symm
      · obtain ⟨Q, ⟨no, simA, simB, -⟩, few⟩ := exists_perfect_xor (fun _ : X κ => false) fun _ : Y κ => false
        exact ⟨Q, few, no, simA, simB, fun _ _ => ⟨.one, .one⟩⟩
    choose Q few secure using each
    exact ⟨Q, _, (PolyBounded.const 5).mono few, Negligible.zero.of_le (h.mono fun κ h => by simp [show Good κ from h]), secure⟩

end SemiHonest
