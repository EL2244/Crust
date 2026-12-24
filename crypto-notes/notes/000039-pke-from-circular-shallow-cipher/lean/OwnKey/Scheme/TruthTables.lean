import BlockCiphers.Definitions.Scheme
import Bridges.ThreeXors.Circuits
import OwnKey.Scheme.NaturalProperties

/-! # The natural properties of the companion paper (note 000023)

Its formalization writes a formula as a tree, and a truth table as the string of the values on the list `bits μ` of all
inputs. Its natural properties are natural properties in our sense too. -/

namespace OwnKey
open Complexity Cryptography Filter Bridges

variable {μ d : ℕ}

private theorem exists_formula {f : Str μ → F2} (h : HasDepth f d) :
    ∃ φ : ThreeXors.Formula (Fin μ), φ.depth ≤ d ∧ ∀ x, f x = φ.val x := by
  induction h with
  | input j => exact ⟨.var j, Nat.zero_le _, fun _ => rfl⟩
  | const b => exact ⟨.const b, Nat.zero_le _, fun _ => rfl⟩
  | gate op _ _ first second =>
    obtain ⟨φ, φ_depth, φ_val⟩ := first
    obtain ⟨ψ, ψ_depth, ψ_val⟩ := second
    exact ⟨.gate op φ ψ, Nat.succ_le_succ (Nat.max_le.2 ⟨φ_depth, ψ_depth⟩), fun x => congrArg₂ op (φ_val x) (ψ_val x)⟩

private theorem nodup_tuples {α : Type} {l : List α} (distinct : l.Nodup) : ∀ n, (ThreeXors.tuples l n).Nodup
  | 0 => List.pairwise_singleton ..
  | n + 1 => by
    simp only [ThreeXors.tuples, List.Nodup, List.pairwise_flatMap, List.pairwise_map, List.forall_mem_map, snoc_eq,
      ne_eq, Fin.snoc_inj]
    exact ⟨fun _ _ => distinct.imp fun ne same => ne same.2,
      (nodup_tuples distinct n).imp fun ne _ _ _ _ same => ne same.1⟩

theorem naturalProperty_of_existsAt (h : NaturalProperties.ExistsAt μ d (2 ^ μ)) : NaturalProperty μ d := by
  obtain ⟨A, size, accepts, rejects⟩ := h
  let D (z : Str (ThreeXors.bits μ).length) : F2 := A z ()
  let input (j : Fin (ThreeXors.bits μ).length) : Str μ := (ThreeXors.bits μ)[j]
  have distinct : Function.Injective input :=
    (List.nodup_iff_injective_get (l := ThreeXors.bits μ)).1 (nodup_tuples (by decide) μ)
  refine ⟨fun f => D fun j => f (input j), ((hasCircuit_unit_iff D).1 size).comp_proj (by fun_prop), ?_, ?_⟩
  · rw [pr_unif_comp (law_restrict distinct) (D · = 1), ← (describes_bits _).prob_eq]
    exact le_trans (by norm_num) ((Rat.cast_le (K := ℝ)).2 accepts)
  · intro f shallow
    obtain ⟨φ, depth, same⟩ := exists_formula shallow
    exact (congrArg D (funext fun j => same (input j))).trans (rejects φ depth)

/-- So our first requirement implies that of the companion paper. -/
theorem not_existAgainstNC1 (no_property : ¬NaturalPropertiesExist) : ¬NaturalProperties.ExistAgainstNC1 :=
  fun natural => no_property fun c => (frequently_atTop.2 (natural c)).mono fun _ property =>
    (naturalProperty_of_existsAt property).mono (Nat.le_add_right ..)

end OwnKey
