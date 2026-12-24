import ShallowCiphers.Background.Basic
import ShallowCiphers.Definitions.BranchingPrograms
import BlockCiphers.Standard.Translation.Foundations
import Foundations.Program.Closure

/-! # Rules for branching programs

The rules of Section 7.1 are proved in *Three XORs*, where a program is given by the set of the functions at its nodes. -/

noncomputable section
namespace ShallowCiphers
open Complexity
open BlockCiphers.Standard (SameBits)

variable {α β : Type} [Bits α] [Bits β] {f g : α → F2} {B B' : ℕ}

theorem hasProgram_iff [Pke.Bits α] [SameBits α] : HasProgram f B ↔ Pke.HasProg f B := by
  have isAffine_iff {l : α → F2} : Pke.IsAffine l ↔ l ∈ Submodule.span F2 (inputs α) := by
    rw [Pke.isAffine_iff_mem_span, show Pke.inputs α = inputs α from congrArg (· ∪ _) SameBits.range_eq]
  constructor
  · rintro ⟨p, label, affine, first, next, rfl⟩
    have nodes (i : ℕ) (le : i ≤ B) : ∃ N, Pke.Nodes (Pke.inputs α) i N ∧ ∀ j ≤ i, p j ∈ N := by
      induction i with
      | zero => exact ⟨_, .start, by simpa using first⟩
      | succ i ih =>
        obtain ⟨N, nodes, earlier⟩ := ih (by omega)
        refine ⟨insert (p (i + 1)) N, nodes.node ?_, fun j le => (Nat.of_le_succ le).symm.imp (congrArg p) (earlier j)⟩
        rw [next i le]
        exact Submodule.sum_mem _ fun j mem => (isAffine_iff.2 (affine i j)).mul_mem_nextNodes
          (Submodule.subset_span (earlier j (Finset.mem_Iic.1 mem)))
    obtain ⟨N, nodes, all⟩ := nodes B le_rfl
    exact ⟨B, le_rfl, N, nodes, all B le_rfl⟩
  · intro program
    obtain ⟨label, affine, computes⟩ := Pke.hasProg_iff_pathSum.1 program
    let node := Fin.ofNat (B + 1)
    refine ⟨fun i x => Pke.nodeSum (label · · x) (node i), fun i j => label (node j) (node (i + 1)),
      fun _ _ => isAffine_iff.1 (affine _ _), funext fun _ => Pke.nodeSum_zero _, fun i lt => funext fun x => ?_,
      funext fun x => by simp [node, computes, Pke.pathSum]⟩
    have place : (node (i + 1)).val = i + 1 := Nat.mod_eq_of_lt (by omega)
    have earlier : Finset.Iic i = (Finset.Iio (node (i + 1))).map Fin.valEmbedding := by
      rw [Fin.map_valEmbedding_Iio, place, Finset.Iio_add_one_eq_Iic]
    refine (Pke.nodeSum_of_ne _ (Fin.ne_of_val_ne (by simp [place]))).trans ?_
    rw [Finset.sum_apply, earlier, Finset.sum_map]
    simp [node]

/-- The same positions and bits, for the rules of *Three XORs*. -/
private abbrev sameBits (α : Type) [Bits α] : Pke.Bits α := ⟨Idx α, bit⟩

private theorem hasProgram_iff' : HasProgram f B ↔ @Pke.HasProg α (sameBits α) f B :=
  let _ := sameBits α
  have : SameBits α := ⟨rfl⟩
  hasProgram_iff

namespace HasProgram
attribute [local instance low] sameBits

theorem congr (h : HasProgram f B) (same : ∀ x, g x = f x) : HasProgram g B := by rwa [funext same]

theorem mono (h : HasProgram f B) (le : B ≤ B') : HasProgram f B' := hasProgram_iff'.2 ((hasProgram_iff'.1 h).mono le)

theorem of_proj (h : IsProj f) : HasProgram f 1 := hasProgram_iff'.2 (Pke.IsProj.isAffine (f := f) h).hasProg

theorem comp_proj {e : β → α} (h : HasProgram f B) (free : IsProj e) : HasProgram (fun x => f (e x)) B :=
  hasProgram_iff'.2 ((hasProgram_iff'.1 h).comp_affine (Pke.IsProj.isAffine free))

theorem add_const (h : HasProgram f B) (c : F2) : HasProgram (fun x => f x + c) (B + 1) :=
  hasProgram_iff'.2 ((hasProgram_iff'.1 h).add_const c)

theorem add (hf : HasProgram f B) (hg : HasProgram g B') : HasProgram (fun x => f x + g x) (B + B' + 1) :=
  hasProgram_iff'.2 ((hasProgram_iff'.1 hf).add (hasProgram_iff'.1 hg))

theorem mul (hf : HasProgram f B) (hg : HasProgram g B') : HasProgram (fun x => f x * g x) (B + B') :=
  hasProgram_iff'.2 ((hasProgram_iff'.1 hf).mul (hasProgram_iff'.1 hg))

end HasProgram
end ShallowCiphers
