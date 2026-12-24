import OwnKey.Definitions
import Shared.Complexity.Circuit.Boolean

/-! # Rules for the depth of formulas -/

namespace OwnKey.HasDepth
open Complexity Cryptography

variable {μ n d e : ℕ} {f g : Str n → F2} {G : Str μ → Str n}

theorem congr (h : HasDepth f d) (same : ∀ x, g x = f x) : HasDepth g d := (funext same : g = f) ▸ h

theorem mono (h : HasDepth f d) (le : d ≤ e) : HasDepth f e := by
  induction h generalizing e with
  | input j => exact .input j
  | const b => exact .const b
  | gate op _ _ left right =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact .gate op (left (by omega)) (right (by omega))

/-- Substituting formulas of depth e for the inputs adds e to the depth. -/
theorem comp (h : HasDepth f d) (inner : ∀ j, HasDepth (fun x => G x j) e) : HasDepth (fun x => f (G x)) (e + d) := by
  induction h with
  | input j => exact (inner j).mono (Nat.le_add_right ..)
  | const b => exact .const b
  | gate op _ _ left right => exact .gate op left right

/-- An input bit or a constant has any depth. -/
theorem of_isProj (h : IsProj f) : HasDepth f d := by
  rcases h () with ⟨j, same⟩ | ⟨b, same⟩
  · exact (input j.1).congr fun x => (congrFun same x).symm
  · exact (const b).congr fun x => (congrFun same x).symm

/-- Rearranging the inputs, or fixing some of them, leaves the depth as it is. -/
theorem comp_proj (h : HasDepth f d) (inner : IsProj G) : HasDepth (fun x => f (G x)) d :=
  (h.comp (e := 0) fun j => of_isProj ((IsProj.apply j).comp inner)).mono (Nat.zero_add d).le

/-- A formula of depth d has fewer than 2^d gates. -/
theorem hasCirc (h : HasDepth f d) : HasCirc f (2 ^ d - 1) := by
  induction h with
  | input j => exact (IsProj.apply j).hasCirc
  | const b => exact (IsProj.const b).hasCirc
  | @gate op _ _ d _ _ left right => exact (left.op op right).mono (by have := d.two_pow_pos; rw [pow_succ]; omega)

/-- So a shallow function has polynomial size. -/
theorem hasCirc_pow {c : ℕ} (h : HasDepth f (c * n.log2)) (pos : 0 < n) : HasCirc f (n ^ c) :=
  h.hasCirc.mono <| (Nat.sub_le ..).trans <| by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.log2_self_le pos.ne') c

end OwnKey.HasDepth
