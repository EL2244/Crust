import EitherKEM.Circuits.Transform
/-!
# Circuits for the elementary notions of ShannonKEM

Inner products, binary numbers and tables.
-/
noncomputable section
namespace EitherKEM.Circuits.Shannon
open Finset
open Complexity (HasCirc IsProj)
open ShannonKEM (Bit Bits flat toNumber)
variable {α ι : Type} [Wired α] [Fintype ι] {s m n : ℕ}

theorem hasCirc_add_dot {u : α → Bit} {v w : α → Bits ι} (hu : IsProj u) (hv : IsProj v) (hw : IsProj w) :
    HasCirc (fun x => u x + v x ⬝ᵥ w x) (2 * Fintype.card ι + 1) :=
  have product := HasCirc.sum univ fun i _ => IsProj.op (· * ·) (isProj_at hv i) (isProj_at hw i)
  ((hu.hasCirc (s := 0)).add product).mono (by simp [mul_comm])

theorem hasNumber_toNumber {S : α → ℕ → Bit} (h : ∀ p, IsProj (S · p)) (n : ℕ) :
    HasNumber n (fun x => toNumber (S x) n) 0 :=
  (HasNumber.wires (.pi fun i : Fin n => h i)).weaken le_rfl le_rfl fun _ => sum_range _

theorem hasNumber_bit {u : α → Bit} (h : IsProj u) : HasNumber 1 (fun x => (u x).val) 0 := by
  simpa [toNumber] using hasNumber_toNumber (fun _ => h) 1

theorem isProj_uncurry {κ : Type} [Finite κ] : IsProj fun (T : ι → Bits κ) (p : ι × κ) => T p.1 p.2 :=
  .pi fun p => isProj_at (isProj_at .id p.1) p.2

theorem isProj_flat {T : α → Fin n → Fin m → Bit} (h : IsProj T) (p : ℕ) : IsProj fun x => flat (T x) p := by
  unfold flat
  split_ifs
  exacts [isProj_at (isProj_at h _) _, .const _]

end EitherKEM.Circuits.Shannon
