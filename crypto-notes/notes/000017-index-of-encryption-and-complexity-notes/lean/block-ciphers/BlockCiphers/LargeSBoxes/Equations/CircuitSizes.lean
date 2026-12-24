import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! Small circuits compute the tag and the inverse of an S-box from its table. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

theorem mc_succ {u R : ℕ} (S : SBox u) (x : Fin (R + 1) → V u) : cbcChain S x = S (cbcChain S (fun i : Fin R => x i.castSucc) + x (Fin.last R)) := by
  unfold cbcChain
  rw [Fin.foldl_succ_last]

theorem mc_cbc (u : ℕ) : ∀ R, HasCirc (fun p : SBox u × (Fin R → V u) => cbcChain p.1 p.2) (R * (2 ^ u * (u + 2 * u) + u))
  | 0 => ((IsProj.const (0 : V u)).hasCirc).congr fun p => by unfold cbcChain; rw [Fin.foldl_zero]
  | R + 1 => by
    have l : len (V u) = u := by simp
    have c : Fintype.card (V u) = 2 ^ u := by simp
    have pj : IsProj fun p : SBox u × (Fin (R + 1) → V u) => ((p.1, fun i => p.2 i.castSucc) : SBox u × (Fin R → V u)) := by fun_prop
    have a := ((mc_cbc u R).comp_proj pj).add (IsProj.hasCirc (s := 0) (f := fun p : SBox u × (Fin (R + 1) → V u) => p.2 (Fin.last R)) (by fun_prop))
    have b := HasCirc.lookup (IsProj.hasCirc (s := 0) (f := fun p : SBox u × (Fin (R + 1) → V u) => p.1) (by fun_prop)) a
    rw [l, c] at b
    refine (b.congr fun p => mc_succ p.1 p.2).mono ?_
    rw [Nat.add_mul R 1]; omega

theorem mc_inv (u : ℕ) : HasCirc (inverseTable (u := u)) (2 ^ u * (2 ^ u * (2 ^ u * (u + 2 * u) + u))) := by
  have l : len (V u) = u := by simp
  have c : Fintype.card (V u) = 2 ^ u := by simp
  have tb (g : V u → V u) (e : V u) : HasCirc (fun T : SBox u => g (T e)) (2 ^ u * (u + 2 * u)) := by
    have t := HasCirc.table g
    rw [l, c] at t
    exact t.comp_proj (IsProj.apply (δ := fun _ : V u => V u) e)
  have one (x : V u) : HasCirc (fun T : SBox u => inverseTable T x) (2 ^ u * (2 ^ u * (u + 2 * u) + u)) := by
    have t := HasCirc.sum Finset.univ fun (e : V u) _ => tb (fun v => if v = x then e else 0) e
    rw [l, Finset.card_univ, c] at t
    exact t
  have all := HasCirc.pi_const (δ := fun _ : V u => V u) (f := inverseTable (u := u)) one
  rwa [c] at all

theorem circuitSizeStep : CircuitSizeStep := ⟨4, fun u R τ hu hR => by
  have h1 : u ≤ 2 ^ τ := hu.trans Nat.lt_two_pow_self.le
  have h2 : 2 ^ u ≤ 2 ^ τ := Nat.pow_le_pow_right two_pos hu
  have p0 := Nat.two_pow_pos τ
  have e : 2 ^ (4 * τ + 4) = 4 * (2 ^ τ * (2 ^ τ * (2 ^ τ * (4 * 2 ^ τ)))) := by ring
  have a0 : 2 ^ u * (u + 2 * u) + u ≤ 2 ^ τ * (4 * 2 ^ τ) := by
    have x : 2 ^ u * (u + 2 * u) ≤ 2 ^ τ * (3 * 2 ^ τ) := Nat.mul_le_mul h2 (by omega)
    have y : 2 ^ τ ≤ 2 ^ τ * 2 ^ τ := Nat.le_mul_of_pos_right _ p0
    have z : 2 ^ τ * (4 * 2 ^ τ) = 2 ^ τ * (3 * 2 ^ τ) + 2 ^ τ * 2 ^ τ := by ring
    omega
  have a1 := (mc_cbc u R).mono ((Nat.mul_le_mul hR a0).trans (Nat.le_mul_of_pos_left _ p0))
  have a2 := (mc_inv u).mono (Nat.mul_le_mul h2 (Nat.mul_le_mul h2 a0))
  have a3 := a1.comp ((a2.comp_proj (f := fun p : SBox u × (Fin R → V u) => p.1) IsProj.id.fst).prodMk
    (IsProj.hasCirc (s := 0) (f := fun p : SBox u × (Fin R → V u) => p.2) IsProj.id.snd))
  rw [e]
  exact ⟨a1.mono (by omega), a2.mono (by omega), HasCirc.mono (f := backwardChain u R) a3 (by omega)⟩⟩

end BlockCiphers.LargeSBoxes
