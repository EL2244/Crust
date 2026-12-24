import Seal.Gates
import Validator.ValidatorParts.Tab
/-! The 28 symbols over any commutative ring: images under ring maps, degrees. -/
open Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ByteValidator
abbrev Ix := Fin 5 × Fin 5 × Fin 64
def ixN (n : Ix) : ℕ := 64 * (n.1 + 5 * n.2.1) + n.2.2
def nIx (n : ℕ) : Ix := (Fin.ofNat 5 (n / 64), Fin.ofNat 5 (n / 320), Fin.ofNat 64 n)
theorem ixN_lt (n : Ix) : ixN n < 1600 := by unfold ixN; omega
theorem nIx_ixN (n : Ix) : nIx (ixN n) = n := by
  obtain ⟨x, y, z⟩ := n
  simp only [nIx, ixN, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]; omega
theorem ixN_nIx {n} (h : n < 1600) : ixN (nIx n) = n := by simp only [nIx, ixN, Fin.val_ofNat]; omega
variable {R R' : Type} [CommRing R] [CommRing R'] (kp : Seal.Kp (Fin 5 × Fin 64)) (ze x c : ℕ → R)
/-- Add the constants c (64j + z) on lane 0. -/
def addRc (j : ℕ) (S : Ix → R) (n : Ix) : R := S n + if n.1 = 0 ∧ n.2.1 = 0 then c (64 * j + n.2.2) else 0
def rnd (S : Ix → R) : Ix → R := Seal.chi (Seal.lin kp.L.toLinearMap S)
def fwd : Ix → R := addRc c 2 (rnd kp (addRc c 1 (rnd kp (addRc c 0 fun n => x (ixN n)))))
def bwd (n : ℕ) : R := kp.Bk (fun n => x (ixN n)) (nIx n)
/-- The views of ByteValidator.plane, at entry n. -/
def view (n : ℕ) : ℕ → R
  | 0 => x n
  | 1 => Seal.lin kp.L.toLinearMap (fwd kp x c) (nIx n)
  | 2 => Seal.chiInv (fun n => x (ixN n)) (nIx n)
  | 3 => bwd kp x n
  | 4 => fwd kp x c (nIx n)
  | 5 => x 1663 * (bwd kp x n + bwd kp x (512 + n))
  | 6 => x 1662 * (bwd kp x n + bwd kp x (256 + n))
  | 7 => x 1663 * x 1662
  | _ + 8 => x n * x (512 + n)
def pk (l z : ℕ) : R := ∑ u ∈ range 8, ze u * x (64 * (l + u) + z)
def pl (y u z : ℕ) : R := (plane y u).elim 0 fun p => view kp x c (64 * p.2 + z) p.1
def symz (y z : ℕ) : R := if y < 26 then ∑ u ∈ range 8, ze u * pl kp x c y u z else pk ze x (8 * (y - 26)) z +
  (∑ t ∈ range 64, if Nat.testBit 0x9aab6c1b40100401 t then ze (t % 8) * x (64 * (8 * (y - 26) + t / 8) + z) else 0) * pk ze x (8 - 8 * (y - 26)) z
/-- Part v < 4 of symbol y. -/
def Sym (y v : ℕ) : R := ∑ j ∈ range 16, ze (8 * j) * symz kp ze x c y (16 * v + j)
variable (φ : R →+* R')
theorem map_lin (L) (S : Ix → R) (n) : φ (Seal.lin L S n) = Seal.lin L (fun n => φ (S n)) n := by
  simp only [Seal.lin, map_sum, map_mul, map_natCast]
theorem map_fwd (n) : φ (fwd kp x c n) = fwd kp (fun n => φ (x n)) (fun n => φ (c n)) n := by
  have a : ∀ j (S : Ix → R), (fun n => φ (addRc c j S n)) = addRc (fun n => φ (c n)) j fun n => φ (S n) := fun j S => funext fun n => by
    simp only [addRc, map_add, apply_ite φ, map_zero]
  have b : ∀ S : Ix → R, (fun n => φ (rnd kp S n)) = rnd kp fun n => φ (S n) := fun S => funext fun n => by
    simp only [rnd, Seal.chi, map_add, map_mul, map_one, map_lin]
  exact (congrFun (a 2 _) n).trans (by rw [b, a, b, a]; rfl)
theorem map_chiInv (S : Ix → R) (n) : φ (Seal.chiInv S n) = Seal.chiInv (fun n => φ (S n)) n := by
  simp only [Seal.chiInv, Seal.chi, map_add, map_mul, map_one]
theorem map_bwd (n) : φ (bwd kp x n) = bwd kp (fun n => φ (x n)) n := by simp only [bwd, Seal.Kp.Bk, map_lin, map_chiInv]
theorem map_view (n) : ∀ q, φ (view kp x c n q) = view kp (fun n => φ (x n)) (fun n => φ (c n)) n q
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => by simp only [view, map_lin, map_fwd, map_chiInv, map_bwd, map_mul, map_add]
theorem map_pl (y u z) : φ (pl kp x c y u z) = pl kp (fun n => φ (x n)) (fun n => φ (c n)) y u z := by
  unfold pl; cases plane y u; exacts [map_zero φ, map_view ..]
theorem map_Sym (y v) : φ (Sym kp ze x c y v) = Sym kp (fun n => φ (ze n)) (fun n => φ (x n)) (fun n => φ (c n)) y v := by
  simp only [Sym, symz, pk, map_sum, map_mul, apply_ite φ, map_add, map_pl, map_zero]
/-- A grading from above. -/
structure Fil (D : ℕ → R → Prop) : Prop where
  mono : ∀ {a b r}, D a r → a ≤ b → D b r
  add : ∀ {a r s}, D a r → D a s → D a (r + s)
  mul : ∀ {a b r s}, D a r → D b s → D (a + b) (r * s)
  nat : ∀ k : ℕ, D 0 k
namespace Fil
variable {D : ℕ → R → Prop} (h : Fil D) {a : ℕ} {S : Ix → R} {ze x c}
include h
theorem zero : D a 0 := h.mono (Nat.cast_zero (R := R) ▸ h.nat 0) a.zero_le
theorem one : D a 1 := h.mono (Nat.cast_one (R := R) ▸ h.nat 1) a.zero_le
theorem sum {ι : Type} (s : Finset ι) {f : ι → R} (k : ∀ i ∈ s, D a (f i)) : D a (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => h.add) h.zero k
theorem lsum {ι : Type} (s : List ι) {f : ι → R} (k : ∀ i, D a (f i)) : D a (s.map f).sum :=
  s.rec h.zero fun i _ ih => h.add (k i) ih
theorem cmul {r s} (k : D 0 r) (k' : D a s) : D a (r * s) := h.mono (h.mul k k') (by omega)
theorem ite {p} [Decidable p] {r} (k : D a r) : D a (if p then r else 0) := by split; exacts [k, h.zero]
theorem lin (L) (k : ∀ n, D a (S n)) (n) : D a (Seal.lin L S n) := h.sum _ fun m _ => h.cmul (h.nat _) (k m)
theorem chi (k : ∀ n, D a (S n)) (n) : D (a + a) (Seal.chi S n) := h.add (h.mono (k _) (by omega)) (h.mul (h.add (k _) h.one) (k _))
theorem chiInv (k : ∀ n, D 1 (S n)) (n) : D 3 (Seal.chiInv S n) := h.add (h.mono (k _) (by omega)) (h.mul (h.add (k _) h.one) (h.chi k _))
variable (hz : ∀ n, D 0 (ze n)) (hx : ∀ n, D 1 (x n)) (hc : ∀ n, D 1 (c n))
include hx hc
theorem view (n q) : D 4 (ByteValidator.view kp x c n q) := by
  have i : ∀ {a j} {S : Ix → R}, (∀ n, D (a + 1) (S n)) → ∀ n, D (a + 1) (addRc c j S n) := fun k n => h.add (k n) (h.ite (h.mono (hc _) (by omega)))
  have f : ∀ n, D 4 (fwd kp x c n) := i (h.chi (a := 2) (h.lin _ (i (h.chi (a := 1) (h.lin _ (i fun _ => hx _))))))
  have b : ∀ n, D 3 (bwd kp x n) := fun n => h.lin _ (h.chiInv fun _ => hx _) _
  match q with
  | 0 => exact h.mono (hx _) (by omega)
  | 1 => exact h.lin _ f _
  | 2 => exact h.mono (h.chiInv (fun _ => hx _) _) (by omega)
  | 3 => exact h.mono (b _) (by omega)
  | 4 => exact f _
  | 5 | 6 => exact h.mul (hx _) (h.add (b _) (b _))
  | 7 | _ + 8 => exact h.mono (h.mul (hx _) (hx _)) (by omega)
include hz in
theorem Sym (y v) : D 4 (ByteValidator.Sym kp ze x c y v) := h.sum _ fun j _ => h.cmul (hz _) (by
  have p : ∀ l z, D 1 (pk ze x l z) := fun l z => h.sum _ fun _ _ => h.cmul (hz _) (hx _)
  unfold symz; split
  · refine h.sum _ fun u _ => h.cmul (hz _) ?_
    unfold pl; cases plane y u; exacts [h.zero, h.view kp hx hc _ _]
  · exact h.add (h.mono (p _ _) (by omega)) (h.mono (h.mul (h.sum _ fun _ _ => h.ite (h.cmul (hz _) (hx _))) (p _ _)) (by omega)))
end Fil
end ByteValidator
