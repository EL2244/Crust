import SearchToDecision.Circuits.Polynomial
import Shared.Cryptography.Noise.Circuits

/-!
# Matrix arithmetic

A sum or a product of matrices is one operation. Rearranging entries is free.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

namespace Machine.Poly
variable {F α ρ ρ' ι ι' κ : Type} [Fintype F] [Bits F] [Bits α] [Fintype ρ] [Fintype ρ'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {M : Machine F} {a b : ℕ} {A A' : α → Matrix ρ ι F}

theorem entry (hA : M.Poly A a) (i : ρ) (j : ι) : M.Poly (fun x => A x i j) a :=
  hA.then_wiring (Cryptography.Noise.isProj_entry .id i j)

theorem submatrix (hA : M.Poly A a) (r : ρ' → ρ) (c : ι' → ι) : M.Poly (fun x => (A x).submatrix r c) a :=
  hA.then_wiring (IsProj.id.submatrix r c)

theorem transpose (hA : M.Poly A a) : M.Poly (fun x => (A x)ᵀ) a := hA.then_wiring IsProj.id.transpose

variable [M.Fits ρ] [M.Fits ι] [M.Fits κ]

theorem of_entries (entries : ∀ i j, M.Poly (fun x => A x i j) a) : M.Poly A (a + 2) :=
  ⟨(pi (f := fun x i j => A x i j) fun i => pi (entries i)).hasCirc⟩

variable [Field F]

theorem add (hA : M.Poly A a) (hA' : M.Poly A' b) : M.Poly (fun x => A x + A' x) (max 8 (max a b) + 1) :=
  comp₂ (· + ·) (of_entries (a := 6) fun i j => (op (· + ·) (Poly.id.fst.entry i j) (Poly.id.snd.entry i j)).mono) hA hA'

theorem sub (hA : M.Poly A a) (hA' : M.Poly A' b) : M.Poly (fun x => A x - A' x) (max 8 (max a b) + 1) :=
  comp₂ (· - ·) (of_entries (a := 6) fun i j => (op (· - ·) (Poly.id.fst.entry i j) (Poly.id.snd.entry i j)).mono) hA hA'

theorem mul {B : α → Matrix ι κ F} (hA : M.Poly A a) (hB : M.Poly B b) : M.Poly (fun x => A x * B x) (max 10 (max a b) + 1) :=
  have term (i : ρ) (l : κ) (j : ι) : M.Poly (fun x : Matrix ρ ι F × Matrix ι κ F => x.1 i j * x.2 j l) 6 :=
    (op (· * ·) (Poly.id.fst.entry i j) (Poly.id.snd.entry j l)).mono
  comp₂ (· * ·) (of_entries (a := 8) fun i l => (sum (term i l)).mono) hA hB

end Machine.Poly

namespace Machine.Computes
variable {F α ρ ρ' ι ι' κ : Type} [Fintype F] [Bits F] [Bits α] [Fintype ρ] [Fintype ρ'] [Fintype ι] [Fintype ι']
  [Fintype κ] {M : Machine F} {s t : ℝ} {A A' : α → Matrix ρ ι F}

theorem submatrix (hA : M.Computes A s) (r : ρ' → ρ) (c : ι' → ι) : M.Computes (fun x => (A x).submatrix r c) s :=
  hA.then_wiring (IsProj.id.submatrix r c)

theorem toRows₁ {A : α → Matrix (ρ ⊕ ρ') ι F} (hA : M.Computes A s) : M.Computes (fun x => (A x).toRows₁) s :=
  hA.submatrix .inl (·)

theorem toRows₂ {A : α → Matrix (ρ ⊕ ρ') ι F} (hA : M.Computes A s) : M.Computes (fun x => (A x).toRows₂) s :=
  hA.submatrix .inr (·)

theorem toCols₁ {A : α → Matrix ρ (ι ⊕ ι') F} (hA : M.Computes A s) : M.Computes (fun x => (A x).toCols₁) s :=
  hA.submatrix (·) .inl

theorem toCols₂ {A : α → Matrix ρ (ι ⊕ ι') F} (hA : M.Computes A s) : M.Computes (fun x => (A x).toCols₂) s :=
  hA.submatrix (·) .inr

theorem fromRows {B : α → Matrix ρ' ι F} (hA : M.Computes A s) (hB : M.Computes B t) :
    M.Computes (fun x => Matrix.fromRows (A x) (B x)) (s + t) :=
  (hA.pair hB).then_wiring (g := fun x : Matrix ρ ι F × Matrix ρ' ι F => Matrix.fromRows x.1 x.2)
    (IsProj.sumElim (α := (ρ → ι → F) × (ρ' → ι → F)) IsProj.id.fst IsProj.id.snd)

variable [Field F] [M.Fits ρ] [M.Fits ι] [M.Fits κ]

theorem add (hA : M.Computes A s) (hA' : M.Computes A' t) : M.Computes (fun x => A x + A' x) (s + t + 1) :=
  have one : M.Computes (fun x : Matrix ρ ι F × Matrix ρ ι F => x.1 + x.2) 1 := (Poly.id.fst.add Poly.id.snd).computes
  (one.comp (hA.pair hA')).mono (add_comm ..).le

theorem sub (hA : M.Computes A s) (hA' : M.Computes A' t) : M.Computes (fun x => A x - A' x) (s + t + 1) :=
  have one : M.Computes (fun x : Matrix ρ ι F × Matrix ρ ι F => x.1 - x.2) 1 := (Poly.id.fst.sub Poly.id.snd).computes
  (one.comp (hA.pair hA')).mono (add_comm ..).le

theorem mul {B : α → Matrix ι κ F} (hA : M.Computes A s) (hB : M.Computes B t) :
    M.Computes (fun x => A x * B x) (s + t + 1) :=
  have one : M.Computes (fun x : Matrix ρ ι F × Matrix ι κ F => x.1 * x.2) 1 := (Poly.id.fst.mul Poly.id.snd).computes
  (one.comp (hA.pair hB)).mono (add_comm ..).le

/-- A fixed affine map of matrices is one operation. -/
theorem affine [M.Fits ρ'] [M.Fits ι'] (S : Matrix ρ' ρ F) (T : Matrix ι ι' F) (R : Matrix ρ' ι' F) :
    M.Computes (fun Y : Matrix ρ ι F => S * Y * T + R) 1 :=
  ((((Poly.const S).mul Poly.id).mul (.const T)).add (.const R)).computes

end Machine.Computes

end SearchToDecision
