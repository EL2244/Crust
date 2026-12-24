import NodeHiding.NodeProgram
/-! A free fold: own table for each statement, any weights, coins that read points too. Definitions. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law
def foldQ {F : Type} [Field F] (G : (ℕ → F) → List (F × F) → F) (n : ℕ) (w M π : ℕ → F) (c : F) :
    ℕ → (ℕ → F) × List (F × F) × F
  | 0 => (0, [], c)
  | e + 1 =>
    let s := foldQ G n w M π c e
    let h := hS n 1 (fun _ => w) (fun _ => M) s.1 e
    let m := (h.coeff 0, h.coeff 2)
    let t := G s.1 (m :: s.2.1) + π e
    (Function.update s.1 e t, m :: s.2.1, m.1 + t * (s.2.2 + m.2) + t ^ 2 * m.2)

/-- for one statement and input: M is the id's table in any order of bits; cl μ is the combined claim -/
structure Fold (K F Z : Type) (n e : ℕ) where
  M : ℕ → F
  cl : F → (ℕ → F) × F
  H'' : (Fin n → F) → Fin 4 → K
  H' : (Fin 4 → K) × (Fin e → K) → Z
  G : (Fin (4 + e - 1) → K) → (Fin 4 → K) → Z → (ℕ → F) → List (F × F) → F
variable {K F Z : Type} [Field K] [Field F] {n e : ℕ} (R : Fold K F Z n e)
def Fold.on (G : (ℕ → F) → List (F × F) → F) (π : Fin n → F) :=
  ((R.cl (G 0 [])).1, foldQ G n (R.cl (G 0 [])).1 R.M (nat π) (R.cl (G 0 [])).2 n)
def Fold.run (d : (Fin n → F) × (Fin (4 + e - 1) → K) × (Fin 4 → K) × (Fin e → K)) :=
  R.on (R.G d.2.1 d.2.2.1 (R.H' (R.H'' d.1 + d.2.2.1 + hankel d.2.1 d.2.2.2, d.2.2.2))) d.1
end NodeHiding
