import Vrf.Math.GF
import Vrf.Vole.Statement.Protocol
/-! # The tables behind residue masks

The tables of designs/d-symmetric/proofs.md, section 1, as rust/src/lean/crt/generate.rs computes them. For a mask u, the polynomial uΔ
over F_2 has 127 + b coefficients. Its residues modulo the polynomials of the groups and at small places fix it, and the
residues at the places are sums of products f(u)·g(Δ). A number stands for the polynomial or the list of its bits. -/
noncomputable section
namespace Vrf.Vole.Crt
open Classical Polynomial Vrf.Math

/-- The polynomial with the given coefficients. -/
def ofBits (n : ℕ) : Bits (Fin n) →ₗ[F2] F2[X] := Fintype.linearCombination F2 fun s => X ^ s.val
/-- The n coefficients of the remainder modulo m. -/
def residue (m : F2[X]) (n : ℕ) : F2[X] →ₗ[F2] Bits (Fin n) := .pi fun t => lcoeff F2 t ∘ₗ modByMonicHom m
/-- Remaindering: the linear map that takes Φ(q) back to q, for polynomials q with len coefficients. -/
def solve {V : Type} [AddCommGroup V] [Module F2 V] (len : ℕ) (Φ : F2[X] →ₗ[F2] V) : V →ₗ[F2] F2[X] :=
  (degreeLT F2 len).subtype ∘ₗ (Φ.domRestrict (degreeLT F2 len)).leftInverse

/-- A small modulus, with linear forms φ such that a·b is linear in the products φ(a)·φ(b). At infinity the residue is the list
of the top coefficients. -/
structure Place where
  (modulus : ℕ) (forms : List ℕ) (inf : Bool := false)
namespace Place
variable (P : Place)
abbrev deg := P.modulus.log2
abbrev Form := Fin P.forms.length
/-- The residue of a polynomial with len coefficients. -/
def residue (len : ℕ) : F2[X] →ₗ[F2] Bits (Fin P.deg) :=
  if P.inf then .pi fun t => lcoeff F2 (len - 1 - t) else Crt.residue (poly P.modulus) P.deg
def form (e : P.Form) : Bits (Fin P.deg) →ₗ[F2] F2 := Fintype.linearCombination F2 fun t => bit P.forms[e] t
/-- The bilinear form Σ y_e φ_e(a) φ_e(b), by its matrix. -/
def squares : Bits P.Form →ₗ[F2] Bits (Fin P.deg × Fin P.deg) :=
  Fintype.linearCombination F2 fun e x => bit P.forms[e] x.1 * bit P.forms[e] x.2
/-- The matrix of coefficient t of a·b. -/
def target (t : Fin P.deg) : Bits (Fin P.deg × Fin P.deg) :=
  fun x => Crt.residue (poly P.modulus) P.deg (X ^ (x.1.val + x.2.val)) t
/-- What the product φ_e(a)·φ_e(b) gives to the residue of a·b. -/
def gives (e : P.Form) : Bits (Fin P.deg) := fun t => P.squares.leftInverse (P.target t) e
/-- The forms multiply, in one way only, and none is zero. -/
structure Good : Prop where
  monic : P.modulus ≠ 0
  top : P.inf → P.modulus = 2 ^ P.deg
  once : Function.Injective P.squares
  span : ∀ t, P.target t ∈ P.squares.range
  used : ∀ e, P.form e ≠ 0
end Place

section
variable {τ m : ℕ} (b : ℕ) (n : Fin τ → ℕ) (lead : Fin τ → Prop) (p : Fin τ → F2[X]) (P : Fin m → Place)
/-- The residues modulo the polynomials of all groups, and at all places. -/
def atTrees : F2[X] →ₗ[F2] Bits (Σ i, Fin (n i + 1)) := .pi fun x => .proj x.2 ∘ₗ residue (p x.1) (n x.1 + 1)
def atPlaces (len : ℕ) : F2[X] →ₗ[F2] ((k : Fin m) → Bits (Fin (P k).deg)) := .pi fun k => (P k).residue len
/-- The polynomial Δ of degree below b with the given residues in the groups that fix the challenge. -/
def delta : Bits {x : Σ i, Fin (n i + 1) // lead x.1} →ₗ[F2] F2[X] := solve b (.funLeft F2 F2 Subtype.val ∘ₗ atTrees n p)
/-- From all residues of a polynomial with 127 + b coefficients to its value in K. -/
def recombine : (Bits (Σ i, Fin (n i + 1)) × ((k : Fin m) → Bits (Fin (P k).deg))) →ₗ[F2] Gf 128 :=
  Gf.ev.toLinearMap ∘ₗ solve (127 + b) ((atTrees n p).prod (atPlaces P (127 + b)))
/-- The tables, for groups with the polynomials p and for the places P. -/
abbrev tables : Gadget where
  K := Gf 128
  E := Σ k, (P k).Form
  Spare := Fin (128 - b)
  τ := τ
  n := n
  lead := lead
  lift := Gf.ev.toLinearMap ∘ₗ delta b n lead p
  free := Gf.ev.toLinearMap ∘ₗ .mulLeft F2 (∏ i with lead i, p i) ∘ₗ ofBits _
  f e := (P e.1).form e.2 ∘ₗ (P e.1).residue 128 ∘ₗ Gf.rep
  g e x := (P e.1).form e.2 ((P e.1).residue b (delta b n lead p (Pi.single x 1)))
  weight e := recombine b n p P (0, Pi.single e.1 ((P e.1).gives e.2))
  res := .funLeft F2 F2 Subtype.val ∘ₗ atTrees n p ∘ₗ Gf.rep
  treeWeight x := Fintype.linearCombination F2 fun s =>
    recombine b n p P (fun y => if y.1 = x.1 then atTrees n p (X ^ (s.val + x.2.val)) y else 0, 0)
/-- The moduli have the degrees of their groups and are coprime, at most one place is at infinity, the challenge has b bits,
and the other groups and the places give at least 127 more coefficients. -/
structure Fit : Prop where
  monic : ∀ i, (p i).IsMonicOfDegree (n i + 1)
  good : ∀ k, (P k).Good
  trees : Pairwise fun i j => IsCoprime (p i) (p j)
  mixed : ∀ i k, ¬ (P k).inf → IsCoprime (p i) (poly (P k).modulus)
  places : Pairwise fun k l => ¬ (P k).inf → ¬ (P l).inf → IsCoprime (poly (P k).modulus) (poly (P l).modulus)
  inf : ∀ k l, (P k).inf → (P l).inf → k = l
  bits : ∑ i with lead i, (n i + 1) = b
  (small : ∀ k, (P k).deg ≤ b) (large : b ≤ 128)
  enough : 127 + b ≤ ∑ i, (n i + 1) + ∑ k, (P k).deg
end
/-- **The tables are exact for all moduli that fit.** -/
def General : Prop := ∀ τ m b n lead p P, Fit (τ := τ) (m := m) b n lead p P → (tables b n lead p P).Exact

/-! ## The tables of the crate -/
/-- X^5, (X + 1)^5, the top five coefficients, all irreducible polynomials of degrees 2 to 6, and one of degree 8. -/
def places : Fin 25 → Place := ![
  ⟨0b100000, [1, 4, 7, 8, 9, 10, 11, 12, 14, 28, 29], false⟩,
  ⟨0b110011, [1, 2, 4, 8, 12, 14, 23, 25, 29, 30, 31], false⟩,
  ⟨0b100000, [1, 4, 7, 8, 9, 10, 11, 12, 14, 28, 29], true⟩,
  ⟨0b111, [1, 2, 3], false⟩,
  ⟨0b1011, [1, 2, 3, 4, 5, 6], false⟩,
  ⟨0b1101, [1, 2, 3, 4, 5, 6], false⟩,
  ⟨0b10011, [1, 12, 13, 2, 5, 7, 3, 9, 10], false⟩,
  ⟨0b11001, [1, 6, 7, 2, 13, 15, 3, 11, 8], false⟩,
  ⟨0b11111, [1, 10, 11, 2, 14, 12, 3, 4, 7], false⟩,
  ⟨0b100101, [3, 4, 5, 6, 10, 11, 12, 14, 17, 21, 28, 29, 30], false⟩,
  ⟨0b101001, [3, 5, 7, 13, 16, 17, 19, 20, 21, 24, 25, 26, 31], false⟩,
  ⟨0b101111, [2, 3, 4, 5, 6, 12, 13, 15, 17, 22, 26, 27, 31], false⟩,
  ⟨0b110111, [6, 9, 10, 13, 17, 18, 19, 20, 22, 23, 25, 26, 27], false⟩,
  ⟨0b111011, [2, 3, 4, 8, 11, 13, 20, 22, 24, 26, 27, 30, 31], false⟩,
  ⟨0b111101, [3, 4, 5, 8, 16, 17, 19, 21, 23, 25, 26, 30, 31], false⟩,
  ⟨0b1000011, [3, 29, 30, 6, 21, 19, 23, 32, 55, 25, 56, 33, 28, 48, 44], false⟩,
  ⟨0b1001001, [12, 41, 37, 13, 33, 44, 21, 58, 47, 23, 42, 61, 29, 51, 46], false⟩,
  ⟨0b1010111, [7, 24, 31, 22, 46, 56, 23, 60, 43, 26, 40, 50, 27, 58, 33], false⟩,
  ⟨0b1011011, [2, 41, 43, 3, 49, 50, 4, 19, 23, 5, 11, 14, 31, 59, 36], false⟩,
  ⟨0b1100001, [1, 58, 59, 4, 40, 44, 6, 28, 26, 9, 43, 34, 12, 57, 53], false⟩,
  ⟨0b1100111, [3, 44, 47, 6, 25, 31, 7, 15, 8, 10, 61, 55, 29, 60, 33], false⟩,
  ⟨0b1101101, [2, 25, 27, 4, 63, 59, 5, 51, 54, 18, 60, 46, 19, 48, 35], false⟩,
  ⟨0b1110011, [1, 52, 53, 3, 40, 43, 6, 36, 34, 8, 49, 57, 24, 38, 62], false⟩,
  ⟨0b1110101, [13, 60, 49, 23, 33, 54, 25, 48, 41, 27, 57, 34, 28, 35, 63], false⟩,
  ⟨0b111111001, [6, 60, 58, 21, 156, 137, 45, 142, 163, 51, 86, 101, 55, 126, 73, 88, 131, 219, 121, 255, 134, 125, 215, 170], false⟩]
/-- **With these places, all moduli fit that are coprime to each other and to the small moduli,** for b from 8 to 128. -/
def AtPlaces : Prop := ∀ τ (n : Fin τ → ℕ) (p : Fin τ → F2[X]) b, (∀ i, (p i).IsMonicOfDegree (n i + 1)) →
  (Pairwise fun i j => IsCoprime (p i) (p j)) → (∀ i k, IsCoprime (p i) (poly (places k).modulus)) →
  ∑ i, (n i + 1) = b → 8 ≤ b → b ≤ 128 → (tables b n (fun _ => True) p places).Exact
/-- No polynomial of degree from 1 to half the degree of w divides w. -/
def irreducible (w : ℕ) : Bool := (List.range' 2 (2 <<< (w.log2 / 2) - 2)).all fun d => Faest.pmod w d != 0
/-- Each group gets the least unused irreducible polynomial whose degree is its depth. -/
def moduli (depths : List ℕ) : List ℕ := depths.foldl (init := []) fun used d =>
  used ++ [((List.range' (2 ^ d) (2 ^ d)).find? fun w => !used.contains w && irreducible w).getD 0]
/-- The tables for groups of the given depths, all of which fix the challenge. -/
abbrev ofDepths {τ : ℕ} (d : Fin τ → ℕ) : Gadget :=
  tables (∑ i, d i) (fun i => d i - 1) (fun _ => True) (fun i => poly ((moduli (List.ofFn d)).getD i 0)) places
/-- b bits in τ groups, with depths as equal as possible and the deeper ones first. -/
def depth (τ b : ℕ) (i : Fin τ) : ℕ := b / τ + if i < b % τ then 1 else 0
abbrev even (τ b : ℕ) : Gadget := ofDepths (depth τ b)
/-- The pairs (τ, b): the crate's three sets, the set of a bare key within 4 ms, 11 groups of 2^11 leaves, and 16 groups. -/
def sets : List (ℕ × ℕ) := [(9, 112), (14, 117), (7, 109), (8, 110), (11, 121), (16, 120)]
/-- **The tables are exact at all these sets,** with 312 products and challenges of b bits. -/
def Sets : Prop := ∀ s ∈ sets, (even s.1 s.2).Exact ∧ Nat.card (even s.1 s.2).E = 312 ∧
  Nat.card (even s.1 s.2).Chal = 2 ^ s.2 ∧ Nat.card (even s.1 s.2).Spare = 128 - s.2
/-- **They are exact for all depths from 7 to 22** with 8 to 128 bits in all, and so at every set that lean.py can choose. -/
def Depths : Prop := (∀ τ (d : Fin τ → ℕ), (∀ i, 7 ≤ d i ∧ d i ≤ 22) → 8 ≤ ∑ i, d i → ∑ i, d i ≤ 128 → (ofDepths d).Exact) ∧
  ∀ τ b, 7 * τ ≤ b → b ≤ 22 * τ → 8 ≤ b → b ≤ 128 → (even τ b).Exact ∧ Nat.card (even τ b).Chal = 2 ^ b
/-- A check on depths d and moduli w, as words, that the kernel runs: 200 steps of Euclid's algorithm show coprimality. -/
def fits {τ : ℕ} (d w : Fin τ → ℕ) : Prop := (∀ i, w i ≠ 0 ∧ (w i).log2 = d i ∧ 0 < d i) ∧
  (∀ i j, i ≠ j → coprime 200 (w i) (w j)) ∧ (∀ i k, coprime 200 (w i) (places k).modulus) ∧ 8 ≤ ∑ i, d i ∧ ∑ i, d i ≤ 128
instance {τ : ℕ} (d w : Fin τ → ℕ) : Decidable (fits d w) := by unfold fits; infer_instance
end Vrf.Vole.Crt
