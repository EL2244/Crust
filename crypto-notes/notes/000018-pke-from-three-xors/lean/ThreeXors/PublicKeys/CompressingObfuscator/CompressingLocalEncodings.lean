import ThreeXors.Compression.Decoding.SeededCompressionSchemes
import ThreeXors.PublicKeys.CompressingObfuscator.WiresOfLocalEncoding

/-! # Compressing one slice of the truth table

The beginning of Section 14.3. At each point (row, column) of a slice we place a local encoding of the data of the row
and the column. Any one bit of these encodings, taken over the slice, is the table of a cell program (`Wires.program`),
and `SeededTexts.sheet` lists the compressed encodings of these programs. At a good point they decode to the encoded
value (`Correct.sheet`).

Unlike in the paper, the coins of a row look uniform only on a public set of selected columns. So the programs carry the
indicator `flag` of this set, and their tables vanish outside it. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

variable {α W I Ω K K' A R T B Y : Type} [Bits B] [Bits I] {r e : ℕ}

/-! ## Programs -/

/-- The program `P` with the values `v` hardwired at the row `x`. -/
def Cellwise.patch [DecidableEq W] (P : Cellwise W I Ω) (x : W) (v : I → F2) : Cellwise W I Ω :=
  (P.1, P.2.1, Pi.single x 1, v)

/-- One row of the slice: bit `j` of the encoding at the column `i`, for the row data `b` and the coins `τ`. It is 0 at
the columns that are not selected. -/
def Wires.row (w : Wires (B × I) r e) (b : B) (flag : I → F2) (τ : Fin r → I → F2) (j : Fin e) (i : I) : F2 :=
  flag i * w.enc (b, i) (fun c => τ c i) j

/-- The row depends only on the coins at the selected columns. -/
theorem Wires.row_mul (w : Wires (B × I) r e) (b : B) (flag : I → F2) (τ : Fin r → I → F2) :
    (w.row b flag fun c => flag * τ c) = w.row b flag τ := by
  funext j i
  rcases F2.eq_zero_or_one (flag i) with h | h <;> simp [row, h]

/-- The polynomial γ takes four gates. -/
theorem hasCirc_cubic : HasCirc cubic 4 :=
  have v (a : Fin 5) : HasCirc (fun v : Fin 5 → F2 => v a) 0 := (IsProj.apply a).hasCirc
  ((((v 0).mul (v 1)).mul (v 2)).op (· + ·) (v 3)).op (· + ·) (v 4)

/-- A row is computed from the selected columns and the coins with five gates for each bit. -/
theorem Wires.hasCirc_row [Fintype I] (w : Wires (B × I) r e) (b : B) :
    HasCirc (fun p : (I → F2) × (Fin r → I → F2) => w.row b p.1 p.2) (e * (Fintype.card I * 5)) := by
  refine (HasCirc.pi_const fun j => .pi_const fun i => ?_).mono (by rw [Fintype.card_fin])
  refine ((IsProj.hasCirc (s := 0) (by fun_prop)).mul (hasCirc_cubic.comp_proj (.pi fun a => ?_))).mono le_rfl
  rcases w j a with p | c | c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

variable [Zero Ω]

/-- The input of a cell program that supplies one argument of γ: a bit of the row data `a`, a bit of the column, a coin
or a constant. The coins of each row come from its seeds `ω`. -/
def slot (a : W → B) (ω : W → Fin r → Ω) : (Idx B ⊕ Idx I) ⊕ Fin r ⊕ F2 → (W → Ω) × (W → F2) × (I → F2)
  | .inl (.inl p) => (0, fun x => bit p (a x), 0)
  | .inl (.inr p) => (0, 0, bit p)
  | .inr (.inl c) => (fun x => ω x c, 0, 0)
  | .inr (.inr c) => (0, fun _ => c, 0)

/-- The paper's program P_{z,j}. At the selected columns it computes bit `j` of the encoding of (row data, column). -/
def Wires.program (w : Wires (B × I) r e) (a : W → B) (flag : I → F2) (ω : W → Fin r → Ω) (j : Fin e) :
    Cellwise W I Ω := (fun k => slot a ω (w j k), flag, 0, 0)

variable {w : Wires (B × I) r e} {coin : Ω → I → F2} {a a' : W → B} {flag : I → F2} {ω : W → Fin r → Ω}

/-- Equation (14.2): the table of the program consists of the bits `j` of the encodings, made with the coins that the
seeds of each row expand to. -/
theorem Wires.table_program (zero : coin 0 = 0) (j : Fin e) (y : W × I) :
    (w.program a flag ω j).table coin y = w.row (a y.1) flag (fun c => coin (ω y.1 c)) j y.2 := by
  simp only [Cellwise.table, program, Pi.zero_apply, zero_ne_one, ite_false, row, enc]
  congr 2
  funext k
  rcases w j k with (p | p) | c | c <;> simp [slot, zero] <;> rfl

/-- Changing the data and the seeds of one row gives the same table as hardwiring the new values of that row. -/
theorem Wires.table_patch [DecidableEq W] (zero : coin 0 = 0) {x : W} (off : ∀ y ≠ x, a' y = a y) (σ : Fin r → Ω)
    (j : Fin e) : (w.program a' flag (Function.update ω x σ) j).table coin =
      ((w.program a flag ω j).patch x (w.row (a' x) flag (fun c => coin (σ c)) j)).table coin := by
  funext y
  rw [table_program zero]
  by_cases h : y.1 = x
  · simp [Cellwise.table, Cellwise.patch, h]
  · rw [off _ h, Function.update_of_ne h, ← table_program zero]
    simp [Cellwise.table, Cellwise.patch, program, h]

variable [Finite W] [Finite I] [Bits α] [Bits Ω]

/-- Writing down the program takes no gates. -/
@[fun_prop] theorem Wires.isProj_program {a : α → W → B} {flag : α → I → F2} {ω : α → W → Fin r → Ω} (j : Fin e)
    (ha : IsProj a) (hflag : IsProj flag) (hω : IsProj ω) : IsProj fun q => w.program (a q) (flag q) (ω q) j := by
  refine .prodMk (.pi fun k => ?_) (by fun_prop)
  rcases w j k with (p | p) | c | c <;> simp only [slot] <;> fun_prop

/-! ## The compressed encodings -/

variable (X : SeededTexts W I Ω K K' A R T)

/-- The two public seeds, together with the precomputation on them and the selected columns, which all slices share. -/
def SeededTexts.seeds (k : K × K') : (K × K') × A × (I → F2) := (k, X.aux k, X.columns k.2)

/-- One compressed slice: for each bit `j` of the local encoding, the compressed encoding of its cell program. Here `p`
holds the precomputation and the selected columns, and `ξ` the seeds of the rows and the coins of the compression. -/
def SeededTexts.sheet (w : Wires (B × I) r e) (a : W → B) (p : A × (I → F2))
    (ξ : (W → Fin r → Ω) × (Fin e → R)) : Fin e → T := fun j => X.make (p.1, w.program a p.2 ξ.1 j) (ξ.2 j)

variable {X}

/-- A slice costs `e` copies of the circuit that makes a compressed encoding. -/
theorem SeededTexts.hasCirc_sheet [Bits A] [Bits R] [Bits T] {Z : ℕ}
    (make : HasCirc (fun p : (A × Cellwise W I Ω) × R => X.make p.1 p.2) Z) {a : α → W → B} {p : α → A × (I → F2)}
    {ξ : α → (W → Fin r → Ω) × (Fin e → R)} (ha : IsProj a) (hp : IsProj p) (hξ : IsProj ξ) :
    HasCirc (fun q => X.sheet w (a q) (p q) (ξ q)) (e * Z) :=
  (HasCirc.pi_const fun j => make.comp_proj (f := fun q => (((p q).1, w.program (a q) (p q).2 (ξ q).1 j), (ξ q).2 j))
    (by fun_prop)).mono (by rw [Fintype.card_fin])

variable [Finite Ω] [Finite K] [Nonempty K] [Finite K'] [Nonempty K'] [Finite R] [Nonempty R] [Nonempty W] [Nonempty I]
  {D : ℕ} {ν : ℝ}

omit [Bits I] [Bits Ω] [Finite Ω] in
/-- The error bound of a correct scheme is nonnegative, because some point is good. -/
theorem SeededTexts.Correct.nonneg (h : X.Correct D ν) (pos : 0 < D) : 0 ≤ ν := by
  by_contra neg
  have none (p) : X.good p ≠ 1 := fun good =>
    neg ((Law.pr_nonneg ..).trans (h.read p.1 (Classical.arbitrary _) 0 p.2 good))
  have := h.good
  simp only [Law.pr, none, ite_false, Law.ex_const] at this
  exact this.not_gt (by positivity)

omit [Bits Ω] in
/-- At a good point in a selected column, reading the `e` bits and decoding them gives the value of `g`, except with
probability `e * ν`. -/
theorem SeededTexts.Correct.sheet (h : X.Correct D ν) {dec : V e → Y} {g : B × I → Y}
    (right : ∀ x ρ, dec (w.enc x ρ) = g x) {k : K × K'} {y : W × I} (good : X.good (k.1, y) = 1)
    (flagged : flag y.2 = 1) :
    ((unif _).pr fun ξ => (dec fun j => X.read ((k.1, X.sheet w a (X.aux k, flag) ξ j), y)) ≠ g (a y.1, y.2)) ≤
      e * ν := by
  refine (pr_unif_prod _).trans_le (Law.ex_le_const _ fun ω => ?_)
  have each := (unif (Fin e → R)).pr_exists_le_card_mul_const fun j =>
    (congrArg (Law.pr · _) (law_apply j)).trans_le (h.read k.1 k.2 (w.program a flag ω j) y good)
  rw [Fintype.card_fin] at each
  refine (Law.pr_mono _ fun ρ ne => ?_).trans each
  by_contra! all
  refine ne (Eq.trans (congrArg dec (funext fun j => (all j).trans ?_)) (right _ fun c => X.coin k.2 (ω y.1 c) y.2))
  simp [Wires.table_program (h.zero k.2), Wires.row, flagged]

end Pke.Keys
