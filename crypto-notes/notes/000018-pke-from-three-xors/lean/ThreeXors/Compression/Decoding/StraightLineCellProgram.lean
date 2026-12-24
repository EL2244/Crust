import ThreeXors.Compression.Decoding.TableOfCellProgram
import ThreeXors.Compression.Encoding.GuessAndCheck

/-! # A cell program as a straight-line program

The first step in the proof of Theorem 13.8. The table of a cell program is the output of a fixed straight-line program
of degree two (`cubicShape`), on inputs that lie in the space V and are cheap to evaluate (`SeededWords.words`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys.W

/-- The straight-line program in which the quadratic form of the wire `w` is the sum of the monomials `mon w`. -/
def Shape.ofPairs {ι : Type} [DecidableEq ι] (rk : ι → ℕ) (mon : ι → Finset (ι × ι)) (out : ι)
    (h : ∀ w, ∀ p ∈ mon w, rk p.1 < rk w ∧ rk p.2 < rk w) : Shape ι :=
  ⟨rk, fun w i j => if (i, j) ∈ mon w then 1 else 0, out, fun w i j ne => h w (i, j) (by simpa using ne)⟩

theorem Shape.gate_ofPairs {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra F2 R] {rk mon out h}
    (z : ι → R) (w : ι) : (ofPairs rk mon out h).gate z w = ∑ p ∈ mon w, z p.1 * z p.2 := by
  simp [gate, ofPairs, ← Fintype.sum_prod_type']

/-- The wires of the program, for coins with the products `π`. Each argument of γ has a wire (`none`), and so has each
factor in its coin. The other seven wires carry the set of columns, δ, τ, the product of the first two arguments, γ, the
restriction of γ to the set of columns, and the output. -/
abbrev Wire (π : Type) : Type := (Fin 5 × Option (π × Fin 2)) ⊕ Fin 7

/-- The straight-line program that computes the table of a cell program. Its output is δτ + (1 + δ)z, where z is γ on
the set of columns. A linear summand is written as a square. -/
def cubicShape (π : Type) [Fintype π] [DecidableEq π] : Shape (Wire π) :=
  .ofPairs (Sum.elim (fun p => p.2.elim 1 fun _ => 0) ![0, 0, 0, 2, 3, 4, 5])
    (Sum.elim (fun p => p.2.elim (Finset.univ.image fun q => (.inl (p.1, some (q, 0)), .inl (p.1, some (q, 1))))
      fun _ => ∅) ![∅, ∅, ∅, {(.inl (0, none), .inl (1, none))},
        {(.inr 3, .inl (2, none)), (.inl (3, none), .inl (3, none)), (.inl (4, none), .inl (4, none))},
        {(.inr 0, .inr 4)}, {(.inr 1, .inr 2), (.inr 5, .inr 5), (.inr 1, .inr 5)}]) (.inr 6) <| by
    rintro (⟨a, _ | q⟩ | w)
    · simp
    · simp
    · fin_cases w <;> simp

/-- Coin maps as in `CoinWords`, which may also read a string in `A` that is computed from a public seed in `K'`. -/
structure SeededWords {X : Type} (word : Submodule F2 (Table X)) (W I K' A Ω : Type) [Bits A] [Bits Ω] [Zero Ω]
    (ω : ℕ) : Type 1 where
  /-- A point as the pair of its row and its column. -/
  e : (X → F2) ≃ W × I
  /-- The indices π of the products in the coins. -/
  Pr : Type
  [fintype : Fintype Pr]
  /-- The string derived from the seed. -/
  expand : K' → A
  /-- The map ψ₀, with the index `none`, and the maps ψ_{π,0} and ψ_{π,1}. -/
  part : Option (Pr × Fin 2) → A → Ω → I → F2
  /-- The coins of the string 0 are 0. -/
  zero : ∀ k, part none (expand k) 0 + ∑ π, part (some (π, 0)) (expand k) 0 * part (some (π, 1)) (expand k) 0 = 0
  circ : ∀ a i, HasCirc (fun q : A × Ω => part a q.1 q.2 i) ω
  /-- If each row has its own string, the values of a coin map form an input table. -/
  mem : ∀ a k (s : W → Ω), (fun x => part a (expand k) (s (e x).1) (e x).2) ∈ word
  row_mem : ∀ f : W → F2, (fun x => f (e x).1) ∈ word
  col_mem : ∀ f : I → F2, (fun x => f (e x).2) ∈ word

attribute [instance] SeededWords.fintype

namespace SeededWords
variable {X W I K' A Ω : Type} [Bits A] [Bits Ω] [Zero Ω] {word : Submodule F2 (Table X)} {ω : ℕ}
  (Γ : SeededWords word W I K' A Ω ω)

/-- The coins of one row, ψ₀ + ∑ ψ_{π,0} ψ_{π,1}, expanded from the short string `o`. -/
def coin (α : A) (o : Ω) : I → F2 := Γ.part none α o + ∑ π, Γ.part (some (π, 0)) α o * Γ.part (some (π, 1)) α o

/-- The input v(P) of the straight-line program, for the cell program `P`. -/
def words (α : A) (P : Cellwise W I Ω) : Wire Γ.Pr → Table X
  | .inl (a, none) => fun x =>
    Γ.part none α ((P.1 a).1 (Γ.e x).1) (Γ.e x).2 + (P.1 a).2.1 (Γ.e x).1 + (P.1 a).2.2 (Γ.e x).2
  | .inl (a, some q) => fun x => Γ.part (some q) α ((P.1 a).1 (Γ.e x).1) (Γ.e x).2
  | .inr w => fun x => ![P.2.1 (Γ.e x).2, P.2.2.1 (Γ.e x).1, P.2.2.2 (Γ.e x).2, 0, 0, 0, 0] w

/-- The input tables lie in V, by (Inputs). -/
theorem words_mem (k : K') (P : Cellwise W I Ω) (w : Wire Γ.Pr) : Γ.words (Γ.expand k) P w ∈ word := by
  rcases w with ⟨a, _ | q⟩ | w
  · exact add_mem (add_mem (Γ.mem ..) (Γ.row_mem _)) (Γ.col_mem _)
  · exact Γ.mem ..
  · fin_cases w
    exacts [Γ.col_mem _, Γ.row_mem _, Γ.col_mem _, zero_mem _, zero_mem _, zero_mem _, zero_mem _]

/-- An entry of an input table costs one entry of a coin map and two additions. -/
theorem hasCirc_words [Finite W] [Finite I] (w : Wire Γ.Pr) (x : X → F2) :
    HasCirc (fun p : A × Cellwise W I Ω => Γ.words p.1 p.2 w x) (ω + 2) := by
  have part (a q) : HasCirc (fun p : A × Cellwise W I Ω => Γ.part q p.1 ((p.2.1 a).1 (Γ.e x).1) (Γ.e x).2) ω :=
    (Γ.circ q _).comp_proj (f := fun p : A × Cellwise W I Ω => (p.1, (p.2.1 a).1 (Γ.e x).1)) (by fun_prop)
  rcases w with ⟨a, _ | q⟩ | w
  · exact ((part a none).op (· + ·) (IsProj.hasCirc (s := 0) (by fun_prop))).op (· + ·)
      (IsProj.hasCirc (s := 0) (by fun_prop))
  · exact (part a _).mono (by omega)
  · have h : IsProj fun p : A × Cellwise W I Ω =>
        (![p.2.2.1 (Γ.e x).2, p.2.2.2.1 (Γ.e x).1, p.2.2.2.2 (Γ.e x).2, 0, 0, 0, 0] : Fin 7 → F2) :=
      .cons (by fun_prop) (.cons (by fun_prop) (.cons (by fun_prop) (.const _)))
    exact ((IsProj.apply w).comp h).hasCirc

/-- On the input v(P), the output of the straight-line program is the table of `P`. -/
theorem exists_runs [DecidableEq Γ.Pr] (α : A) (P : Cellwise W I Ω) :
    ∃ t, (cubicShape Γ.Pr).Runs (Γ.words α P) t ∧
    t (cubicShape Γ.Pr).out = fun x => P.table (Γ.coin α) (Γ.e x) := by
  -- The five arguments of γ.
  let z (a : Fin 5) (x : X → F2) : F2 :=
    Γ.coin α ((P.1 a).1 (Γ.e x).1) (Γ.e x).2 + (P.1 a).2.1 (Γ.e x).1 + (P.1 a).2.2 (Γ.e x).2
  -- The value of each wire.
  refine ⟨Sum.elim (fun p => p.2.elim (z p.1) fun q => Γ.words α P (.inl (p.1, some q)))
    ![Γ.words α P (.inr 0), Γ.words α P (.inr 1), Γ.words α P (.inr 2), z 0 * z 1, fun x => cubic fun a => z a x,
      fun x => P.2.1 (Γ.e x).2 * cubic fun a => z a x, fun x => P.table (Γ.coin α) (Γ.e x)], ?_, rfl⟩
  -- Check the equation of each wire at each point.
  have sq (b : F2) : b * b = b := by rcases F2.eq_zero_or_one b with e | e <;> simp [e]
  rintro (⟨a, _ | q⟩ | w) <;> rw [cubicShape, Shape.gate_ofPairs] <;> funext x
  · rw [Sum.elim_inl, Sum.elim_inl, Option.elim_none, Option.elim_none,
      Finset.sum_image fun _ _ _ _ h => by simpa using h]
    simp only [z, words, coin, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Sum.elim_inl, Option.elim_some]
    ring
  · simp
  · fin_cases w
    · exact (add_zero _).symm
    · exact (add_zero _).symm
    · exact (add_zero _).symm
    · simp [words]
    · simp [words, cubic, sq, add_assoc]
    · simp [words]
    · rcases F2.eq_zero_or_one (P.2.2.1 (Γ.e x).1) with e | e <;>
        simp [words, Cellwise.table, sq, e, z, CharTwo.add_self_eq_zero]

end SeededWords

namespace CoinWords
variable {X W I Ω : Type} [Bits Ω] [Zero Ω] {word : Submodule F2 (Table X)} {ω : ℕ} (Γ : CoinWords word W I Ω ω)

/-- Coin maps, regarded as maps that ignore a public seed. -/
abbrev seeded (K' : Type) : SeededWords word W I K' Unit Ω ω where
  e := Γ.e
  Pr := Γ.Pr
  expand _ := ()
  part a _ := Γ.part a
  zero _ := by simp [Γ.zero]
  circ a i := (Γ.circ a i).comp_proj IsProj.id.snd
  mem a _ := Γ.mem a
  row_mem := Γ.row_mem
  col_mem := Γ.col_mem

end CoinWords

end Pke.Keys.W
