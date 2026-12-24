import TensorIsomorphism.Definitions.Assumptions
import TensorIsomorphism.Definitions.Ladder

/-!
# The ladders of codes, tensors and forms (Section 8)

These are the printed constructions. Where the paper leaves a choice open, the first candidate is taken.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix

variable {F : GF} {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] {k m n b v : ℕ}

/-! ## Choices -/

/-- The `q + 1` ratios `(p₁ : p₂)`. Here `some c` stands for `(1, c)` and `none` for `(0, 1)`. -/
abbrev Ratio (F : GF) : Type := Option F

/-- The ratio `(a : b)`. -/
def ratio (a b : F) : Ratio F := if a = 0 then none else some (b / a)

/-- The combination `p₁ A + p₂ B`. -/
def combine : Ratio F → V → V → V
  | some c, A, B => A + c • B
  | none, _, B => B

/-- The positions `0, …, n - 1`. There is one even if `n = 0`, so that Bob can always choose. -/
abbrev Position (n : ℕ) : Type := Fin (n - 1 + 1)

/-- The position of the first nonzero entry, or `0` if there is none. -/
def firstNonzero [DecidableEq V] (x : Fin n → V) : Position n :=
  (Fin.find? fun u : Position n => orZero x u ≠ 0).getD 0

/-- The first `r` vectors in the reduced echelon basis of a subspace. -/
def echelonBasis (U : Submodule F (Fin m → F)) (r : ℕ) : Mat F r m :=
  of fun i => ((List.ofFn fun j => echelon U j).filter (· ≠ 0)).getD i 0

/-- The first `r` echelon basis vectors of the space that is orthogonal to the vectors `c`. -/
def orthogonalTo (c : Fin k → Fin m → F) (r : ℕ) : Mat F r m := echelonBasis (LinearMap.ker (of c).mulVecLin) r

/-! ## Columns

A move is defined at every format, even one without columns. So a position `u` is a natural number, and entries that are
out of range read as zero. -/

/-- The unit vector `e_u`. For `u` in range it is `Pi.single u 1`. -/
def unitVector (u : ℕ) : Fin n → F := fun i => if i.val = u then 1 else 0

/-- For `u` in range this is `M.col u`. -/
def column (M : Mat F m n) (u : ℕ) : Fin m → F := fun i => orZero (M i) u

/-- For `u` in range this is `M.submatrix id u.succAbove`. -/
def deleteColumn (M : Mat F m n) (u : ℕ) : Mat F m (n - 1) :=
  of fun i j => orZero (M i) (if j.val < u then j else j + 1)

def firstNonzeroColumn (M : Mat F m n) : Position n := firstNonzero M.col

/-! ## Codes (Example 8.1) -/

/-- A child replaces one column by a combination of two public columns. Bob takes a position where his codeword `w M` is
nonzero, and a combination that is orthogonal to `w`. -/
def replaceColumn (F : GF) (k n : ℕ) : Move (Mat F k n) (Fin k → F) (Mat F k n) (Fin k → F) where
  Coins := (Fin k → F) × (Fin k → F)
  Child := Position n × Ratio F
  coins := unif _
  child := fun (u, p) M (f₁, f₂) => of fun i j => if j.val = u.val then combine p f₁ f₂ i else M i j
  correct := fun M w (f₁, f₂) => ((firstNonzero (w ᵥ* M), ratio (w ⬝ᵥ f₂) (-(w ⬝ᵥ f₁))), w)

/-- The ladder of codes. The bound on the weight of Bob's codeword falls by one at each level. -/
def codeLadder (F : GF) (k n : ℕ) : Ladder where
  L := n - k + 1
  X _ := Mat F k n
  G _ := GLn F k × Monomial F n
  W _ := Fin k → F
  μ _ := unif _
  mask _ := maskMatrix
  maskWitness _ g w := w ᵥ* g.1⁻¹.val
  Live j M w := w ≠ 0 ∧ hammingNorm (w ᵥ* M) ≤ n - k + 1 - j
  move _ := replaceColumn F k n
  top := law fun M => (M, orthogonalTo (fun u : Fin (k - 1) => column M u) 1 0)
  Z _ M := M.rank < k

/-! ## Moves on lists of slices -/

/-- One move and then another, treated as one move. -/
def Move.andThen {X W X' W' X'' W'' : Type} (first : Move X W X' W') (second : Move X' W' X'' W'') :
    Move X W X'' W'' where
  Coins := first.Coins × second.Coins
  Child := first.Child × second.Child
  coins := first.coins.prod second.coins
  child := fun (u, u') y (ρ, ρ') => second.child u' (first.child u y ρ) ρ'
  correct := fun y w (ρ, ρ') =>
    let (u, w') := first.correct y w ρ
    let (u', w'') := second.correct (first.child u y ρ) w' ρ'
    ((u, u'), w'')

@[inherit_doc] scoped infixr:80 " ⨟ " => Move.andThen

/-- A move from lists of `k` slices in `V` to lists of `k'` slices in `V'`. A witness has a coefficient for each
slice. -/
abbrev ListMove (F : GF) (k : ℕ) (V : Type) (k' : ℕ) (V' : Type) : Type 1 :=
  Move (Fin k → V) (Fin k → F) (Fin k' → V') (Fin k' → F)

/-- **Cut** replaces the last two slices by a combination of them. Bob takes the one that appears in his sum. -/
def cut : ListMove F k V (k - 1) V where
  Coins := Unit
  Child := Ratio F
  coins := .pure ()
  child p x _ i := if i.val < k - 2 then orZero x i else combine p (orZero x (k - 2)) (orZero x (k - 1))
  correct _ w _ :=
    let a := orZero w (k - 2)
    let b := orZero w (k - 1)
    (ratio a b, fun i => if i.val < k - 2 then orZero w i else if a = 0 then b else a)

open scoped Matrix.Module in
/-- The common form of Row, Col and Variable, in which `join` gives a slice `b` new entries. The old slices get zeros
there, and `b` new public slices get the unit vectors. Then a public invertible matrix mixes the list: slice `i` of
`R • x` is `∑ j, R i j • x j`. -/
def grow [Finite V] [Inhabited V] [Bits V] [Coded V] (join : V → (Fin b → F) → V') : ListMove F k V (k + b) V' where
  Coins := (Fin b → V) × GLn F (k + b)
  Child := Unit
  coins := unif _
  child := fun _ x (new, R) => R • Fin.append (fun i => join (x i) 0) fun j => join (new j) (Pi.single j 1)
  correct := fun _ w (_, R) => ((), Fin.append w 0 ᵥ* R⁻¹.val)

/-! ## Tensors (Theorem 8.2) -/

section Tensors
variable {n₁ n₂ n₃ : ℕ}

def addRow (M : Mat F m n) (r : Fin n → F) : Mat F (m + 1) n := of (Fin.snoc (fun i => M i) r)

def addColumn (M : Mat F m n) (c : Fin m → F) : Mat F m (n + 1) := (addRow Mᵀ c)ᵀ

/-- **Row** adds a row to every slice. -/
def row : ListMove F n₁ (Mat F n₂ n₃) (n₁ + n₃) (Mat F (n₂ + 1) n₃) := grow addRow

/-- **Col** adds a column to every slice. -/
def col : ListMove F n₁ (Mat F n₂ n₃) (n₁ + n₂) (Mat F n₂ (n₃ + 1)) := grow addColumn

/-- **Drop** projects away the span of the `u`-th columns of all slices, and deletes those columns. Bob takes a column
where his sum is nonzero. -/
def drop : ListMove F n₁ (Mat F n₂ n₃) n₁ (Mat F (n₂ - n₁) (n₃ - 1)) where
  Coins := Unit
  Child := Position n₃
  coins := .pure ()
  child u M _ i := orthogonalTo (fun j => column (M j) u) (n₂ - n₁) * deleteColumn (M i) u
  correct M w _ := (firstNonzeroColumn (∑ i, w i • M i), w)

end Tensors

/-- The schedule: from each format, the next format and the move that leads to it. The parties cut back to `n` slices,
add rows until there are `2 n`, and then apply Drop and restore the column. -/
def tensorStep (F : GF) (n : ℕ) (f : Format) :
    Σ f' : Format, ListMove F f.n₁ (Mat F f.n₂ f.n₃) f'.n₁ (Mat F f'.n₂ f'.n₃) :=
  if n < f.n₁ then ⟨⟨f.n₁ - 1, f.n₂, f.n₃⟩, cut⟩
  else if f.n₂ < 2 * n then ⟨⟨f.n₁ + f.n₃ - 1, f.n₂ + 1, f.n₃⟩, row ⨟ cut⟩
  else ⟨⟨f.n₁ + (f.n₂ - f.n₁) - 1, f.n₂ - f.n₁, f.n₃ - 1 + 1⟩, drop ⨟ col ⨟ cut⟩

/-- The format of each level. -/
def tensorFormat (F : GF) (n : ℕ) : ℕ → Format
  | 0 => ⟨n, n, n⟩
  | j + 1 => (tensorStep F n (tensorFormat F n j)).1

/-- The ladder of tensors. The bound on the rank is `n` less the number of Drops so far. -/
def tensorLadder (F : GF) (n : ℕ) : Ladder where
  L := (n - 1) * (n ^ 2 + n) + n ^ 2 + 1
  X j := Tensor F (tensorFormat F n j)
  G j := GLn F (tensorFormat F n j).n₁ × GLn F (tensorFormat F n j).n₂ × GLn F (tensorFormat F n j).n₃
  W j := Fin (tensorFormat F n j).n₁ → F
  μ _ := unif _
  mask _ := maskTensor
  maskWitness _ g w := w ᵥ* g.1⁻¹.val
  Live j M w := w ≠ 0 ∧ (∑ i, w i • M i).rank ≤ n - (j + n - 1) / (n ^ 2 + n)
  move j := (tensorStep F n (tensorFormat F n j)).2
  top := law fun M => (M, unitVector 0)
  Z _ M := ¬LinearIndependent F M

/-! ## Forms (Theorem 8.3) -/

variable {τ : FormType}

/-- The bilinear form of a form. For a polynomial `f` it is `f (x + y) - f x - f y`. -/
def Form.bilinear (f : Form F τ v) : Mat F v v := if τ = .quadratic then f.matrix + f.matrixᵀ else f.matrix

def Form.addVariable (f : Form F τ v) (c : Fin (τ.gain v) → F) : Form F τ (v + 1) :=
  Fin.snoc (α := fun j : Fin (v + 1) => Fin (τ.gain j) → F) f c

/-- **Variable** adds a variable to every form. -/
def newVariable : ListMove F k (Form F τ v) (k + τ.gain v) (Form F τ (v + 1)) := grow Form.addVariable

/-- **Drop** for forms restricts them to vectors `x` with `x_u = 0` and `Bᵢ(x, e_u) = 0` for all `i`. -/
def restrict : ListMove F k (Form F τ v) k (Form F τ (v - (k + 1))) where
  Coins := Unit
  Child := Position v
  coins := .pure ()
  child u f _ i := (f i).subst (orthogonalTo (vecCons (unitVector u) fun j => column (f j).bilinear u) _)
  correct f w _ := (firstNonzeroColumn (∑ i, w i • f i).bilinear, w)

/-- The schedule, for `k` forms in `v` variables. The parties cut back to `n` forms, add variables until there are
`2 n + 1`, and then restrict. -/
def formStep (F : GF) (τ : FormType) (n k v : ℕ) : Σ f' : ℕ × ℕ, ListMove F k (Form F τ v) f'.1 (Form F τ f'.2) :=
  if n < k then ⟨(k - 1, v), cut⟩
  else if v ≤ 2 * n then ⟨(k + τ.gain v - 1, v + 1), newVariable ⨟ cut⟩
  else ⟨(k, v - (k + 1)), restrict⟩

/-- The pair `(k, v)` of each level. -/
def formFormat (F : GF) (τ : FormType) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, n)
  | j + 1 => (formStep F τ n (formFormat F τ n j).1 (formFormat F τ n j).2).1

/-- The number of levels from one Drop to the next. -/
def formPeriod (τ : FormType) (n : ℕ) : ℕ := (∑ v ∈ Finset.Icc n (2 * n), τ.gain v) + 1

/-- The ladder of forms. Again the bound on the rank is `n` less the number of Drops so far. -/
def formLadder (F : GF) (τ : FormType) (n : ℕ) : Ladder where
  L := n * formPeriod τ n
  X j := Fin (formFormat F τ n j).1 → Form F τ (formFormat F τ n j).2
  G j := GLn F (formFormat F τ n j).1 × GLn F (formFormat F τ n j).2
  W j := Fin (formFormat F τ n j).1 → F
  μ _ := unif _
  mask _ := maskForms
  maskWitness _ g w := w ᵥ* g.1⁻¹.val
  Live j f w := w ≠ 0 ∧ (∑ i, w i • f i).bilinear.rank ≤ n - j / formPeriod τ n
  move j := (formStep F τ n (formFormat F τ n j).1 (formFormat F τ n j).2).2
  top := law fun f => (f, unitVector 0)
  Z _ f := ¬LinearIndependent F fun i => (f i).bilinear

end TensorIsomorphism
