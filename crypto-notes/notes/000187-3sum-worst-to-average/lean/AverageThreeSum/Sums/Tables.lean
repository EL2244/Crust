import AverageThreeSum.Method.Subtract
import AverageThreeSum.Sums.Forms.Decision
import AverageThreeSum.Sums.Hashing
import AverageThreeSum.Sums.Listing
import AverageThreeSum.Sums.Transform

/-!
# The reduction for tables (Section 2.5, Propositions 6.6 and 6.8)

The arrays of the input are divided into segments of length `r`. Three segments that fit together form a *piece*, and
all pieces get the same masks. A transform counts the candidates at one triple of every piece, and the solver covers all
the triples of one piece. For arrays of length `N'` and `K` copies, the transforms cost `N'² / K`, and the solver's work
is proportional to `K`.

In the paper the solver's group has slightly more than `N'` elements. Here it may have fewer, since a solver for short
vectors also serves for longer ones, by ignoring the extra coordinates.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles MerklePuzzles.Sums Filter Matrix
set_option synthInstance.maxSize 2000

/-! ## Splitting a vector into two -/

section
variable {F : Type} [AddCommGroup F] {a b m : ℕ}

variable (m) in
/-- The first `m` coordinates of two vectors that are written one after the other. -/
def joined (p : (Fin a → F) × (Fin b → F)) (l : Fin m) : F :=
  if left : l.val < a then p.1 ⟨l, left⟩ else if right : l.val - a < b then p.2 ⟨l - a, right⟩ else 0

theorem joined_add (p p' : (Fin a → F) × (Fin b → F)) : joined m (p + p') = joined m p + joined m p' := by
  funext l
  simp only [joined, Pi.add_apply]
  split_ifs <;> simp

theorem joined_surjective (le : m ≤ a + b) : Function.Surjective (joined m : (Fin a → F) × (Fin b → F) → _) := by
  intro v
  refine ⟨(fun l => if h : l.val < m then v ⟨l, h⟩ else 0, fun l => if h : a + l < m then v ⟨a + l, h⟩ else 0), ?_⟩
  funext l
  by_cases left : l.val < a
  · simp [joined, left]
  · simp [joined, left, show l.val - a < b by omega, Nat.add_sub_cancel' (not_lt.1 left)]

theorem hasZero_comp {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (φ : G' →+ G) (onto : Function.Surjective φ)
    (W : Table (Fin 3) G F) : (HasZero fun e : Fin 3 × G' => W (e.1, φ e.2)) ↔ HasZero W := by
  simp only [HasZero, triples_sum, Prod.exists, onto.exists, map_neg, map_add]

end

variable [Scale] [Model] {q : ℕ → ℕ} [∀ N, Fact (q N).Prime] [Param q] [Small q] {good : Set ℕ} {a : ℝ}

omit [Small q] in
theorem local_joined (m a b : ℕ → ℕ) [Param m] [Param a] [Param b] :
    Local fun N (p : Vec (q N) (a N) × Vec (q N) (b N)) => joined (m N) p := by
  unfold joined
  locality

/-! ## The reduction -/

/-- A table whose arrays consist of `q ^ ν₀` segments of length `q ^ ν₁`. -/
abbrev Segmented (q ν₀ ν₁ d : ℕ) : Type := Table (Fin 3) (Vec q ν₀ × Vec q ν₁) (Vec q d)

/-- **Proposition 6.6.** The table has `N ^ h` segments of length `N ^ σ`, there are `N ^ k` copies, and a shortened
entry takes `N ^ c` values. The last two hypotheses are the two terms of the cost (2.1). -/
theorem ListsZeros.clearsTable {ν₁ D κ : ℕ → ℕ} [Param ν₁] [Small ν₁] [Param D] [Small D] [Param κ] [Small κ]
    {h σ k c L : ℝ} (lists : ListsZeros good (fun N => triples (Vec (q N) (ν₁ N))) (fun N => Vec (q N) (D N + κ N)) L)
    (ν₀ d : ℕ → ℕ) [Param ν₀] [Small ν₀] [Param d] [Small d]
    (segments : Grows (fun N => q N ^ ν₀ N) h) (length : Grows (fun N => q N ^ ν₁ N) σ)
    (copies : Grows (fun N => q N ^ D N) k) (values : Grows (fun N => q N ^ κ N) c) (rare : ∀ N, 4 + ν₀ N ≤ D N + κ N)
    (transforms : 2 * σ + h + c ≤ a) (solver : 2 * h + k + L ≤ a) :
    Clears good a fun N (W : Segmented (q N) (ν₀ N) (ν₁ N) (d N)) (_ : Unit) => HasZero W := by
  obtain ⟨_, _, _⟩ : 0 ≤ h ∧ 0 ≤ σ ∧ 0 ≤ c := ⟨segments.nonneg, length.nonneg, values.nonneg⟩
  have : Sized (fun N => Vec (q N) (ν₁ N) × Vec (q N) (ν₁ N)) 0 := .infer
  -- The entries that one triple `j` meets in all the pieces form a table, a row of Figure 2. Everything in it is
  -- shortened in the same way, so one transform counts the candidates in all its blocks.
  have rows : Fast a fun N (p : Segmented (q N) (ν₀ N) (ν₁ N) (d N) ×
      (Vec (q N) (ν₁ N) × Vec (q N) (ν₁ N) → Matrix (Fin (κ N)) (Fin (d N)) (ZMod (q N)))) j e =>
    p.2 j *ᵥ across p.1 j e := Fast.of_local
  have counter := (rows.each (fast_zeros_through q ν₀ κ)).step fun N _ counts (block : Vec (q N) (ν₀ N) × _) =>
    counts block.2 block.1
  have accidents (N : ℕ) : 16 * q N ^ ν₀ N ≤ q N ^ (D N + κ N) :=
    calc 2 ^ 4 * q N ^ ν₀ N ≤ q N ^ 4 * q N ^ ν₀ N := by gcongr; exact (Fact.out : (q N).Prime).two_le
      _ ≤ _ := (pow_add ..).ge.trans (Nat.pow_le_pow_right (NeZero.pos _) (rare N))
  have blocks := lists.clears (a := a) (by locality) (fun N (W : Segmented (q N) (ν₀ N) (ν₁ N) (d N)) g => piece W g)
    (by locality) (counter.of_eq fun N p => funext fun block => Finset.sum_congr rfl fun g _ => by
      simp only [sum_piece]; simp only [triples_sum, mulVec_add]) (.of_forall accidents)
  -- Every triple of the table lies in a block.
  exact blocks.whole.comp (Fast.of_local (f := fun _ W => W)) fun N W _ =>
    (Prod.exists.trans exists_comm).trans ((exists_congr fun _ => Prod.exists.symm).trans (exists_zero_iff_piece W))

/-- For some length `n ≤ N ^ (g / 3)`, search with a target over `Γ` has solvers with `n p / √S ≥ N ^ k`. This is the
square root of their advantage over the textbook algorithm, and it will be the number `K` of copies. -/
def Saves (good : Set ℕ) (Γ : ℕ → Type) [∀ N, AddCommGroup (Γ N)] [∀ N, Finite (Γ N)] [∀ N, Stored (Γ N)] (g k : ℝ) :
    Prop :=
  ∃ n ι, Param n ∧ About n ι ∧ ι ≤ g / 3 ∧ SearchesLists good n Γ (2 * (ι - k))

/-- **Proposition 6.8.** If the solver's group has at most about `N' = N ^ g ≥ N` elements, then tables of length `N'`
are solved at the cost `N'² / K`. -/
theorem Saves.solvesTables {m : ℕ → ℕ} [Param m] [Small m] {g k : ℝ} (h : Saves good (fun N => Vec (q N) (m N)) g k)
    (order : Grows (fun N => q N ^ m N) g) (one : 1 ≤ g) (pos : 0 < k) (lt : 2 * g - k < a) (linear : g ≤ a) :
    SolvesTables q good a := by
  obtain ⟨n, ι, _, size, third, solvers⟩ := h
  have := Param.pow order.poly
  have := Grows.length
  obtain ⟨ν, param, small, whole, room⟩ := exists_pow_ge (a := g) q fun N => N * 6 + q N ^ m N
  have longer (N : ℕ) : m N ≤ ν N :=
    (Nat.pow_le_pow_iff_right (Fact.out : (q N).Prime).one_lt).1 ((Nat.le_add_left ..).trans (room N))
  refine ⟨ν, param, small, whole.mono, fun N => (Nat.le_add_right ..).trans (room N), fun d _ _ => ?_⟩
  suffices Clears good a fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (d N))) (_ : Unit) => HasZero W from
    this.computes.step fun _ _ answer => answer ()
  -- The reduction is one-sided, so we can run it with each of the solvers.
  refine .of_cases (solvers.imp fun case ⟨s, x, saving, solver⟩ => ?_)
  obtain ⟨_, _⟩ := solver.nonneg
  obtain ⟨δ, _, _, _⟩ : ∃ δ > 0, 3 * δ ≤ k ∧ 2 * g - k + 3 * δ ≤ a := ⟨min k (a - (2 * g - k)) / 3, by grind⟩
  -- The segments have length about `n / p`, there are about `K` copies, and a hashed entry takes more values than there
  -- are segments.
  obtain ⟨σ, ν₁, _, _, _, _, length⟩ :=
    exists_dimension q (x := ι + x + δ) (y := ι + x + 2 * δ) (by linarith) (by linarith)
  obtain ⟨k', D, _, _, _, _, copies⟩ := exists_dimension q (x := k) (y := k + δ) pos.le (by linarith)
  obtain ⟨ν₀, _, _, segments, cover⟩ := length.exists_quotient whole (by linarith) 0
  obtain ⟨κ, _, _, values, rare⟩ := copies.exists_quotient segments (by linarith) 4
  -- One of the solver's vectors holds a place within a segment and a hashed entry.
  have fits (N : ℕ) : m N ≤ ν₁ N + (D N + κ N) := by have := longer N; have := cover N; have := rare N; omega
  have fitted := solver.of_surjective _ (fun _ => joined_add) (fun N => joined_surjective (fits N))
    (local_joined m ν₁ fun N => D N + κ N)
  have lists := fitted.listsTriples size (by linarith) length (by linarith)
  have clears := lists.clearsTable (a := a) ν₀ d segments length.grows copies.grows values rare
    (by linarith) (by linarith)
  have := local_joined (q := q) ν ν₀ ν₁
  have divide : Fast a fun N (W : Table (Fin 3) (Vec (q N) (ν N)) (Vec (q N) (d N)))
    (e : Fin 3 × Vec (q N) (ν₀ N) × Vec (q N) (ν₁ N)) => W (e.1, joined (ν N) e.2) := have := length.grows; .of_local
  exact clears.comp divide fun N W _ =>
    hasZero_comp (.mk' _ joined_add) (joined_surjective (by have := cover N; omega)) W

end AverageThreeSum
