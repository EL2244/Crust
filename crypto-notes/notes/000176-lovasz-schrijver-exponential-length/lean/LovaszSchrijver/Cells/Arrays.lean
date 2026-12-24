import Shared.Probability.Part

/-!
# Arrays with one marked entry

There are several arrays `a (j, ·)` of independent uniform entries, and a uniform index `i j` into each. We compare the
arrays with the marks `marked i a`, which consist of the indices and the entries found there. Both kinds of cells have this
form (Step 1 of Lemma 4.4). A column is a tuple of arrays, and its cell is given by the marks. For rows it is the other way
round: the cell lists the allowed pointers of each edge in an array, and the row marks one of them.
-/

noncomputable section

namespace LSLowerBound.Arrays
open Classical
variable {S : Type}

/-! ## Keeping some entries and averaging over the others -/

section Keep
variable {Pos : Type} [Finite Pos] [Finite S] [Nonempty S] {P Q R : Set Pos} {f g : (Pos → S) → ℝ}

/-- The conditional expectation of `f`, given the entries at the positions in `P`. -/
def keep (P : Set Pos) (f : (Pos → S) → ℝ) (a : Pos → S) : ℝ := (unif (Pos → S)).ex fun b => f (P.piecewise a b)

theorem ex_piecewise (P : Set Pos) (f : (Pos → S) → ℝ) :
    ((unif (Pos → S)).ex fun a => (unif (Pos → S)).ex fun b => f (P.piecewise a b)) = (unif (Pos → S)).ex f := by
  rw [Law.ex_comm, ← ex_unif_comp (law_piecewise (K := fun _ => S) (· ∈ P)) f, ex_unif_pair]
  rfl

theorem dependsOn_keep (P : Set Pos) (f : (Pos → S) → ℝ) : DependsOn (keep P f) P := fun a b e =>
  Law.ex_congr _ fun c => congrArg f <| funext fun p => by grind [Set.piecewise]

theorem keep_pos (P : Set Pos) (hf : ∀ a, 0 ≤ f a) {a : Pos → S} (h : 0 < f a) : 0 < keep P f a := by
  refine lt_of_lt_of_le ?_ (Law.mass_mul_le_ex _ (fun b => hf (P.piecewise a b)) a)
  rw [Set.piecewise_same]
  exact mul_pos (Law.mass_pos (mem_support_unif a)) h

theorem ex_mul_keep (hg : DependsOn g P) (f : (Pos → S) → ℝ) :
    ((unif (Pos → S)).ex fun a => g a * keep P f a) = (unif (Pos → S)).ex fun a => g a * f a := by
  rw [← ex_piecewise P fun a => g a * f a]
  refine Law.ex_congr _ fun a => (Law.ex_const_mul ..).symm.trans (Law.ex_congr _ fun b => ?_)
  rw [hg (P.piecewise_eqOn a b)]

theorem keep_keep (h : R ⊆ P) (f : (Pos → S) → ℝ) (a : Pos → S) : keep R (keep P f) a = keep R f a := by
  refine Eq.trans ?_ (ex_piecewise P fun b => f (R.piecewise a b))
  refine Law.ex_congr _ fun b => Law.ex_congr _ fun c => congrArg f (funext fun p => ?_)
  have := @h p
  grind [Set.piecewise]

/-- Two functions are independent, given the entries that both of them read. -/
theorem keep_mul (hf : DependsOn f P) (hg : DependsOn g Q) (h : ∀ p ∈ P, p ∈ Q → p ∈ R) (a : Pos → S) :
    keep R (fun a => f a * g a) a = keep R f a * keep R g a := by
  rw [keep, ← ex_piecewise P, keep, keep, ← Law.ex_prod_mul, Law.ex_prod]
  refine Law.ex_congr _ fun b => Law.ex_congr _ fun c => ?_
  exact congrArg₂ _ (hf fun p hp => by grind [Set.piecewise]) (hg fun p hp => by grind [Set.piecewise])

end Keep

/-! ## Marks -/

variable {J P : Type}

/-- The positions that the indices pick out. -/
def point (i : J → P) : Set (J × P) := Function.graph i

/-- The indices, together with the entries found there. -/
def marked (i : J → P) (a : J × P → S) : J → P × S := fun j => (i j, a (j, i j))

theorem marked_congr {i : J → P} {a b : J × P → S} (h : ∀ p ∈ point i, a p = b p) : marked i a = marked i b :=
  funext fun j => congrArg (i j, ·) (h _ rfl)

theorem dependsOn_marked (i : J → P) (v : (J → P × S) → ℝ) : DependsOn (fun a => v (marked i a)) (point i) :=
  fun _ _ h => congrArg v (marked_congr h)

variable [Finite J] [Finite P] [Finite S] [Nonempty S]

/-- Uniform arrays that agree with the given marks. -/
def planted (m : J → P × S) : Law (J × P → S) :=
  law fun (decoys : J × P → S) p => if p.2 = (m p.1).1 then (m p.1).2 else decoys p

theorem ex_planted_marked (i : J → P) (a : J × P → S) (f : (J × P → S) → ℝ) :
    (planted (marked i a)).ex f = keep (point i) f a := by
  refine (ex_law ..).trans (Law.ex_congr _ fun b => congrArg f (funext fun ⟨j, p⟩ => ?_))
  by_cases h : p = i j <;> simp [Set.piecewise, point, marked, h, eq_comm (a := i j)]

variable [Nonempty P]

/-- The marks are uniform. -/
theorem ex_marked (F : (J → P × S) → ℝ) :
    ((unif (J → P)).ex fun i => (unif (J × P → S)).ex fun a => F (marked i a)) = (unif (J → P × S)).ex F := by
  let zip : (J → P) × (J → S) ≃ (J → P × S) := (Equiv.arrowProdEquivProdArrow ..).symm
  rw [← ex_unif_equiv zip, ex_unif_pair]
  refine Law.ex_congr _ fun i => ex_unif_comp (e := fun (a : J × P → S) j => a (j, i j)) ?_ fun e => F (zip (i, e))
  rw [law, unif_fun, unif_fun]
  exact Law.pi_map_comp (fun _ : J × P => unif S) (e := fun j => (j, i j)) fun _ _ h => congrArg Prod.fst h

/-- The marks may be drawn first and the arrays afterwards. -/
theorem ex_planted (φ : (J → P × S) → (J × P → S) → ℝ) :
    ((unif (J → P × S)).ex fun m => (planted m).ex (φ m)) =
      (unif (J → P)).ex fun i => (unif (J × P → S)).ex fun a => φ (marked i a) a := by
  rw [← ex_marked]
  refine Law.ex_congr _ fun i => Eq.trans (Law.ex_congr _ fun a => ?_) (ex_piecewise (point i) _)
  refine (ex_planted_marked ..).trans (Law.ex_congr _ fun b => ?_)
  rw [marked_congr (a := (point i).piecewise a b) (b := a) fun p hp => ite_eq_left hp]

end LSLowerBound.Arrays
