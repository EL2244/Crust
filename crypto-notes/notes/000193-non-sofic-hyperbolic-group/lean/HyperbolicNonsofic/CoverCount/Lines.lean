import HyperbolicNonsofic.VertexCount

/-!
# The code on an approximate cover

Permutations `p e` of a set `J` of sheets describe a cover of the 1-skeleton of `X`. A *lift* is a pair `(g, j)`, the
path over the boundary of the triangle `g` that starts on the sheet `j`. It need not close up. The lifts through one
edge of the cover form a *line*, which the coordinate `x i` identifies with `K`. A codeword is a function on the lifts
that has low degree on every line.
-/

noncomputable section

namespace HyperbolicNonsofic

open Equiv Finset

variable {J : Type} (p : Edge → Perm J) (i : Fin 3)

/-- The lift `(g, j)` enters its edge of type `i` on the sheet `entry p i g j`, which is the paper's `j_i`. -/
def entry (g : G) : Perm J := ![1, p (edge g 0), p (edge g 1) * p (edge g 0)] i

/-- It leaves that edge on the sheet `exit p i g j`, which is the paper's `j_(i+1)`. -/
def exit (g : G) : Perm J := p (edge g i) * entry p i g

/-- The line of type `i` through the lift `ω`. -/
def line (ω : G × J) (t : K) : G × J := (page ω.1 i t, (entry p i (page ω.1 i t)).symm (entry p i ω.1 ω.2))

/-- The paper's `V_i`: the functions that have degree less than `q / 2` on every line of type `i`. -/
def lineCode : LinearCode K (G × J) where
  carrier := {f | ∀ ω, f ∘ line p i ω ∈ RS}
  zero_mem' _ := RS.zero_mem
  add_mem' h h' ω := RS.add_mem (h ω) (h' ω)
  smul_mem' c _ h ω := RS.smul_mem c (h ω)

/-- The code `C`. -/
def code : LinearCode K (G × J) := lineCode p 0 ⊓ lineCode p 1 ⊓ lineCode p 2

variable {p i} {ω : G × J} {t : K} {f f' : G × J → K}

theorem mem_lineCode_of_mem_code (h : f ∈ code p) : ∀ i, f ∈ lineCode p i
  | 0 => h.1.1
  | 1 => h.1.2
  | 2 => h.2

/-! ## The lines of one type partition the lifts -/

@[simp] theorem fst_line : (line p i ω t).1 = page ω.1 i t := rfl

@[simp] theorem entry_line : entry p i (page ω.1 i t) (line p i ω t).2 = entry p i ω.1 ω.2 := by simp [line]

@[simp] theorem exit_line : exit p i (page ω.1 i t) (line p i ω t).2 = exit p i ω.1 ω.2 := by simp [exit]

@[simp] theorem line_self : line p i ω (ω.1.x i) = ω := by simp [line]

@[simp] theorem line_line : line p i (line p i ω t) = line p i ω := by ext1; simp [line]

variable [Fintype J] [DecidableEq J]

theorem sum_line (f : G × J → K) : ∑ ω' with line p i ω' = line p i ω, f ω' = ∑ t, f (line p i ω t) := by
  refine (sum_nbij' (line p i ω) (·.1.x i) (by simp) (by simp) (by simp) (fun ω' h => ?_) fun _ _ => rfl).symm
  rw [← (mem_filter.1 h).2, line_self]

theorem sum_eq_zero_of_lines (h : ∀ ω, ∑ t, f (line p i ω t) = 0) : ∑ ω, f ω = 0 := by
  rw [← sum_fiberwise_of_maps_to fun ω => mem_image_of_mem (line p i)]
  exact sum_eq_zero (forall_mem_image.2 fun ω _ => (sum_line f).trans (h ω))

/-! ## Products of codewords -/

/-- The product of two codewords is a cycle: it is orthogonal to every function of the edges of the cover. -/
theorem product_is_cycle (hf : f ∈ lineCode p i) (hf' : f' ∈ lineCode p i) (b : Edge → J → K) :
    ∑ ω, b (edge ω.1 i) (entry p i ω.1 ω.2) * (f ω * f' ω) = 0 :=
  sum_eq_zero_of_lines (p := p) (i := i) fun ω => by
    simp only [fst_line, edge_page, entry_line, ← mul_sum]
    exact mul_eq_zero_of_right _ (dual_RS.ge (hf' ω) _ (hf ω))

/-- As an orthogonal direct sum of Reed–Solomon codes, `V_i` is its own orthogonal complement. -/
theorem dual_lineCode (p : Edge → Perm J) (i : Fin 3) : (lineCode p i).dual = lineCode p i := by
  refine le_antisymm (fun f hf ω => dual_RS.le fun c hc => ?_) fun f hf f' hf' => ?_
  · -- Put the polynomial `c` on the line through `ω`, and zero on the others.
    have := hf (fun ω' => if line p i ω' = line p i ω then c (ω'.1.x i) else 0) fun ω' => by
      by_cases h : line p i ω' = line p i ω
      · simpa [Function.comp_def, h] using hc
      · simp only [Function.comp_def, line_line, h, ite_false]; exact RS.zero_mem
    simpa [dotProduct, ← sum_filter, sum_line] using this
  · simpa only [one_mul, dotProduct] using product_is_cycle hf' hf fun _ _ => 1

end HyperbolicNonsofic
