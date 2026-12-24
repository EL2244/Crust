import SixRounds.Birthday.Network

/-!
# Lists of uniform words

The game completes a chain by drawing all its missing entries, while the simulator adapts the last `w` of them to a new answer of
the cipher. The two have the same distribution (`Network.ex_solve`).
-/

noncomputable section
namespace SixRounds.Birthday

/-- A list of independent uniform words. -/
def words (W : Type) [Finite W] [Nonempty W] : ℕ → Law (List W)
  | 0 => .pure []
  | n + 1 => (unif W).bind fun y => (words W n).map (y :: ·)

variable {r : ℕ} {K Tag W X : Type} [Finite W] [Nonempty W]

@[simp] theorem ex_words_zero (φ : List W → ℝ) : (words W 0).ex φ = φ [] := rfl

theorem ex_words_succ (n : ℕ) (φ : List W → ℝ) :
    (words W (n + 1)).ex φ = (unif W).ex fun y => (words W n).ex fun ys => φ (y :: ys) := rfl

theorem ex_words_add (a b : ℕ) (φ : List W → ℝ) :
    (words W (a + b)).ex φ = (words W a).ex fun xs => (words W b).ex fun ys => φ (xs ++ ys) := by
  induction a generalizing φ with
  | zero => simp
  | succ a ih => simp only [Nat.add_right_comm a 1 b, ex_words_succ, ih, List.cons_append]

theorem words_eq_law (n : ℕ) : words W n = law (List.ofFn : (Fin n → W) → List W) := by
  induction n with
  | zero => simp only [words, funext fun f : Fin 0 → W => List.ofFn_zero (f := f), law_const]
  | succ n ih =>
    refine Law.ext' fun φ => ?_
    rw [ex_words_succ, ih, ex_law, ← ex_unif_equiv (Fin.consEquiv fun _ => W), ← unif_prod_unif, Law.ex_prod]
    simp only [ex_law, List.ofFn_succ]
    rfl

theorem length_of_mem_words {n : ℕ} {ys : List W} (h : ys ∈ (words W n).support) : ys.length = n := by
  rw [words_eq_law, mem_support_law] at h
  obtain ⟨f, rfl⟩ := h
  simp

/-- Adapting `w` rounds to a uniform block is the same as drawing them. -/
theorem Network.ex_solve [Finite X] [Nonempty X] (net : Network r K Tag W X) {d : Bool} {σ : Vertex r K X}
    (h : net.w ≤ ahead d σ) (φ : List W → ℝ) : ((unif X).ex fun x => φ (net.solve d σ x)) = (words W net.w).ex φ := by
  have bij : Function.Bijective fun f : Fin net.w → W => (net.walk d σ (List.ofFn f)).2.2 := by
    refine ⟨fun f g e => List.ofFn_injective ?_, fun x => ⟨fun i => (net.solve d σ x)[i.1]'(by simp [net.length_solve]), ?_⟩⟩
    · rw [← net.solve_walk h (List.length_ofFn (f := f)), ← net.solve_walk h (List.length_ofFn (f := g))]
      exact congrArg _ e
    · refine Eq.trans (congrArg (fun ys => (net.walk d σ ys).2.2) ?_) (net.walk_solve h x)
      exact List.ext_getElem (by simp [net.length_solve]) (by simp)
  rw [words_eq_law, ex_law, ← ex_unif_equiv (Equiv.ofBijective _ bij)]
  exact Law.ex_congr _ fun f => congrArg φ (net.solve_walk h List.length_ofFn)

end SixRounds.Birthday
