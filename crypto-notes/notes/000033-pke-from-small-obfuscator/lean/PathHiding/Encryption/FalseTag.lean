import PathHiding.Encryption.Worlds

/-!
# Even the sender cannot detect the lie (Section 4.2, and Step 2 of Theorem 9.3b)

The parts of the target are made uniform one at a time. The secret `x` is fixed throughout, so nothing here assumes that it
is hidden.

For part `j`, the trace is rebuilt from key `j` punctured at the sender's word, and from its value there. That value looks
uniform. Its tag then masks the output of step `j`, so its block can be exchanged for a fresh one in the ciphertext.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Function

variable {N d : ℕ}

/-! ## Rebuilding the trace from a punctured key -/

namespace Generators
variable (G : Generators N) (k : Keys N) (x : Secret N) (j : Fin (3 * N + 1))

/-- The key trees, if all that is known of key `j` is its sibling states `L` along `z`. -/
def puncturedTrees (z : Str d) (L : Fin d → Str N) : KeyTrees N :=
  fun l p => ((G.tree.punctured d).walk (if l = j then dummy z L 0 else whole (k l)) p).2.1

theorem puncturedTrees_eq (κ : Str N) (z : Str d) {l : Fin (3 * N + 1)} {p : List F2}
    (off : l = j → Differ p (List.ofFn z)) :
    G.puncturedTrees k j z (G.tree.coPath κ z) l p = G.keyTrees (update k j κ) l p := by
  simp only [puncturedTrees, keyTrees]
  split_ifs with h
  · rw [TreeProgram.walk_dummy _ _ _ (off h).branchesOff, h, update_self, whole]
  · rw [TreeProgram.walk_whole, update_of_ne h, whole]

/-- The paper's map `F`. Its arguments are key `j` punctured at the sender's word, the string `u` taken from step `j`, and
the target as far as part `j`. -/
def rebuild (y : Blocks N) (L : Fin (wordLength N j) → Str N) (u t : Tag N) : Trace N :=
  G.traceWith (G.puncturedTrees k j (wordLeaf x y j) L) j u x (G.complete k x (j + 1) t)

/-- With `κ` as key `j`, it rebuilds the true trace, whatever part `j` of the target is. -/
theorem rebuild_eq {t : Tag N} (fresh : ¬G.Collides (G.keyTrees k) x j t.1) (κ : Str N) (w : LeafValue N) :
    G.rebuild k x j t.1 (G.tree.coPath κ (wordLeaf x t.1 j)) (G.masked k x t.1 j (G.tree.value κ (wordLeaf x t.1 j)))
      (setPart j w t) = G.trueTrace (update k j κ) x (G.complete (update k j κ) x (j + 1) (setPart j w t)) := by
  rw [G.complete_congr k x _ _ fun l lt => update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_gt lt)) κ k, rebuild]
  have same : SameBefore j (G.complete k x (j + 1) (setPart j w t)).1 t.1 := fun l lt =>
    (G.sameBefore_complete k x _ _ l (Nat.lt_add_right 1 lt)).trans (sameBefore_setPart j w t l lt)
  generalize G.complete k x (j + 1) (setPart j w t) = t' at same
  refine G.trace_eq (fun l p off => G.puncturedTrees_eq k j κ _ fun eq => ?_) ?_ ?_
  · rw [ofFn_wordLeaf, ← same.word x, ← eq]
    exact off eq
  · rintro ⟨i, c, rfl, hit⟩
    refine fresh ⟨i, c, rfl, ?_⟩
    rwa [keyTrees, update_of_ne Fin.castSucc_lt_succ.ne, same i i.val.lt_succ_self,
      SameBefore.overlap (fun l lt => same l (Nat.lt_add_right 1 lt)) x] at hit
  · rintro i rfl
    rw [TreeProgram.value, ofFn_wordLeaf, Fin.val_castSucc, word_eq_cons, masked, dite_eq_left i.2,
      SameBefore.overlap (i := i) same x]
    simp only [outputs, keyTrees, update_self, update_of_ne Fin.castSucc_lt_succ.ne', TreeProgram.walk_append, add_assoc]
    rfl

theorem hasCirc_complete {c : ℕ} (step : ∀ j : Fin (3 * N + 1), HasCirc (fun t => setPart j (G.trueValue k x j t) t) c)
    (n : ℕ) : ∀ j, 3 * N + 1 ≤ j + n → HasCirc (G.complete k x j) (n * c) := by
  induction n with
  | zero => exact fun j le => IsProj.id.hasCirc.congr (G.complete_end k x le)
  | succ n ih =>
    intro j le
    by_cases lt : j < 3 * N + 1
    · exact (((ih (j + 1) (by omega)).comp (step ⟨j, lt⟩)).congr (G.complete_succ k x ⟨j, lt⟩)).mono (Nat.succ_mul ..).ge
    · exact IsProj.id.hasCirc.congr (G.complete_end k x (Nat.not_lt.1 lt))

/-- The law of the trace in hybrid `j`. -/
def traces (j : ℕ) : Law (Trace N) :=
  (unif (Keys N)).bind fun k => law fun t : Tag N => G.trueTrace k x (G.complete k x j t)

end Generators

/-- Key `j` may be drawn last. -/
theorem redraw_key {Z Ω : Type} [Finite Ω] [Nonempty Ω] (j : Fin (3 * N + 1)) (f : Keys N → Ω → Z) :
    ((unif (Keys N)).bind fun k => law (f k)) =
      (unif (Keys N)).bind fun k => (unif Ω).bind fun ω => law fun κ : Str N => f (update k j κ) ω := by
  conv_lhs => rw [unif_pi fun _ => Str N, ← Law.pi_resample_one _ j, ← unif_pi, Law.bind_bind]
  exact congrArg (unif (Keys N)).bind (funext fun k => Law.bind_comm (unif (Str N)) (unif Ω) fun κ ω =>
    .pure (f (update k j κ) ω))

/-- Part `j` of a uniform target may be drawn again. -/
theorem redraw_part (j : ℕ) : (law fun p : Tag N × LeafValue N => setPart j p.2 p.1) = unif (Tag N) := by
  refine law_of_surjective (AddMonoidHom.mk' (fun p : Tag N × LeafValue N => setPart j p.2 p.1) fun p q => ?_)
    fun t => ⟨(t, t, if h : j < 3 * N then t.1 ⟨j, h⟩ else 0), Prod.ext (funext fun l => ?_) (ite_self _)⟩
  · refine Prod.ext (funext fun l => ?_) ?_ <;> simp only [setPart, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
      split_ifs <;> rfl
  · exact ite_eq_right_iff.2 (by rintro rfl; exact dite_eq_left l.2)

namespace Scheme

/-! ## The reduction is small -/

theorem small_part : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k x (j : Fin (3 * N + 1)),
    Small A.size e fun t => setPart j (K.trueValue k x j t) t := by
  small

theorem small_traceWith : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A →
    ∀ k x (j : Fin (3 * N + 1)) (z : Str (wordLength N j)),
      Small A.size e fun p : (Fin (wordLength N j) → Str N) × Tag N × Tag N =>
        K.traceWith (K.puncturedTrees k j z p.1) j p.2.1 x p.2.2 := by
  have next : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ j : Fin (3 * N + 1), Small A.size e
      fun q : Punctured (Str N) (LeafValue N) (wordLength N j) × F2 => (K.tree.punctured _).next q.1 q.2 := by small
  simp only [Generators.traceWith, trace, Generators.outputs, Generators.puncturedTrees, TreeProgram.walk_cons,
    TreeProgram.walk_append]
  small

theorem small_rebuild : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k x (j : Fin (3 * N + 1)) y,
    Small A.size e fun p : (Fin (wordLength N j) → Str N) × Tag N × Tag N => K.rebuild k x j y p.1 p.2.1 p.2.2 := by
  apply Exists.intro
  intro N A K h k x j y
  have := K.hasCirc_complete k x (fun j => (small_part.choose_spec h k x j).hasCirc) (3 * N + 1) (j + 1) (by omega)
  small [small_traceWith]

/-! ## One part of the target -/

/-- The true part `j` looks like a fresh one, when everything but key `j` is fixed. -/
theorem part_alike : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k x (j : Fin (3 * N + 1)) (t : Tag N),
    ¬K.Collides (K.keyTrees k) x j t.1 →
      (law fun κ => K.trueTrace (update k j κ) x (K.complete (update k j κ) x j t)) ∼[A, e]
        (unif (LeafValue N)).bind fun w =>
          law fun κ => K.trueTrace (update k j κ) x (K.complete (update k j κ) x (j + 1) (setPart j w t)) := by
  obtain ⟨_, punctured⟩ : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A →
      ∀ (j : Fin (3 * N + 1)) (z : Str (wordLength N j)), (law fun κ => (K.tree.coPath κ z, K.tree.value κ z)) ∼[A, e] unif _ :=
    ⟨_, fun {_ A K} h j => punctured_alike.choose_spec (TreeProgram.Generates.intro (P := K.tree) (A := A)
      (by small) (by small) (.of_indist h.secure.children) (.of_indist h.secure.leaf)) (by small)⟩
  apply Exists.intro
  intro N A K h k x j t fresh
  have reduction := small_rebuild.choose_spec h k x j t.1
  replace punctured := punctured h j (wordLeaf x t.1 j)
  exact calc (law fun κ => K.trueTrace (update k j κ) x (K.complete (update k j κ) x j t))
    _ = (law fun κ => (K.tree.coPath κ (wordLeaf x t.1 j), K.tree.value κ (wordLeaf x t.1 j))).map fun p =>
          K.rebuild k x j t.1 p.1 (K.masked k x t.1 j p.2) (setPart j p.2 t) := by
      rw [law_map]
      exact law_congr fun κ => by rw [K.rebuild_eq k x j fresh, K.complete_succ, Generators.trueValue, update_self]
    _ ∼[A, _] (unif (_ × LeafValue N)).map fun p => K.rebuild k x j t.1 p.1 (K.masked k x t.1 j p.2) (setPart j p.2 t) :=
      punctured.map _ (by small)
    _ = (unif (LeafValue N)).bind fun w =>
          (unif (_ × LeafValue N)).map fun p => K.rebuild k x j t.1 p.1 (K.masked k x t.1 j p.2) (setPart j w t) := by
      simp only [unif_map, law_prod (Ω := LeafValue N)]
      rw [Law.bind_comm]
      exact congrArg (Law.bind _) (funext fun L => K.masked_independent k x (K.rebuild k x j t.1 L) j t)
    _ ∼[A, _] (unif (LeafValue N)).bind fun w =>
          (law fun κ => (K.tree.coPath κ (wordLeaf x t.1 j), K.tree.value κ (wordLeaf x t.1 j))).map fun p =>
            K.rebuild k x j t.1 p.1 (K.masked k x t.1 j p.2) (setPart j w t) :=
      .fix fun w => punctured.symm.map _ (by small)
    _ = _ := by simp only [law_map, K.rebuild_eq k x j fresh]

theorem traces_alike : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ x (j : Fin (3 * N + 1)),
    K.traces x j ∼[A, e] K.traces x (j + 1) := by
  apply Exists.intro
  intro N A K h x j
  have redrawn (k : Keys N) :=
    (law_comp (redraw_part j) fun t : Tag N => K.trueTrace k x (K.complete k x (j + 1) t)).symm
  rw [Generators.traces, Generators.traces, funext redrawn, redraw_key j, redraw_key (Ω := Tag N × LeafValue N) j]
  simp only [← unif_prod_unif (Ω := LeafValue N), Law.prod_bind]
  exact .fix fun k => .fix_unless 2 ((K.pr_collides (K.keyTrees k) x j).trans (by push_cast; linarith [h.rare]))
    (part_alike.choose_spec h k x j)

/-! ## From the trace to the view -/

/-- Runs the simulators. The output of Start is not part of the trace, because it follows from the rest. -/
def simulate (K : Scheme N) (x : Secret N) (D : Trace N) : Law K.View :=
  K.world
    ((unif (Branch N)).bind fun b => law (K.startEncoding.enc (dummy x
      (fun n => ((sibling x n).foldl shiftIn 0, D.1 n, K.tree.walk b.1 (sibling x n), b.2))
      (D.2.2.1 + ∑ i, (D.2.1 i).2 (x i)))))
    (Law.pi fun i => law ((K.stepEncoding i).enc (dummy (overlap x D.2.2.1.1 i) (D.2.1 i).1 (D.2.1 i).2))) D.2.2

theorem simulated_eq (K : Scheme N) (k : Keys N) (x : Secret N) (t : Tag N) :
    K.simulated k x t = K.simulate x (K.trueTrace k x t) := by
  have start (b : Branch N) : K.start.coPath (0, k 0, b) x = fun n =>
      ((sibling x n).foldl shiftIn 0, K.keyTrees k 0 (sibling x n), K.tree.walk b.1 (sibling x n), b.2) :=
    funext fun n => K.walk_start _ _
  have siblings (i : Fin (3 * N)) (m : Str (stepDepth N i)) : (K.step i).coPath (K.stepRoot k i) m = fun n =>
      (fun c => K.keyTrees k i.castSucc (c :: sibling m n), K.keyTrees k i.succ (sibling m n)) :=
    funext fun n => K.walk_step _ _ _
  have output (i : Fin (3 * N)) (m : Str (stepDepth N i)) :
      (K.step i).value (K.stepRoot k i) m = fun c => K.outputs (K.keyTrees k) i c (List.ofFn m) := by
    simp only [TreeProgram.value, K.walk_step, Generators.outputs, Generators.keyTrees, TreeProgram.walk_append]
    rfl
  simp only [simulated, startSaying, simulatedSteps, Generators.firstTag, start, siblings, output]
  rfl

theorem feasible_simulate : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ x,
    Feasible A e fun D => K.simulate x D := by
  apply Exists.intro
  intro N A K h x
  simp only [simulate, world, ← law_pi_eq_pi, Law.prod, Law.map, Law.bind_bind, law_bind, Law.pure_bind]
  exact .fix fun b => .fix fun ρ => .fix fun coins => .pure (by small)

/-- **Step 2.** The target becomes uniform, one part at a time. -/
theorem tell_the_lie : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A →
    K.hybrid 0 ∼[A, e] K.hybrid (3 * N + 1) := by
  apply Exists.intro
  intro N A K h
  have eq (j : ℕ) : K.hybrid j = (unif (Secret N)).bind fun x => (K.traces x j).bind fun D => K.simulate x D := by
    simp only [hybrid, Generators.traces, simulated_eq, Law.bind_bind, law_bind]
  exact Alike.hybrid K.hybrid (by small) fun j lt =>
    (Alike.fix fun x => (traces_alike.choose_spec h x ⟨j, lt⟩).bind (feasible_simulate.choose_spec h x)).congr
      (eq j) (eq (j + 1))

end Scheme
end PathHiding
