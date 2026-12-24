import PRFDepth.Background.RandomFunctions
/-!
# Lazy sampling, and Levin's hashing

An adversary with `p` queries sees at most `p` entries of a random table, so `p` samples are enough to play the table.
-/
noncomputable section
namespace PRFDepth
open Function

variable {X Y Z N : Type} [DecidableEq N]

/-- Answer the next query `x` of `A` with `post z x`, where `z` is the entry of a table at `node x`. The state lists the known
entries and the answers so far. An entry that is not yet known is filled with a `fresh` sample. -/
def lazyStep (A : List Y → X × Bool) (node : X → N) (post : Z → X → Y) (state : List (N × Z) × List Y) (fresh : Z) :
    List (N × Z) × List Y :=
  let x := (A state.2).1
  let z := (state.1.lookup (node x)).getD fresh
  ((node x, z) :: state.1, state.2 ++ [post z x])

/-- The verdict of `A` after `p` such steps, with one sample set aside for each. -/
def lazily (A : List Y → X × Bool) (node : X → N) (post : Z → X → Y) {p : ℕ} (samples : Fin p → Z)
    (known : List (N × Z) := []) (answers : List Y := []) : Bool :=
  (A ((List.ofFn samples).foldl (lazyStep A node post) (known, answers)).2).2

variable {A : List Y → X × Bool} {node : X → N} {post : Z → X → Y} {p : ℕ}

theorem lazily_zero (zs : Fin 0 → Z) (known ys) : lazily A node post zs known ys = (A ys).2 := by simp [lazily]

theorem lazily_succ (zs : Fin (p + 1) → Z) (known ys) : lazily A node post zs known ys =
    let z := (known.lookup (node (A ys).1)).getD (zs 0)
    lazily A node post (Fin.tail zs) ((node (A ys).1, z) :: known) (ys ++ [post z (A ys).1]) := by
  rw [lazily, List.ofFn_succ]
  rfl

/-- The adversary cannot tell that the table is filled lazily. -/
theorem pr_lazily [Finite N] (μ : Law Z) :
    ((μ.iid (Fin p)).pr fun zs => lazily A node post zs = true) =
      (μ.iid N).pr fun table => interact A (fun x => post (table (node x)) x) p [] = true := by
  suffices ∀ known ys, ((μ.iid (Fin p)).pr fun zs => lazily A node post zs known ys = true) = (μ.iid N).pr fun table =>
    interact A (fun x => post ((known.lookup (node x)).getD (table (node x))) x) p ys = true from this _ _
  induction p with
  | zero => simp only [lazily_zero, interact, pr_eq_ex_indicator, Law.ex_const, implies_true]
  | succ p ih =>
    intro known ys
    rw [Law.iid, Law.pi_finCons, Law.pr_bind, Law.iid, Law.pr_pi_update _ (node (A ys).1)]
    refine Eq.trans (μ.ex_congr fun z => ?_) (Law.ex_comm ..)
    simp only [Law.pr_map, lazily_succ, Fin.cons_zero, Fin.tail_cons]
    refine (ih _ _).trans (Law.pr_congr _ fun table => ?_)
    have same (v : N) : (((node (A ys).1, (known.lookup (node (A ys).1)).getD z) :: known).lookup v).getD (table v) =
        (known.lookup v).getD (update table (node (A ys).1) z v) := by
      by_cases h : v = node (A ys).1
      exacts [by simp [h], by simp [h, List.lookup_cons, beq_false_of_ne h]]
    simp only [same, interact, update_self]

/-- Hashing the queries changes nothing, unless two queries of the run without hashing collide. -/
theorem lazily_hashed [DecidableEq X] (A : List Y → X × Bool) (post : Z → X → Y) (zs : Fin p → Z) (known : List (X × Z))
    (ys : List Y) : ∃ asked : Finset X, asked.card ≤ p ∧ ∀ (h : X → N) (known' : List (N × Z)),
      Set.InjOn h asked → (∀ x ∈ asked, known'.lookup (h x) = known.lookup x) →
      lazily A h post zs known' ys = lazily A id post zs known ys := by
  induction p generalizing known ys with
  | zero => exact ⟨∅, le_rfl, by simp [lazily_zero]⟩
  | succ p ih =>
    obtain ⟨later, few, same⟩ := ih (Fin.tail zs) (((A ys).1, (known.lookup (A ys).1).getD (zs 0)) :: known)
      (ys ++ [post ((known.lookup (A ys).1).getD (zs 0)) (A ys).1])
    refine ⟨insert (A ys).1 later, (Finset.card_insert_le ..).trans (by omega), fun h known' distinct agree => ?_⟩
    simp only [lazily_succ, id, agree _ (Finset.mem_insert_self ..)]
    refine same h _ (distinct.mono (by simp)) fun x hx => ?_
    by_cases e : x = (A ys).1
    · simp [e]
    · have apart : h x ≠ h (A ys).1 := distinct.ne (by simp [hx]) (by simp) e
      simp only [List.lookup_cons, beq_false_of_ne e, beq_false_of_ne apart, agree x (by simp [hx])]

/-- **Levin's hashing.** A uniform function of a universal hash value looks like a uniform function of the input. -/
theorem gap_hashed_le [Finite X] [Finite N] [Finite Y] [Nonempty Y] {H : Law (X → N)} (universal : H.IsUniversalHash) :
    gap (H.bind fun h => law fun (U : N → Y) x => U (h x)) (unif (X → Y)) (interact A · p []) ≤
      p * (p * (1 / Nat.card N)) := by
  classical
  have lazy {N : Type} [DecidableEq N] [Finite N] (h : X → N) :
      ((unif (N → Y)).ex fun U => indicator (interact A (fun x => U (h x)) p [])) =
        ((unif Y).iid (Fin p)).ex fun zs => indicator (lazily A h (fun z _ => z) zs) := by
    simp only [← pr_eq_ex_indicator, pr_lazily, unif_fun]
  rw [gap_eq, Law.ex_bind, show ((unif (X → Y)).ex fun U => indicator (interact A U p [])) = _ from lazy id]
  simp only [ex_law, lazy]
  rw [Law.ex_comm, ← Law.ex_sub]
  refine Law.ex_le_const _ fun zs => ?_
  obtain ⟨asked, few, same⟩ := lazily_hashed (N := N) A (fun z _ => z) zs [] []
  have differ := (le_abs_self _).trans (abs_ex_indicator_sub_le H (lazily A · (fun z _ => z) zs)
    fun _ => lazily A id (fun z _ => z) zs)
  rw [Law.ex_sub, Law.ex_const] at differ
  calc _ ≤ H.pr fun h => ∃ x ∈ asked, ∃ x' ∈ asked, x ≠ x' ∧ h x = h x' := differ.trans <| H.pr_mono fun h ne =>
        not_not.1 fun none => ne (same h _ (fun x hx x' hx' e => not_not.1 fun d => none ⟨x, hx, x', hx', d, e⟩) (by simp))
    _ ≤ asked.card * (asked.card * (1 / Nat.card N)) :=
        H.pr_exists_mem_le_card_mul _ fun x _ => H.pr_exists_mem_le_card_mul _ fun x' _ => by
          by_cases e : x = x'
          · simp [e]
          · exact (H.pr_mono fun _ => And.right).trans (universal x x' e)
    _ ≤ _ := by gcongr

end PRFDepth
