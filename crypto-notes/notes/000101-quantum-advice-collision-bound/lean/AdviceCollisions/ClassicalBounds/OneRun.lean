import AdviceCollisions.ClassicalBounds.Presampling
import AdviceCollisions.Definitions

/-!
# One run against the old edges

View the compression function as a graph, as in Section 2. An adversary that wins can be made to see both walks of its collision.
Once the advice has been traded for earlier runs, these walks consist of *old* edges, which those runs have seen, and *new* edges,
whose heads are uniform. The salt is unlikely to have an old edge. This reduces both classical bounds to a question about graphs.
-/

noncomputable section
namespace AdviceCollisions.ClassicalBounds
open Finset Cryptography
variable {V Block : Type} {S T B k t : ℕ}

/-- The edge `((v, m), w)` has the tail `v` and the head `w`, and is labelled with the block `m`. -/
abbrev Edge (V Block : Type) := (V × Block) × V

/-- The message labels a walk from the first vertex to the second. -/
def IsWalk (G : Finset (Edge V Block)) : V → List Block → V → Prop
  | v, [], w => v = w
  | v, m :: rest, w => ∃ u, ((v, m), u) ∈ G ∧ IsWalk G u rest w

/-- The graph contains both walks of a `B`-block collision. -/
def HasCollision (B : ℕ) (salt : V) (G : Finset (Edge V Block)) : Prop :=
  ∃ m m' w, m ≠ m' ∧ (1 ≤ m.length ∧ m.length ≤ B) ∧ (1 ≤ m'.length ∧ m'.length ≤ B) ∧ IsWalk G salt m w ∧ IsWalk G salt m' w

variable {G G' : Finset (Edge V Block)} {salt v w : V} {message : List Block}

theorem IsWalk.mono (subset : G ⊆ G') (h : IsWalk G v message w) : IsWalk G' v message w := by
  induction message generalizing v with
  | nil => exact h
  | cons m rest ih => exact h.imp fun _ => And.imp (subset ·) ih

theorem HasCollision.mono (subset : G ⊆ G') (h : HasCollision B salt G) : HasCollision B salt G' :=
  let ⟨m, m', w, different, first, second, left, right⟩ := h
  ⟨m, m', w, different, first, second, left.mono subset, right.mono subset⟩

/-! ## Checking the collision -/

/-- Query the edges of a walk. -/
def follow (v : V) : List Block → QueryAlg (V × Block) V Unit
  | [] => .ret ()
  | m :: rest => .ask (v, m) fun next => follow next rest

/-- Run an algorithm, and then follow its two messages for up to `B` blocks. -/
def checked (B : ℕ) (salt : V) (D : QueryAlg (V × Block) V (List Block × List Block)) : QueryAlg (V × Block) V Unit :=
  D.bind fun messages => (follow salt (messages.1.take B)).bind fun _ => follow salt (messages.2.take B)

variable {D : QueryAlg (V × Block) V (List Block × List Block)} {H : V × Block → V}

theorem atMost_checked (queries : D.AtMost T) : (checked B salt D).AtMost (T + 2 * B) := by
  have walk (v : V) (message : List Block) : (follow v message).AtMost message.length := by
    induction message generalizing v <;> simp [follow, *]
  have check (message : List Block) := (walk salt _).mono (List.length_take_le B message)
  exact (queries.bind fun _ => (check _).bind fun _ => check _).mono (by omega)

variable [DecidableEq V] [DecidableEq Block]

theorem isWalk_follow (covers : ∀ x ∈ (follow v message).asked H, (x, H x) ∈ G) : IsWalk G v message (MD H v message) := by
  induction message generalizing v with
  | nil => rfl
  | cons m rest ih => exact let ⟨first, later⟩ := List.forall_mem_cons.1 covers; ⟨_, first, ih later⟩

theorem hasCollision_checked (wins : IsCollision B H salt (D.run H)) : HasCollision B salt (seen (checked B salt D) H) := by
  obtain ⟨different, first, second, same⟩ := wins
  refine ⟨_, _, _, different, first, second, same ▸ isWalk_follow fun x asked => ?_, isWalk_follow (H := H) fun x asked => ?_⟩
  all_goals simp [mem_seen, checked, List.take_of_length_le first.2, List.take_of_length_le second.2, asked]

/-! ## The reduction -/

/-- The vertices that have an edge. -/
def tails (G : Finset (Edge V Block)) : Finset V := G.image (·.1.1)

variable [Fintype V] [Nonempty V] [Fintype Block]

/-- **It is enough to bound one run against the old edges.** Take `k ≥ S` runs of `t` queries each. Suppose that their edges are
rarely exceptional, and that otherwise `t` new edges rarely complete a collision for a salt that has no old edge. -/
theorem success_le_of_old_edges (A : ClassicalAdversary V Block S T) (hS : S ≤ k) (hk : k ≠ 0) (ht : T + 2 * B ≤ t) {ε : ℝ}
    (few : k * t / Fintype.card V ≤ ε) {Exceptional : Finset (Edge V Block) → Prop}
    (rare : HardToFind (k * t) Exceptional (ε ^ k))
    (hard : ∀ old, #old ≤ k * t → ¬Exceptional old → ∀ salt ∉ tails old,
      HardToFind t (fun new => HasCollision B salt (old ∪ new)) ε) : A.success B ≤ 8 * ε := by
  have nonneg : 0 ≤ ε := (div_nonneg (by positivity) (Nat.cast_nonneg _)).trans few
  let run (guess : Fin S → Bool) (salt : V) := checked B salt (A.algorithm guess salt)
  have queries (guess salt) : (run guess salt).AtMost t := (atMost_checked (A.queries_le guess salt)).mono ht
  have one_run (guess : Fin S → Bool) :
      HardGiven (k * t) Exceptional (unif V) (fun salt H => HasCollision B salt (seen (run guess salt) H)) (ε + ε) := by
    intro τ possible small typical
    refine (Law.ex_le_add_pr _ (bad := (· ∈ tails τ.toFinset)) nonneg (fun _ => Law.pr_le_one _ _) fun salt fresh =>
      (hard _ small typical salt fresh).pr_given_le (fun _ _ => .mono) possible (queries guess salt)).trans (add_le_add le_rfl ?_)
    refine (pr_unif_mem _).trans_le ((div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans few)
    exact_mod_cast card_image_le.trans small
  calc _ ≤ (unif _).ex fun H => (unif V).pr fun salt => HasCollision B salt (seen (run (A.advice H) salt) H) :=
        Law.ex_mono _ fun _ => Law.pr_mono _ fun _ => hasCollision_checked
    _ ≤ 4 * (ε + ε) := by
        refine guess_advice (by simpa using Nat.pow_le_pow_right two_pos hS) hk (fun guess salt => ?_)
          (rare.mono (fun _ _ => id) (by gcongr; linarith)) one_run (by linarith) A.advice
        exact ((queries guess salt).withTrace.hasQueries.map fun result => HasCollision B salt result.2.toFinset).congr
          fun H => by rw [QueryAlg.run_withTrace, seen]
    _ = 8 * ε := by ring

end AdviceCollisions.ClassicalBounds
