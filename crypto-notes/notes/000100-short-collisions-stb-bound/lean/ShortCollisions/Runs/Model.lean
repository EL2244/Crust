import ShortCollisions.Runs.Counting
import Shared.Cryptography.Definitions.Queries
import Shared.Probability.Birthday

/-!
# Random functions and random permutations, treated together

All that the proofs use about either oracle is lazy sampling: the answer to a query is nearly uniform unless its edge has been
queried before, from one end or the other.
-/

noncomputable section
namespace ShortCollisions
open Cryptography Fintype

/-- An oracle that is uniform in `Ω`, with queries `Q`, answers `R` and vertices `V`. -/
structure Model (Ω Q R V : Type) [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] where
  answer : Ω → Q → R
  /-- The vertex in an answer. -/
  vertex : R → V
  /-- The query and the answer that show the same edge from its other end, if the oracle allows that. -/
  flip : Q × R → Q × R
  flip_flip : ∀ e, flip (flip e) = e
  answer_flip : ∀ F q, answer F (flip (q, answer F q)).1 = (flip (q, answer F q)).2
  law_vertex : law vertex = unif V
  /-- How many answers to other queries a known edge rules out: none for a function, and one for a permutation. -/
  excluded : ℕ
  /-- Given the answers to `K`, the answer to a query for another edge is uniform among those that are not ruled out. -/
  lazy : ∀ (F₀ : Ω) (K : Finset Q) (q : Q), (∀ k ∈ K, ¬(q = k ∨ q = (flip (k, answer F₀ k)).1)) →
    ((card R : ℝ) - excluded * K.card) * ((unif Ω).pr fun F => answer F q = answer F₀ q ∧ ∀ k ∈ K, answer F k = answer F₀ k) ≤
      (unif Ω).pr fun F => ∀ k ∈ K, answer F k = answer F₀ k

theorem pr_agree_function {X V : Type} [Finite X] [Fintype V] [Nonempty V] (F₀ : X → V) (K : Finset X) :
    ((unif (X → V)).pr fun F => ∀ k ∈ K, F k = F₀ k) = (1 / card V) ^ K.card := by
  simpa using pr_fun_forall_eq Subtype.val_injective fun k : K => F₀ k

/-- A uniform function from `X` to the vertices. -/
abbrev randomFunction (X V : Type) [Finite X] [Fintype V] [Nonempty V] : Model (X → V) X V V where
  answer F := F
  vertex v := v
  flip e := e
  flip_flip _ := rfl
  answer_flip _ _ := rfl
  law_vertex := law_id
  excluded := 0
  lazy F₀ K q new := by
    classical
    have hq : q ∉ K := fun h => new q h (.inl rfl)
    have both := pr_agree_function F₀ (insert q K)
    simp only [Finset.forall_mem_insert] at both
    have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
    rw [both, pr_agree_function, Finset.card_insert_of_notMem hq, pow_succ', ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by rw [mul_one_div, div_le_one pos]; simp)

/-- The input of the edge of `π` that a forward or inverse query asks for. -/
def inputOf {X : Type} (π : Equiv.Perm X) (q : Bool × X) : X := if q.1 then q.2 else π.symm q.2

theorem bothWays_eq_iff_inputOf {X : Type} (π π₀ : Equiv.Perm X) (q : Bool × X) :
    bothWays π q = bothWays π₀ q ↔ π (inputOf π₀ q) = π₀ (inputOf π₀ q) := by
  obtain ⟨_ | _, x⟩ := q
  · simp only [bothWays, inputOf, Bool.false_eq_true, ite_false, Equiv.apply_symm_apply]
    rw [Equiv.symm_apply_eq, eq_comm]
  · simp [bothWays, inputOf]

theorem inputOf_eq_iff {X : Type} (π : Equiv.Perm X) (k q : Bool × X) :
    inputOf π k = inputOf π q ↔ q = k ∨ q = (!k.1, bothWays π k) := by
  obtain ⟨_ | _, x⟩ := q <;> obtain ⟨_ | _, y⟩ := k <;> simp [bothWays, inputOf]
  · exact eq_comm
  · rw [Equiv.eq_symm_apply, eq_comm]
  · exact eq_comm
  · exact eq_comm

/-- A uniform permutation of `G × V`, which can be queried in both directions. -/
abbrev randomPermutation (G V : Type) [Fintype G] [Nonempty G] [Fintype V] [Nonempty V] :
    Model (Equiv.Perm (G × V)) (Bool × (G × V)) (G × V) V where
  answer := bothWays
  vertex r := r.2
  flip e := ((!e.1.1, e.2), e.1.2)
  flip_flip e := by simp
  answer_flip π q := by obtain ⟨_ | _, x⟩ := q <;> simp [bothWays]
  law_vertex := (law_snd fun v => v).trans law_id
  excluded := 1
  lazy π₀ K q new := by
    classical
    have fresh : ∀ x ∈ K.image (inputOf π₀), x ≠ inputOf π₀ q := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact fun e => new k hk ((inputOf_eq_iff π₀ k q).1 e)
    have next := pr_perm_next (S := K.image (inputOf π₀)) (x := fun x => x) (y := π₀) π₀.injective.injOn
      (a := inputOf π₀ q) (b := π₀ (inputOf π₀ q)) fresh fun x hx e => fresh x hx (π₀.injective e)
    simp only [Finset.forall_mem_image] at next
    simp only [bothWays_eq_iff_inputOf]
    refine (mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg _ _)).trans next.le
    have := Finset.card_image_le (s := K) (f := inputOf π₀)
    rw [Nat.cast_one, one_mul, sub_le_iff_le_add, ← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)

namespace Model
variable {Ω Q R V : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] (M : Model Ω Q R V)

/-- The queries `k` and `q` ask for the same edge of `F`. -/
def SameEdge (F : Ω) (k q : Q) : Prop := q = k ∨ q = (M.flip (k, M.answer F k)).1

@[simp] theorem sameEdge_function {X : Type} [Finite X] (F : X → V) (k q : X) :
    (randomFunction X V).SameEdge F k q ↔ q = k := or_self_iff

variable {M} {F F' : Ω} {k q q' : Q}

theorem SameEdge.refl (F : Ω) (q : Q) : M.SameEdge F q q := .inl rfl

theorem flip_back (F : Ω) (k : Q) : (M.flip ((M.flip (k, M.answer F k)).1, M.answer F (M.flip (k, M.answer F k)).1)).1 = k := by
  rw [M.answer_flip, M.flip_flip]

theorem SameEdge.symm (h : M.SameEdge F k q) : M.SameEdge F q k := by
  rcases h with rfl | rfl
  exacts [.inl rfl, .inr (flip_back F k).symm]

theorem SameEdge.trans (h : M.SameEdge F k q) (h' : M.SameEdge F q q') : M.SameEdge F k q' := by
  rcases h with rfl | rfl
  · exact h'
  · rcases h' with rfl | rfl
    exacts [.inr rfl, .inl (flip_back F k)]

theorem sameEdge_congr (h : M.answer F' k = M.answer F k) : M.SameEdge F' k q ↔ M.SameEdge F k q := by
  rw [SameEdge, SameEdge, h]

/-- The answer to a query settles the other query to its edge. -/
theorem SameEdge.answer_eq (same : M.SameEdge F k q) (h : M.answer F' k = M.answer F k) : M.answer F' q = M.answer F q := by
  rcases same with rfl | rfl
  · exact h
  · rw [M.answer_flip F, ← h, M.answer_flip F']

variable (M)

theorem pr_vertex (p : V → Prop) : ((unif R).pr fun r => p (M.vertex r)) = count p / card V :=
  (pr_unif_comp M.law_vertex p).trans (pr_unif_eq_count p)

theorem ex_vertex (f : V → ℝ) : ((unif R).ex fun r => f (M.vertex r)) = (unif V).ex f := ex_unif_comp M.law_vertex f

/-- While at most half of the answers are ruled out, no answer to a new edge is more than twice as likely as a uniform one. -/
theorem pr_answer_le (F₀ : Ω) {K : Finset Q} (few : 2 * (M.excluded * K.card) ≤ card R)
    (new : ∀ k ∈ K, ¬M.SameEdge F₀ k q) (r : R) :
    ((unif Ω).pr fun F => M.answer F q = r ∧ ∀ k ∈ K, M.answer F k = M.answer F₀ k) ≤
      2 / card R * (unif Ω).pr fun F => ∀ k ∈ K, M.answer F k = M.answer F₀ k := by
  have pos : (0 : ℝ) < card R := Nat.cast_pos.2 card_pos
  by_cases possible : ∃ F, M.answer F q = r ∧ ∀ k ∈ K, M.answer F k = M.answer F₀ k
  · obtain ⟨F₁, rfl, agree⟩ := possible
    have lazy := M.lazy F₁ K q fun k hk h => new k hk ((sameEdge_congr (agree k hk)).1 h)
    have same (F) : (∀ k ∈ K, M.answer F k = M.answer F₁ k) ↔ ∀ k ∈ K, M.answer F k = M.answer F₀ k :=
      forall₂_congr fun k hk => by rw [agree k hk]
    simp only [same] at lazy
    have few' : (2 : ℝ) * (M.excluded * K.card) ≤ card R := by exact_mod_cast few
    rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    nlinarith [(unif Ω).pr_nonneg fun F => M.answer F q = M.answer F₁ q ∧ ∀ k ∈ K, M.answer F k = M.answer F₀ k]
  · rw [Law.pr_eq_zero _ fun F h => possible ⟨F, h⟩]
    exact mul_nonneg (by positivity) (Law.pr_nonneg _ _)

/-- **Lazy sampling.** The queries `K` have been made, and their answers determine the next query `q` and a payoff `g` for each
answer to it. If `q` asks for a new edge, it pays on average at most twice as much as a uniform answer would. -/
theorem ex_fresh_le (K : Ω → Finset Q) (q : Ω → Q) (g : Ω → R → ℝ) {n : ℕ} (room : 2 * (M.excluded * n) ≤ card R)
    (few : ∀ F, (K F).card ≤ n) (nonneg : ∀ F r, 0 ≤ g F r)
    (known : ∀ F F', (∀ k ∈ K F, M.answer F' k = M.answer F k) → K F' = K F ∧ q F' = q F ∧ g F' = g F)
    (new : ∀ F r, ∀ k ∈ K F, M.SameEdge F k (q F) → g F r = 0) :
    ((unif Ω).ex fun F => g F (M.answer F (q F))) ≤ 2 * (unif Ω).ex fun F => (unif R).ex (g F) := by
  let same (F F' : Ω) : Prop := ∀ k ∈ K F, M.answer F' k = M.answer F k
  have equivalence : Equivalence same :=
    ⟨fun _ _ _ => rfl, fun h k hk => (h k ((known _ _ h).1 ▸ hk)).symm,
      fun h h' k hk => (h' k ((known _ _ h).1.symm ▸ hk)).trans (h k hk)⟩
  rw [← Law.ex_const_mul]
  refine ex_le_of_fibres same same (fun F => mul_nonneg (by norm_num) (Law.ex_nonneg _ _ (nonneg F))) fun F₀ _ => ?_
  simp only [classes_eq_iff equivalence]
  calc ((unif Ω).ex fun F => ind (same F₀ F) * g F (M.answer F (q F)))
      = ∑ r, ((unif Ω).pr fun F => M.answer F (q F₀) = r ∧ same F₀ F) * g F₀ r := by
        simp only [← ex_ind, ← Law.ex_mul_const, ← Law.ex_sum]
        refine Law.ex_congr _ fun F => ?_
        classical
        by_cases h : same F₀ F
        · simp [h, (known _ _ h).2.1, (known _ _ h).2.2, ind_eq_ite]
        · simp [h]
    _ ≤ ∑ r, 2 / card R * (unif Ω).pr (same F₀) * g F₀ r := Finset.sum_le_sum fun r _ => by
        by_cases old : ∃ k ∈ K F₀, M.SameEdge F₀ k (q F₀)
        · obtain ⟨k, hk, h⟩ := old
          simp [new F₀ r k hk h]
        · exact mul_le_mul_of_nonneg_right
            (M.pr_answer_le F₀ (le_trans (by gcongr; exact few F₀) room) (fun k hk h => old ⟨k, hk, h⟩) r) (nonneg _ _)
    _ = (unif Ω).ex fun F => ind (same F₀ F) * (2 * (unif R).ex (g F₀)) := by
        rw [Law.ex_mul_const, ex_ind, ← Finset.mul_sum, ex_unif R]
        ring
    _ = _ := Law.ex_congr _ fun F => ind_mul_congr fun h => by rw [(known _ _ h).2.2]

end Model
end ShortCollisions
