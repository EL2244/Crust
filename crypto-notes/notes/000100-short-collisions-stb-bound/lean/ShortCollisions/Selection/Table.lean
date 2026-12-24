import ShortCollisions.Selection.Holes
import ShortCollisions.Selection.Selectors

/-!
# The table of the oracle, with holes

Bob receives the oracle's table with a sparse random set of entries erased. The one thing that the selection lemma needs to know
about the oracle is that the rest of the table says little about the answer vertex in a hole (`Hides`). For a random function it says
nothing. For a permutation see `Permutation.lean`.
-/

noncomputable section
namespace ShortCollisions.Selection
open Real Fintype

variable {Ω Q R V X α : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] {M : Model Ω Q R V}

/-- The oracle as a table with one entry in `X` for each edge. -/
structure Table (M : Model Ω Q R V) (X : Type) where
  value : Ω → X → R
  /-- The entry that a query reads. For an inverse query it depends on the oracle. -/
  entry : Ω → Q → X
  answer_eq_iff : ∀ F F' q, M.answer F' q = M.answer F q ↔ value F' (entry F q) = value F (entry F q)
  entry_congr : ∀ F F' q, M.answer F' q = M.answer F q → entry F' q = entry F q
  entry_eq_iff : ∀ F k q, entry F k = entry F q ↔ M.SameEdge F k q

namespace Table
variable (tb : Table M X)

/-- The two tables have the same entries in `A`. -/
def Agree (A : X → Prop) (F F' : Ω) : Prop := ∀ x, A x → tb.value F' x = tb.value F x

/-- One of the first `T` queries of the algorithm reads the entry `x`. -/
def Reads (alg : Strategy Q R α) (T : ℕ) (F : Ω) (x : X) : Prop := ∃ t < T, tb.entry F (alg.query (M.answer F) t) = x

/-- Given the entries of `F` in `A`, a moderate bet on the answer vertex of `q` pays at most 64 times its price. -/
def Fair (T : ℕ) (A : X → Prop) (F : Ω) (q : Q) : Prop := ∀ f : V → ℝ, (∀ v, 1 ≤ f v) → (∀ v, f v ≤ 2 * T) →
  (((unif Ω).cond (tb.Agree A F)).ex fun F' => f (M.vertex (M.answer F' q))) ≤ 64 * (unif V).ex f

/-- Let the holes have density about `ρ ≥ 1 / T`, and let `q` read a hole. Then bets on `q` are usually fair for someone who knows the
entries that are not holes, and a few further entries `K`. -/
def Hides [Fintype X] (T : ℕ) (L : ℝ) : Prop :=
  ∀ (F : Ω) (q : Q) (K : X → Prop), 2 * count K ≤ card V → ¬K (tb.entry F q) →
  ∀ (ρ : ℝ) (p : X → ℝ), 1 ≤ ρ * T → (∀ x, ρ ≤ p x) → (∀ x, p x ≤ 1) → ∑ x, (p x - ρ) ≤ ρ * card V → p (tb.entry F q) = 1 →
    ((holes p).pr fun z => ¬tb.Fair T (fun x => z x = false ∨ K x) F q) ≤ 1 / L

theorem count_reads_le [Fintype X] (alg : Strategy Q R α) (T : ℕ) (F : Ω) : count (tb.Reads alg T F) ≤ T :=
  (count_le_card_of_surj (fun t : Fin T => tb.entry F (alg.query (M.answer F) t)) fun _ ⟨t, lt, e⟩ => ⟨⟨t, lt⟩, e.symm⟩).trans
    (by simp)

variable {tb} {A A' : X → Prop} {F F' : Ω} {q : Q} {T : ℕ} {alg : Strategy Q R α}

theorem agree_equivalence (tb : Table M X) (A : X → Prop) : Equivalence (tb.Agree A) :=
  ⟨fun _ _ _ => rfl, fun h x hx => (h x hx).symm, fun h h' x hx => (h' x hx).trans (h x hx)⟩

theorem Agree.symm (h : tb.Agree A F F') : tb.Agree A F' F := (tb.agree_equivalence A).symm h

theorem Agree.mono (h : tb.Agree A F F') (sub : ∀ x, A' x → A x) : tb.Agree A' F F' := fun x hx => h x (sub x hx)

theorem Agree.answer_eq (h : tb.Agree A F F') (known : A (tb.entry F q)) : M.answer F' q = M.answer F q :=
  (tb.answer_eq_iff F F' q).2 (h _ known)

theorem Agree.entry_eq (h : tb.Agree A F F') (known : A (tb.entry F q)) : tb.entry F' q = tb.entry F q :=
  tb.entry_congr F F' q (h.answer_eq known)

/-- Bob can tell whether a query reads a hole. -/
theorem Agree.entry_iff (h : tb.Agree A F F') (q : Q) : A (tb.entry F' q) ↔ A (tb.entry F q) :=
  ⟨fun known => (h.symm.entry_eq known).symm ▸ known, fun known => (h.entry_eq known).symm ▸ known⟩

theorem Agree.fair_eq (h : tb.Agree A F F') : tb.Fair T A F' = tb.Fair T A F := by
  unfold Fair
  rw [(classes_eq_iff (tb.agree_equivalence A) F' F).2 h]

theorem Agree.view_eq (h : tb.Agree (tb.Reads alg T F) F F') : alg.view (M.answer F') T = alg.view (M.answer F) T :=
  Strategy.view_eq_iff.2 fun t lt => h.answer_eq ⟨t, lt, rfl⟩

theorem Agree.reads_eq (h : tb.Agree (tb.Reads alg T F) F F') : tb.Reads alg T F' = tb.Reads alg T F :=
  funext fun _ => propext (exists_congr fun t => and_congr_right fun lt => by
    rw [Strategy.query_eq h.view_eq lt.le, h.entry_eq ⟨t, lt, rfl⟩])

end Table

theorem hole_of_sure [Fintype X] {p : X → ℝ} {x : X} (sure : p x = 1) {z : X → Bool} (hz : z ∈ (holes p).support) : z x = true := by
  simpa [sure, coin_one] using Law.mem_support_pi.1 hz x

/-- The table of a random function. -/
abbrev functionTable (X V : Type) [Finite X] [Fintype V] [Nonempty V] : Table (randomFunction X V) X where
  value F := F
  entry _ x := x
  answer_eq_iff _ _ _ := Iff.rfl
  entry_congr _ _ _ _ := rfl
  entry_eq_iff F k q := eq_comm.trans (Model.sameEdge_function F k q).symm

/-- The entries of a random function are independent. -/
theorem functionTable_hides [Fintype X] (T : ℕ) {L : ℝ} (pos : 0 < L) : (functionTable X V).Hides T L := by
  classical
  intro F q K _ unknown ρ p _ _ _ _ sure
  refine (Law.pr_eq_zero_iff.2 fun z hz => not_not.2 fun f one_le _ => ?_).le.trans (by positivity)
  have hidden : ¬(z q = false ∨ K q) := by simpa [hole_of_sure sure hz] using unknown
  generalize hA : (fun x => z x = false ∨ K x) = A
  replace hidden : ¬A q := hA ▸ hidden
  have same (F' : X → V) (v : V) : (functionTable X V).Agree A F (Function.update F' q v) ↔ (functionTable X V).Agree A F F' :=
    forall₂_congr fun x hx => by
      have : x ≠ q := fun e => hidden (e ▸ hx)
      simp [this]
  have possible : 0 < (unif (X → V)).pr ((functionTable X V).Agree A F) := pr_unif_pos ⟨F, fun _ _ => rfl⟩
  have independent : ((unif (X → V)).ex fun F' => ind ((functionTable X V).Agree A F F') * f (F' q)) =
      (unif (X → V)).pr ((functionTable X V).Agree A F) * (unif V).ex f := by
    rw [unif_fun, Law.ex_pi_update _ q]
    simp only [same, Function.update_self, Law.ex_const_mul, Law.ex_mul_const, ex_ind]
  simp only [ind_eq_ite, ite_mul, one_mul, zero_mul] at independent
  rw [Law.ex_cond possible, div_le_iff₀ possible]
  exact independent.le.trans (by nlinarith [(unif V).const_le_ex one_le])

end ShortCollisions.Selection
