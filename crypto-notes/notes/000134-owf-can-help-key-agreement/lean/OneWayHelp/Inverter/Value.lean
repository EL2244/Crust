import Shared.Probability.Uniform

/-!
# The value of a query

Section 4.2 of the paper, apart from the particular helper.

**Queries.** A preimage of a query leaves a *record* in each session: the keys that it uses there, and the answers that
it needs. We forget the circuit and keep only the list of all conceivable preimages with their records. These are the
*tickets*. A *state* says which records are available in each session, and a ticket counts if all of its records are.

**The price of an action.** In the paper a strategy earns the logarithm of the final count, and pays `η` for each
action. Here it earns the square root of the final count, and each action costs a fraction `η` of the earnings. In both
versions an action is worth its price when it increases the count by more than a fraction `η` or so. The second is
homogeneous in the count, so nothing will depend on the size of the query.
-/

noncomputable section
namespace OneWayHelp

variable {ι T : Type} {R : ι → Type}

/-- A query to the inverter. The sessions are indexed by `ι`. -/
structure Tickets (R : ι → Type) (T : Type) where
  weight : T → ℝ
  weight_nonneg : ∀ t, 0 ≤ weight t
  record : T → ∀ σ, R σ

/-- The records that are available in each session. -/
abbrev State (R : ι → Type) : Type := ∀ σ, Set (R σ)

/-- The records `V` become available in the session `σ`. -/
def State.add [DecidableEq ι] (s : State R) (σ : ι) (V : Set (R σ)) : State R := Function.update s σ (s σ ∪ V)

namespace Tickets
variable [Fintype T] (Q : Tickets R T)

/-- The ticket is a preimage in the state `s`. -/
def Valid (s : State R) (t : T) : Prop := ∀ σ, Q.record t σ ∈ s σ

open Classical in
/-- The total weight of the tickets with a property. -/
def total (P : T → Prop) : ℝ := ∑ t, if P t then Q.weight t else 0

/-- The number of preimages in the state `s`, which the paper calls `N`. -/
def count (s : State R) : ℝ := Q.total (Q.Valid s)

theorem total_nonneg (P : T → Prop) : 0 ≤ Q.total P :=
  Finset.sum_nonneg fun t _ => by split_ifs <;> simp [Q.weight_nonneg]

theorem count_nonneg (s : State R) : 0 ≤ Q.count s := Q.total_nonneg _

theorem total_split (P P' : T → Prop) : Q.total P = (Q.total fun t => P t ∧ P' t) + Q.total fun t => P t ∧ ¬P' t := by
  simp only [total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by by_cases P t <;> by_cases P' t <;> simp [*]

theorem total_mono {P P' : T → Prop} (h : ∀ t, P t → P' t) : Q.total P ≤ Q.total P' :=
  Finset.sum_le_sum fun t _ => by by_cases P t <;> by_cases P' t <;> simp_all [Q.weight_nonneg]

theorem total_le_add {P P₁ P₂ : T → Prop} (h : ∀ t, P t → P₁ t ∨ P₂ t) : Q.total P ≤ Q.total P₁ + Q.total P₂ :=
  (Q.total_split P P₁).trans_le <|
    add_le_add (Q.total_mono fun _ h => h.2) (Q.total_mono fun t ht => (h t ht.1).resolve_left ht.2)

theorem count_mono : Monotone Q.count := fun _ _ h => Q.total_mono fun _ ht σ => h σ (ht σ)

theorem ex_total {Ω : Type} (μ : Law Ω) (P : Ω → T → Prop) :
    (μ.ex fun ω => Q.total (P ω)) = ∑ t, (μ.pr fun ω => P ω t) * Q.weight t := by
  classical
  simp only [total]
  rw [μ.ex_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [μ.ex_ite]; simp

end Tickets

/-- What a strategy can do. In the session `σ` it chooses an action in `A σ`. A uniform outcome in `O σ` is drawn, and
some new records become available. -/
structure Rules (R A O : ι → Type) where
  price : ι → ℝ
  price_pos : ∀ σ, 0 < price σ
  price_le : ∀ σ, price σ ≤ 1 / 2
  new : ∀ σ, A σ → O σ → Set (R σ)

namespace Rules
variable [DecidableEq ι] [Fintype T] {A O : ι → Type} [∀ σ, Finite (O σ)] [∀ σ, Nonempty (O σ)]
  (G : Rules R A O) (Q : Tickets R T)

/-- No strategy earns more than `Φ`: neither stopping nor taking an action improves on it. -/
structure IsBound (Φ : State R → ℝ) : Prop where
  stop : ∀ s, √(Q.count s) ≤ Φ s
  act : ∀ s σ a, (1 - G.price σ) * ((unif (O σ)).ex fun o => Φ (State.add s σ (G.new σ a o))) ≤ Φ s

/-- The value of a state is what the best strategy earns from it. Following Bellman, we define it as the least bound. -/
def value (s : State R) : ℝ := ⨅ Φ : {Φ // G.IsBound Q Φ}, Φ.1 s

theorem one_sub_price_pos (σ : ι) : 0 < 1 - G.price σ := by linarith [G.price_le σ]

instance : Nonempty {Φ // G.IsBound Q Φ} :=
  ⟨fun _ => √(Q.total fun _ => True), fun _ => Real.sqrt_le_sqrt (Q.total_mono fun _ _ => trivial), fun _ σ _ => by
    rw [Law.ex_const]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith [G.price_pos σ])⟩

variable {G Q} in
theorem IsBound.value_le {Φ : State R → ℝ} (h : G.IsBound Q Φ) (s : State R) : G.value Q s ≤ Φ s :=
  ciInf_le (f := fun Φ : {Φ // G.IsBound Q Φ} => Φ.1 s) ⟨√(Q.count s), by rintro _ ⟨Φ, rfl⟩; exact Φ.2.stop s⟩ ⟨Φ, h⟩

/-- Lemma 9.6 (b) and (d). -/
theorem value_isBound : G.IsBound Q (G.value Q) where
  stop s := le_ciInf fun Φ => Φ.2.stop s
  act s σ a := le_ciInf fun Φ => le_trans
    (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun _ => Φ.2.value_le _) (G.one_sub_price_pos σ).le) (Φ.2.act s σ a)

theorem value_nonneg (s : State R) : 0 ≤ G.value Q s := (Real.sqrt_nonneg _).trans ((G.value_isBound Q).stop s)

theorem count_le_value_sq (s : State R) : Q.count s ≤ G.value Q s ^ 2 :=
  (Real.sqrt_le_left (G.value_nonneg Q s)).1 ((G.value_isBound Q).stop s)

/-- Lemma 9.6 (c): more records, more value. -/
theorem value_mono : Monotone (G.value Q) := by
  intro s s' h
  have bound : G.IsBound Q fun x => G.value Q fun σ => x σ ∪ s' σ := by
    refine ⟨fun x => le_trans (Real.sqrt_le_sqrt (Q.count_mono fun _ => Set.subset_union_left))
      ((G.value_isBound Q).stop _), fun x σ a => le_of_eq_of_le ?_ ((G.value_isBound Q).act _ σ a)⟩
    refine congrArg _ (Law.ex_congr _ fun o => congrArg _ (funext fun τ => ?_))
    by_cases hτ : τ = σ
    · subst hτ; simp [State.add, Set.union_right_comm]
    · simp [State.add, hτ]
  exact (bound.value_le s).trans_eq (congrArg _ (funext fun σ => Set.union_eq_right.2 (h σ)))

end Rules
end OneWayHelp
