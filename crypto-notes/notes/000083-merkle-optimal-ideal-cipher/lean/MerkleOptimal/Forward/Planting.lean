import MerkleOptimal.Views.Executions

/-!
# Planted collisions

When nobody can decrypt, two independently drawn views may give one value to different inputs. Such a pair stays in the
idealized distribution although it is impossible, so its idealized weight exceeds its real probability. Lemma 12.1
restores the inequality by adding imaginary executions, in which the oracle does have these collisions.

We build the measure one step at a time. In each step, for each value that the other party already has, we add a copy of
the execution in which the new query gets that value. The copy has `p` times the weight. There are only `Q_A Q_B` pairs
of queries, so the total weight is at most `exp (p Q_A Q_B)`.
-/

noncomputable section
namespace MerkleOptimal
open Finset Stepwise

variable {Q E C M K V : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]

/-- What the argument uses about an oracle with forward queries only, against parties with at most `n` queries each.
`Forward.Oracle` tags the values so that only entries of one permutation can collide, and `Forward.Weights` has the
formula for `Λ`. -/
structure Planting (O : Oracle Q E) (V : Type) (p n : ℝ) where
  p_nonneg : 0 ≤ p
  /-- An entry consists of the one query that it answers, and a value. -/
  query : E → Q
  value : E → V
  answers_eq : ∀ f, O.answers f = {query f}
  entry_ext : ∀ f g, query f = query g → value f = value g → f = g
  /-- A real table has no *collision*, that is, no two entries with the same value. -/
  injOn_value : ∀ G : Finset E, O.pr G ≠ 0 → Set.InjOn value G
  /-- The weight `Λ` of a set of entries is a probability, with a factor `p` for each collision. -/
  Λ : Finset E → ℝ
  Λ_eq_pr : ∀ (h : Table O.answers), ∀ G ⊆ h.entries, Set.InjOn value G → Λ G = O.pr G
  Λ_eq_mul : ∀ G, ∀ f ∈ G, ∀ g ∈ G, f ≠ g → value f = value g → Λ G = p * Λ (G.erase g)
  /-- It is at least the weight of two views that are drawn independently. -/
  le_Λ : ∀ X h P F G, P = O.read X h → G ⊆ h.entries \ P → #G ≤ n → Disjoint (O.answered F) (O.answered G) →
    O.pr (P ∪ F) * O.prGiven P G ≤ Λ (P ∪ F ∪ G)

namespace Planting
variable {O : Oracle Q E} {S : Stepwise O C M K} {p n : ℝ} (Pl : Planting O V p n) {t : ℕ}

/-! ## Changing one entry of a table -/

theorem query_entry (h : Table O.answers) (q : Q) : Pl.query (h.entry q) = q :=
  (mem_singleton.1 (Pl.answers_eq _ ▸ h.mem_answers q)).symm

theorem mem_entries {h : Table O.answers} {f : E} : f ∈ h.entries ↔ h.entry (Pl.query f) = f :=
  ⟨fun mem => (h.mem_answers_iff mem).1 (by simp [Pl.answers_eq]), fun same => same ▸ h.entry_mem _⟩

/-- Any function on the queries is a table, injective or not. -/
def table (entry : Q → E) (h : ∀ q, Pl.query (entry q) = q) : Table O.answers :=
  ⟨entry, by simp [Pl.answers_eq, h], by simp [Pl.answers_eq, h]⟩

/-- The execution with the same coins, whose table has the entry `g` in place of the old one. -/
def plant (e : S.Execution) (g : E) : S.Execution where
  coins := e.coins
  table := Pl.table (Function.update e.table.entry (Pl.query g) g) fun q => by
    by_cases same : q = Pl.query g <;> simp [query_entry, same]

theorem mem_plant_self (e : S.Execution) (g : E) : g ∈ (Pl.plant e g).table.entries :=
  Pl.mem_entries.2 (Function.update_self ..)

theorem mem_plant {e : S.Execution} {f g : E} (mem : f ∈ e.table.entries) (ne : Pl.query g ≠ Pl.query f) :
    f ∈ (Pl.plant e g).table.entries :=
  Pl.mem_entries.2 ((Function.update_of_ne ne.symm ..).trans (Pl.mem_entries.1 mem))

/-! ## The imaginary executions -/

open Classical in
/-- The collisions that can be planted in step `t`. Each answers the step's query with a value that the other party has.
There are none if that party has already asked the query. -/
def collisions (e : S.Execution) (t : ℕ) : Finset E :=
  {g | Pl.query g ∈ e.asks (S.active t) t ∧ (∀ i, ∀ f ∈ e.knows i t, Pl.query g ≠ Pl.query f) ∧
    ∃ f ∈ e.knows (S.active t).other t, Pl.value f = Pl.value g}

theorem mem_collisions {e : S.Execution} {g : E} : g ∈ Pl.collisions e t ↔
    Pl.query g ∈ e.asks (S.active t) t ∧ (∀ i, ∀ f ∈ e.knows i t, Pl.query g ≠ Pl.query f) ∧
      ∃ f ∈ e.knows (S.active t).other t, Pl.value f = Pl.value g := by simp [collisions]

/-- `Ω = Pr + Ω'`, with collisions planted in the first `t` steps. -/
def Ω (Pl : Planting O V p n) : (t : ℕ) → S.Execution → ℝ
  | 0, d => S.law.mass d
  | t + 1, d => Pl.Ω t d + ∑ e : S.Execution, ∑ g ∈ Pl.collisions e t, Pl.Ω t e * p * 𝟙[Pl.plant e g = d]

theorem mass_le_Ω (t : ℕ) (d : S.Execution) : S.law.mass d ≤ Pl.Ω t d := by
  induction t generalizing d with
  | zero => exact le_rfl
  | succ t ih =>
    exact le_add_of_le_of_nonneg (ih d) <| sum_nonneg fun e _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg ((S.law.mass_nonneg e).trans (ih e)) Pl.p_nonneg) (ind_nonneg _)

theorem Ω_nonneg (t : ℕ) (d : S.Execution) : 0 ≤ Pl.Ω t d := (S.law.mass_nonneg d).trans (Pl.mass_le_Ω t d)

theorem Ω_mono (d : S.Execution) : Monotone (Pl.Ω · d) := monotone_nat_of_le_succ fun t => le_add_of_nonneg_right <|
  sum_nonneg fun e _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Pl.Ω_nonneg t e) Pl.p_nonneg) (ind_nonneg _)

theorem sum_Ω_succ (t : ℕ) (φ : S.Execution → ℝ) :
    ∑ d, Pl.Ω (t + 1) d * φ d = ∑ e, Pl.Ω t e * (φ e + p * ∑ g ∈ Pl.collisions e t, φ (Pl.plant e g)) := by
  classical
  simp only [Ω, add_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  refine congrArg _ (sum_comm.trans (sum_congr rfl fun e _ => sum_comm.trans (sum_congr rfl fun g _ => ?_)))
  simp [ind, mul_assoc]

/-! ## Their total mass -/

theorem card_collisions_le (e : S.Execution) (t : ℕ) :
    #(Pl.collisions e t) ≤ #(e.asks (S.active t) t) * #(e.knows (S.active t).other t) := by
  classical
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_image_le (f := Pl.value)))
  rw [← card_product]
  exact card_le_card_of_injOn (fun g => (Pl.query g, Pl.value g))
    (fun g hg => by simpa using (Pl.mem_collisions.1 hg).imp_right And.right)
    fun f _ g _ same => Pl.entry_ext f g (congrArg Prod.fst same) (congrArg Prod.snd same)

/-- A step multiplies the mass by at most `1 + p k`, where `k` is the number of new pairs of queries. So the mass does
not grow if we weight each execution by `exp (p R)`, where `R` is the number of pairs still to come. -/
theorem sum_Ω_mul_exp_le (S : Stepwise O C M K) (t : ℕ) :
    ∑ e : S.Execution, Pl.Ω t e * Real.exp (p * (S.pairs - ∏ i, (#(e.knows i t) : ℝ))) ≤ Real.exp (p * S.pairs) := by
  induction t with
  | zero => simp only [Party.alice.prod_eq]; simp [Ω, ← sum_mul]
  | succ t ih =>
    rw [sum_Ω_succ]
    refine le_trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (Pl.Ω_nonneg t e)) ih
    -- Planting a collision changes nothing before the answer of this step.
    have same g (hg : g ∈ Pl.collisions e t) i : #((Pl.plant e g).knows i (t + 1)) = #(e.knows i (t + 1)) := by
      obtain ⟨knows, asks⟩ := (Pl.plant e g).same_past e rfl
        (fun i f hf => Pl.mem_plant (e.knows_subset i t hf) ((Pl.mem_collisions.1 hg).2.1 i f hf)) i
      rw [Execution.card_knows_succ, Execution.card_knows_succ, knows, asks]
    have few : (#(Pl.collisions e t) : ℝ) ≤ ∏ i, (#(e.knows i (t + 1)) : ℝ) - ∏ i, (#(e.knows i t) : ℝ) := by
      simp only [(S.active t).prod_eq, e.card_knows_succ, e.asks_of_not_active (S.active t).other_ne.symm,
        card_empty, add_zero, Nat.cast_add, Nat.cast_zero, add_mul, add_sub_cancel_left]
      exact_mod_cast Pl.card_collisions_le e t
    simp +contextual only [same]
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, add_comm, ← add_one_mul]
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left few Pl.p_nonneg])

/-- **Lemma 12.1 (planted collisions), total mass.** -/
theorem sum_Ω_le (S : Stepwise O C M K) (t : ℕ) : ∑ e : S.Execution, Pl.Ω t e ≤ Real.exp (p * S.pairs) := by
  refine le_trans (sum_le_sum fun e _ => le_mul_of_one_le_right (Pl.Ω_nonneg t e) ?_) (Pl.sum_Ω_mul_exp_le S t)
  have pairs : ∏ i, (#(e.knows i t) : ℝ) ≤ S.pairs :=
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => Nat.cast_le.2 (e.card_knows_le i t)
  exact Real.one_le_exp (mul_nonneg Pl.p_nonneg (sub_nonneg.2 pairs))

end Planting
end MerkleOptimal
