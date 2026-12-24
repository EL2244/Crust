import EvaluationWithoutOT.Background.Cells
import Shared.Probability.Divergence.Information

/-!
# How much a random output remembers of independent cells

An *output* `P` has the law `P f` when the table of cells is `f`. To forget some cells is to average over them. The mean
divergence between an output and what is left after forgetting is the conditional mutual information with the forgotten
cells. These are the facts about it that Lemma 9.7 needs.
-/

noncomputable section
namespace EvaluationWithoutOT.Forgetting
open Classical

variable {ι F Z Z' : Type} (μ : Law (ι → F))

/-- The output with the cells in `S` drawn afresh. -/
def forget (S : Set ι) (P : (ι → F) → Law Z) (f : ι → F) : Law Z := μ.bind fun y => P (S.piecewise y f)

/-- The Kullback–Leibler divergence between two outputs, on average over the table. -/
def divergence (P Q : (ι → F) → Law Z) : ℝ := μ.ex fun f => klDiv (P f) (Q f)

/-- The divergence is finite. -/
def Dominated (P Q : (ι → F) → Law Z) : Prop := ∀ f ∈ μ.support, (P f).support ⊆ (Q f).support

/-- The mutual information between the output and the table. -/
def information (P : (ι → F) → Law Z) : ℝ := divergence μ P fun _ => μ.bind P

variable {μ} {P Q : (ι → F) → Law Z} {ρ : Law Z} {S T : Set ι}

theorem forget_piecewise (y f : ι → F) : forget μ S P (S.piecewise y f) = forget μ S P f :=
  μ.bind_congr fun z => congrArg P (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])

theorem forget_forget (h : IndepCells μ) {U : Set ι} (union : ∀ i, i ∈ U ↔ i ∈ S ∨ i ∈ T) :
    forget μ S (forget μ T P) = forget μ U P := by
  refine funext fun f => Law.ext' fun φ => Eq.trans ?_ (h T fun y => (P (U.piecewise y f)).ex φ)
  refine μ.ex_congr fun x => μ.ex_congr fun y => congrArg (fun g => (P g).ex φ) (funext fun i => ?_)
  by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp [Set.piecewise, union, s, t]

theorem dominated_forget : Dominated μ P (forget μ S P) := fun f hf _ hz =>
  Law.mem_support_bind.2 ⟨f, hf, by rwa [Set.piecewise_same]⟩

theorem dominated_bind : Dominated μ P fun _ => μ.bind P := fun f hf _ hz => Law.mem_support_bind.2 ⟨f, hf, hz⟩

theorem Dominated.bind_subset (d : Dominated μ P fun _ => ρ) : (μ.bind P).support ⊆ ρ.support := fun _ hz =>
  let ⟨f, hf, hz⟩ := Law.mem_support_bind.1 hz
  d f hf hz

private theorem piecewise_possible (h : IndepCells μ) {f y : ι → F} (hf : f ∈ μ.support) (hy : y ∈ μ.support) :
    S.piecewise y f ∈ μ.support := by
  rw [← show (μ.bind fun x => μ.map fun y => S.piecewise y x) = μ from Law.ext' (h S)]
  exact Law.mem_support_bind.2 ⟨f, hf, Law.mem_support_map.2 ⟨y, hy, rfl⟩⟩

theorem Dominated.forget (h : IndepCells μ) (d : Dominated μ P fun _ => ρ) (S : Set ι) :
    Dominated μ (forget μ S P) fun _ => ρ := fun _ hf _ hz =>
  let ⟨_, hy, hz⟩ := Law.mem_support_bind.1 hz
  d _ (piecewise_possible h hf hy) hz

/-- Convexity. -/
theorem divergence_forget_le (h : IndepCells μ) (d : Dominated μ P Q) (S : Set ι) :
    divergence μ (forget μ S P) (forget μ S Q) ≤ divergence μ P Q :=
  (μ.ex_mono_support fun _ hf => klDiv_bind_le_ex μ fun _ hy => d _ (piecewise_possible h hf hy)).trans
    (h S fun f => klDiv (P f) (Q f)).le

/-- The chain rule. -/
theorem divergence_eq_add (h : IndepCells μ) (d : Dominated μ P fun _ => ρ) (S : Set ι) :
    divergence μ P (fun _ => ρ) = divergence μ P (forget μ S P) + divergence μ (forget μ S P) fun _ => ρ := by
  unfold divergence
  rw [← h S fun f => klDiv (P f) ρ, ← h S fun f => klDiv (P f) (forget μ S P f), ← Law.ex_add]
  simp only [forget_piecewise]
  exact μ.ex_congr_support fun f hf =>
    ex_klDiv_eq_add μ (f := fun y => P (S.piecewise y f)) fun _ hy => d _ (piecewise_possible h hf hy)

/-- No fixed law is closer to the output, on average, than its own mean. -/
theorem information_le_divergence (d : Dominated μ P fun _ => ρ) : information μ P ≤ divergence μ P fun _ => ρ :=
  (le_add_of_nonneg_right (klDiv_nonneg d.bind_subset)).trans (ex_klDiv_eq_add μ d).ge

/-- An output of `B` bits remembers at most `B` bits. -/
theorem information_le_bits {B : ℕ} (d : Dominated μ P fun _ => ρ) (few : ρ.support.card ≤ 2 ^ B) :
    information μ P ≤ B := by
  classical
  have d' : Dominated μ P fun _ => unifOn ρ.support ρ.support_nonempty := by simpa [Dominated] using d
  have pos : (0 : ℝ) < ρ.support.card := by exact_mod_cast Finset.card_pos.2 ρ.support_nonempty
  refine (information_le_divergence d').trans (μ.ex_le_const_support fun f hf =>
    (klDiv_le_log_of_mass_le (C := 2 ^ B) fun z => ?_).trans ?_)
  · rw [mass_unifOn]
    split_ifs with hz
    · rw [mul_one_div]
      exact (Law.mass_le_one ..).trans ((one_le_div pos).2 (by exact_mod_cast few))
    · simp [Law.mass_eq_zero fun h => hz (d f hf h)]
  · rw [Real.log_pow]
    exact mul_le_of_le_one_right B.cast_nonneg (by linarith [Real.log_two_lt_d9])

/-- What an output remembers of one set of cells, and what it remembers of another, add up to at most all that it
remembers. -/
theorem superadditive (h : IndepCells μ) (P : (ι → F) → Law Z) (S T : Set ι) :
    divergence μ (forget μ T P) (forget μ S (forget μ T P)) + divergence μ (forget μ S P) (forget μ T (forget μ S P)) ≤
      information μ P := by
  have d := dominated_bind (μ := μ) (P := P)
  have rest : 0 ≤ divergence μ (forget μ S (forget μ T P)) fun _ => μ.bind P :=
    μ.const_le_ex_support fun f hf => klDiv_nonneg ((d.forget h T).forget h S f hf)
  have comm : forget μ T (forget μ S P) = forget μ S (forget μ T P) :=
    (forget_forget h (U := S ∪ T) fun _ => Or.comm).trans (forget_forget h fun _ => Iff.rfl).symm
  rw [information, divergence_eq_add h d T, divergence_eq_add h (d.forget h T) S, comm]
  linarith [divergence_forget_le h (dominated_forget (P := P) (S := T)) S]

/-- Continue from the output of `P`, using the cell `e`. -/
def andThen (P : (ι → F) → Law Z) (Φ : Z → F → Law Z') (e : ι) (f : ι → F) : Law Z' := (P f).bind fun σ => Φ σ (f e)

/-- Data processing. If `Φ` has the right law with a fresh cell, then it is off only by what `P` remembers of that
cell. -/
theorem divergence_andThen_le (h : IndepCells μ) {Φ : Z → F → Law Z'} {e : ι} {target : Law Z'}
    (right : ∀ σ, (μ.bind fun f => Φ σ (f e)) = target) (P : (ι → F) → Law Z) :
    divergence μ (forget μ {e} (andThen P Φ e)) (fun _ => target) ≤ divergence μ P (forget μ {e} P) := by
  have fresh : forget μ {e} (andThen (forget μ {e} P) Φ e) = fun _ => target := funext fun f => by
    rw [forget]
    simp only [andThen, forget_piecewise, Set.piecewise_eq_of_mem, Set.mem_singleton_iff]
    rw [Law.bind_comm]
    simp only [right, Law.bind_const]
  rw [← fresh]
  refine (divergence_forget_le h (fun f hf z hz => ?_) _).trans
    (μ.ex_mono_support fun f hf => klDiv_bind_le (dominated_forget f hf) _)
  obtain ⟨σ, hσ, hz⟩ := Law.mem_support_bind.1 hz
  exact Law.mem_support_bind.2 ⟨σ, dominated_forget f hf hσ, hz⟩

theorem forget_andThen {Φ : Z → F → Law Z'} {e : ι} (he : e ∉ S) :
    forget μ S (andThen P Φ e) = andThen (forget μ S P) Φ e :=
  funext fun f => by simp [forget, andThen, he]

end EvaluationWithoutOT.Forgetting
