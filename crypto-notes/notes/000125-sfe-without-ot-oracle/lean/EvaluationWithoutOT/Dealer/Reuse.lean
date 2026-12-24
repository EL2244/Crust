import EvaluationWithoutOT.Background.Forgetting

/-!
# Recycling a small stock of randomness (Lemma 9.7)

Each pass would have the right law if the group of random values that it uses were independent of the previous pass. The
passes cycle through `s` pairs of groups and use a random member of each pair. Then each pass halves what is remembered
of a pair, and almost nothing is left when its turn comes again.
-/

noncomputable section
namespace EvaluationWithoutOT
variable {F Z : Type}

/-- The two groups that the pass `i` may use. -/
def groupOf (s i : ℕ) (b : Bool) : ℕ := 2 * (i % s) + b.toNat

theorem groupOf_lt {s : ℕ} (pos : 0 < s) (i : ℕ) (b : Bool) : groupOf s i b < 2 * s := by
  have pair := Nat.mod_lt i pos
  have member := b.toNat_le
  unfold groupOf
  omega

/-- The result of `i` passes with the stock `f`. The pass `Φ i σ e (f e)` is guided by the previous result `σ`, and uses
the group `e`. -/
def passes (s : ℕ) (Φ : ℕ → Z → ℕ → F → Law Z) (σ₀ : Z) (f : ℕ → F) : ℕ → Law Z
  | 0 => .pure σ₀
  | i + 1 => (passes s Φ σ₀ f i).bind fun σ => (unif Bool).bind fun b => Φ i σ (groupOf s i b) (f (groupOf s i b))

namespace Reuse
open Forgetting

/-- The result of `i` passes as a function of the stock. It is random because the groups are chosen at random. -/
def runs (s : ℕ) (Φ : ℕ → Z → ℕ → F → Law Z) (σ₀ : Z) : ℕ → Law ((ℕ → F) → Law Z)
  | 0 => .pure fun _ => .pure σ₀
  | i + 1 => (runs s Φ σ₀ i).bind fun P => law fun b : Bool => andThen P (Φ i · (groupOf s i b)) (groupOf s i b)

variable {s i : ℕ} {stock : Law (ℕ → F)} {Φ : ℕ → Z → ℕ → F → Law Z} {σ₀ : Z} {ρ : Law Z}

theorem passes_eq (f : ℕ → F) (i : ℕ) : passes s Φ σ₀ f i = (runs s Φ σ₀ i).bind (· f) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [passes, runs, ih, Law.bind_bind, law_bind, andThen]
    exact Law.bind_congr _ fun P => Law.bind_comm ..

theorem dominated_runs (right : ∀ σ b, (stock.bind fun f => Φ i σ (groupOf s i b) (f (groupOf s i b))) = ρ)
    {P : (ℕ → F) → Law Z} (hP : P ∈ (runs s Φ σ₀ (i + 1)).support) : Dominated stock P fun _ => ρ := fun f hf z hz => by
  obtain ⟨Q, -, hP⟩ := Law.mem_support_bind.1 hP
  obtain ⟨b, rfl⟩ := mem_support_law.1 hP
  obtain ⟨σ, -, hz⟩ := Law.mem_support_bind.1 hz
  rw [← right σ b]
  exact Law.mem_support_bind.2 ⟨f, hf, hz⟩

/-- One pass. Given the groups outside `S`, its result is off by at most half of what the previous result remembers of
these groups and of the pair that the pass chooses from. -/
theorem halving (indep : IndepCells stock)
    (right : ∀ σ b, (stock.bind fun f => Φ i σ (groupOf s i b) (f (groupOf s i b))) = ρ)
    {S : Set ℕ} (pair : ∀ b, groupOf s i b ∈ S) :
    ((runs s Φ σ₀ (i + 1)).ex fun P => divergence stock (forget stock S P) fun _ => ρ) ≤
      ((runs s Φ σ₀ i).ex fun P => information stock (forget stock {e | e ∈ S ∧ ∀ b, e ≠ groupOf s i b} P)) / 2 := by
  rw [runs, Law.ex_bind, ← Law.ex_div_const]
  refine Law.ex_mono _ fun P => ?_
  let rest : Set ℕ := {e | e ∈ S ∧ ∀ b, e ≠ groupOf s i b}
  -- With either member of the pair, the pass is off by at most what `P` remembers of that member.
  have each (b : Bool) :=
    divergence_andThen_le indep (right · b) (forget stock {groupOf s i (!b)} (forget stock rest P))
  have split (b : Bool) : forget stock S (andThen P (Φ i · (groupOf s i b)) (groupOf s i b)) =
      forget stock {groupOf s i b}
        (andThen (forget stock {groupOf s i (!b)} (forget stock rest P)) (Φ i · (groupOf s i b)) (groupOf s i b)) := by
    rw [← forget_andThen (by cases b <;> simp [groupOf]), ← forget_andThen (S := rest) fun h => h.2 b rfl,
      forget_forget indep (S := {groupOf s i b}) (U := {e | ∃ c, e = groupOf s i c}) (by cases b <;> simp [or_comm]),
      forget_forget indep (U := S)]
    grind
  -- The two amounts add up to at most what it remembers of the pair.
  rw [ex_law, ex_unif_bool, split, split]
  exact div_le_div_of_nonneg_right ((add_le_add (each false) (each true)).trans (superadditive indep ..)) (by norm_num)

/-- A group is not used twice within `s` passes. -/
theorem groupOf_ne {j : ℕ} (lt : j < i) (near : i < j + s) (b c : Bool) : groupOf s j b ≠ groupOf s i c := fun e => by
  have same : j % s = i % s := by cases b <;> cases c <;> simp [groupOf] at e <;> omega
  exact near.not_ge (Nat.ModEq.add_le_of_lt same lt)

/-- If the pairs of the last `l + 1` passes are forgotten, then the divergence has been halved `l + 1` times. -/
theorem halved {n B : ℕ} {target : ℕ → Law Z} (indep : IndepCells stock)
    (right : ∀ i ≤ n, ∀ σ b, (stock.bind fun f => Φ i σ (groupOf s i b) (f (groupOf s i b))) = target i)
    (few : ∀ i ≤ n, (target i).support.card ≤ 2 ^ B) (l : ℕ) :
    l < s → ∀ i ≤ n, ∀ S : Set ℕ, (∀ j ≤ i, i ≤ j + l → ∀ b, groupOf s j b ∈ S) →
      ((runs s Φ σ₀ (i + 1)).ex fun P => divergence stock (forget stock S P) fun _ => target i) ≤ B / 2 ^ (l + 1) := by
  induction l using Nat.strong_induction_on with | _ l ih =>
  intro hl i hi S recent
  rw [pow_succ, ← div_div]
  refine (halving indep (right i hi) (recent i le_rfl (by omega))).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  obtain _ | i := i
  · -- Before the first pass, nothing is remembered.
    have start (T) : forget stock T (fun _ => Law.pure σ₀) = fun _ => .pure σ₀ := funext fun _ => Law.bind_const ..
    simp only [runs, Law.ex_pure, information, divergence, start, Law.bind_const, klDiv_self, Law.ex_const]
    positivity
  have dom {P} (hP : P ∈ (runs s Φ σ₀ (i + 1)).support) := (dominated_runs (right i (by omega)) hP).forget indep
  obtain _ | l := l
  · -- A result never remembers more than its `B` bits.
    rw [pow_zero, div_one]
    exact Law.ex_le_const_support _ fun P hP => information_le_bits (dom hP _) (few i (by omega))
  · exact (Law.ex_mono_support _ fun P hP => information_le_divergence (dom hP _)).trans
      (ih l (by omega) (by omega) i (by omega) _ fun j le near b =>
        ⟨recent j (by omega) (by omega) b, groupOf_ne (by omega) (by omega) b⟩)

end Reuse

open Forgetting Reuse in
/-- **Lemma 9.7.** Suppose that with any fixed guide the pass `i` has the law `target i`, which has at most `2 ^ B`
values. Then it nearly has that law when it is guided by the previous pass. -/
theorem reuse {s n B : ℕ} (pos : 0 < s) {stock : Law (ℕ → F)} (indep : IndepCells stock)
    {Φ : ℕ → Z → ℕ → F → Law Z} {target : ℕ → Law Z}
    (right : ∀ i ≤ n, ∀ σ, ∀ e < 2 * s, (stock.bind fun f => Φ i σ e (f e)) = target i)
    (few : ∀ i ≤ n, (target i).support.card ≤ 2 ^ B) (σ₀ : Z) :
    Close (√(B / 2 ^ s)) (stock.bind fun f => passes s Φ σ₀ f (n + 1)) (target n) := by
  -- With the whole stock forgotten, the divergence has been halved `s` times.
  have small := halved (σ₀ := σ₀) indep (fun i hi σ b => right i hi σ _ (groupOf_lt pos i b)) few (s - 1) (by omega)
    n le_rfl Set.univ (by simp)
  have all (P : (ℕ → F) → Law Z) : forget stock Set.univ P = fun _ => stock.bind P := by funext f; simp [forget]
  simp only [Nat.sub_add_cancel pos, all, divergence, Law.ex_const] at small
  -- Pinsker's inequality turns this into a statistical distance.
  have dom (P) (hP : P ∈ (runs s Φ σ₀ (n + 1)).support) :=
    (dominated_runs (fun σ b => right n le_rfl σ _ (groupOf_lt pos n b)) hP).bind_subset
  simp only [passes_eq]
  rw [Law.bind_comm]
  refine (KLAtMost.close ⟨fun z hz => ?_, (klDiv_mixture_le _ dom).trans small⟩).mono
    (Real.sqrt_le_sqrt (half_le_self (by positivity)))
  obtain ⟨P, hP, hz⟩ := Law.mem_support_bind.1 hz
  exact dom P hP hz

/-- Suppose that with a good guide, a pass of `Φ'` agrees with the pass of `Φ` whenever the latter has a good result.
Then the two sequences agree unless some pass of `Φ` goes wrong. -/
theorem close_passes {s n : ℕ} (pos : 0 < s) {Φ Φ' : ℕ → Z → ℕ → F → Law Z} {σ₀ : Z} {f : ℕ → F} {Good : ℕ → Z → Prop}
    (h : ∀ i < n, ∀ σ, Good i σ → ∀ e < 2 * s,
      Close ((Φ i σ e (f e)).pr (¬Good (i + 1) ·)) (Φ' i σ e (f e)) (Φ i σ e (f e))) :
    Close (∑ i ∈ Finset.range n, ((passes s Φ σ₀ f i).pr (¬Good i ·) + (passes s Φ σ₀ f (i + 1)).pr (¬Good (i + 1) ·)))
      (passes s Φ' σ₀ f n) (passes s Φ σ₀ f n) := by
  classical
  induction n with
  | zero => exact Close.refl _
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine ((ih fun i hi => h i (by omega)).bind_left _).trans ?_
    rw [passes, Law.pr_bind, Law.pr_eq, ← Law.ex_add]
    refine Close.bind_ex _ fun σ => ?_
    by_cases good : Good n σ
    · rw [ite_eq_right (not_not.2 good), zero_add, Law.pr_bind]
      exact Close.bind_ex _ fun b => h n (Nat.lt_succ_self n) σ good _ (groupOf_lt pos n b)
    · rw [ite_eq_left good]
      exact (close_one _ _).mono (le_add_of_nonneg_right (Law.pr_nonneg ..))

end EvaluationWithoutOT
