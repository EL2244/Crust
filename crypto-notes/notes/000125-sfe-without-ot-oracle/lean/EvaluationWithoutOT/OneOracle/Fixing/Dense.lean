import EvaluationWithoutOT.Background.Algorithms
import EvaluationWithoutOT.Background.Conditioning

/-!
# Any noticeable set of oracles looks like a source

Let `E` be a set of oracles of probability above `2 ^ (-S)`. Condition on a few facts about the oracle, again and again,
as long as this makes `E` likelier by a factor `1 + δ`. That stops after about `S / δ` steps. From then on, no algorithm
with few queries can tell an oracle in `E` from any other oracle with those facts. Otherwise the facts that it learned
would provide one more step.

This takes the place of the paper's many-instance argument (Lemma 6.8).
-/

noncomputable section
namespace EvaluationWithoutOT
open Classical

variable {Ω F Q R α β : Type}

/-- A random oracle and the facts that one can learn about it. Only `Normal` oracles need to be described by facts. -/
structure Evidence (Ω F : Type) where
  μ : Law Ω
  Normal : Ω → Prop
  Holds : F → Ω → Prop

namespace Evidence
variable (W : Evidence Ω F)

/-- All the facts in `h` are true of `ω`. -/
def All (h : Finset F) (ω : Ω) : Prop := ∀ f ∈ h, W.Holds f ω

/-- The oracle, given the facts `h`. -/
def given (h : Finset F) : Law Ω := W.μ.cond (W.All h)

/-- The facts `leaf ω` are true of `ω`, and they determine both themselves and `g ω`, like a leaf of a decision tree. -/
def Certifies (leaf : Ω → Finset F) (g : Ω → α) : Prop :=
  ∀ ω ∈ W.μ.support, W.Normal ω →
    W.All (leaf ω) ω ∧ ∀ ω' ∈ W.μ.support, W.All (leaf ω) ω' → leaf ω' = leaf ω ∧ g ω' = g ω

/-- `g` is certified by at most `n` facts from `U`. -/
def Certified (U : F → Prop) (n : ℕ) (g : Ω → α) : Prop :=
  ∃ leaf, W.Certifies leaf g ∧ ∀ ω ∈ W.μ.support, (leaf ω).card ≤ n ∧ ∀ f ∈ leaf ω, U f

/-- Given `h`, the event `E` has probability above `c`. -/
def Raises (E : Ω → Prop) (c : ℝ) (h : Finset F) : Prop := c * W.μ.pr (W.All h) < W.μ.pr fun ω => W.All h ω ∧ E ω

/-- Every mixture of nonnegative functions, each certified by `n` facts from `U`, is somewhere in `E` at most `1 + δ`
times its mean given `h`. -/
def Dense (E : Ω → Prop) (h : Finset F) (U : F → Prop) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ G : Law (Ω → ℝ), (∀ g ∈ G.support, W.Certified U n g ∧ ∀ ω, 0 ≤ g ω) →
    ∃ ω, E ω ∧ G.ex (· ω) ≤ (1 + δ) * (W.given h).ex fun ω => G.ex (· ω)

variable {W} {U : F → Prop} {m n : ℕ} {E : Ω → Prop} {h h₀ : Finset F} {c δ : ℝ}

/-! ## The output of an algorithm is certified by few facts -/

theorem all_union {h' : Finset F} {ω : Ω} : W.All (h ∪ h') ω ↔ W.All h ω ∧ W.All h' ω := Finset.forall_mem_union

theorem Certified.const {g : Ω → α} (same : ∀ ω ∈ W.μ.support, ∀ ω' ∈ W.μ.support, g ω' = g ω) : W.Certified U n g :=
  ⟨fun _ => ∅, fun ω hω _ => ⟨by simp [All], fun ω' hω' _ => ⟨rfl, same ω hω ω' hω'⟩⟩, by simp⟩

theorem Certified.mono {g : Ω → α} (hg : W.Certified U m g) (le : m ≤ n) : W.Certified U n g :=
  hg.imp fun _ h => ⟨h.1, fun ω hω => (h.2 ω hω).imp_left (·.trans le)⟩

theorem Certified.bind {f : Ω → α} {g : α → Ω → β} (hf : W.Certified U m f) (hg : ∀ a, W.Certified U n (g a)) :
    W.Certified U (m + n) fun ω => g (f ω) ω := by
  obtain ⟨first, certifies, small⟩ := hf
  choose rest certifies' small' using hg
  refine ⟨fun ω => first ω ∪ rest (f ω) ω, fun ω hω normal => ?_, fun ω hω => ?_⟩
  · obtain ⟨holds, determines⟩ := certifies ω hω normal
    obtain ⟨holds', determines'⟩ := certifies' (f ω) ω hω normal
    refine ⟨all_union.2 ⟨holds, holds'⟩, fun ω' hω' all => ?_⟩
    simp only [determines ω' hω' (all_union.1 all).1, determines' ω' hω' (all_union.1 all).2, and_self]
  · exact ⟨(Finset.card_union_le ..).trans (Nat.add_le_add (small ω hω).1 (small' _ ω hω).1),
      Finset.forall_mem_union.2 ⟨(small ω hω).2, (small' _ ω hω).2⟩⟩

/-- If `n` facts certify each answer, then `m * n` facts certify the output after `m` queries. -/
theorem certified_of_queryable {answer : Ω → Q → R} {ok : Set Q} (each : ∀ q ∈ ok, W.Certified U n (answer · q))
    {g : (Q → R) → α} (hg : Queryable ok m g) : W.Certified U (m * n) fun ω => g (answer ω) := by
  obtain ⟨A, within, run⟩ := hg
  simp only [← run]
  clear run
  induction A generalizing m with
  | ret a => exact .const fun _ _ _ _ => rfl
  | ask q k ih =>
    match m, within with
    | m + 1, within => exact ((each q within.1).bind fun r => ih r (within.2 r)).mono (by rw [Nat.succ_mul]; omega)

/-! ## Adding facts until none helps -/

/-- If no leaf raises the probability of `E` above `c`, then `E` carries at most a fraction `c` of the mean of `g`. -/
theorem Certifies.ex_le {leaf : Ω → Finset F} {g : Ω → ℝ} (cert : W.Certifies leaf g) (nonneg : ∀ ω, 0 ≤ g ω)
    (normal : ∀ ω, E ω → W.Normal ω) (hc : 0 ≤ c) (flat : ∀ ω ∈ W.μ.support, E ω → ¬W.Raises E c (h ∪ leaf ω)) :
    (W.μ.ex fun ω => if W.All h ω ∧ E ω then g ω else 0) ≤ c * W.μ.ex fun ω => if W.All h ω then g ω else 0 := by
  rw [← Law.ex_const_mul]
  refine ex_le_ex_by_fibres _ leaf fun l => ?_
  have right (ω : Ω) : 0 ≤ c * if W.All h ω then g ω else 0 := mul_nonneg hc (by split_ifs <;> simp [nonneg])
  by_cases met : ∃ ω ∈ W.μ.support, E ω ∧ leaf ω = l
  swap
  · -- A leaf that misses `E` contributes nothing on the left.
    refine Law.ex_mono_support _ fun ω hω => ?_
    split
    next e => exact (ite_eq_right fun h : W.All h ω ∧ E ω => met ⟨ω, hω, h.2, e⟩).trans_le (right ω)
    next => exact le_rfl
  -- On any other leaf `g` is constant, and `E` has at most a fraction `c` of the mass.
  obtain ⟨ω₀, mem, e, rfl⟩ := met
  have same := (cert ω₀ mem (normal _ e)).2
  calc _ ≤ g ω₀ * W.μ.pr fun ω => W.All (h ∪ leaf ω₀) ω ∧ E ω := by
        rw [Law.pr_eq, ← Law.ex_const_mul]
        refine Law.ex_mono_support _ fun ω hω => ?_
        by_cases on : leaf ω = leaf ω₀ ∧ W.All h ω ∧ E ω
        · have all := on.1 ▸ (cert ω hω (normal _ on.2.2)).1
          simp [on, all_union, all, (same ω hω all).2]
        · have := nonneg ω₀
          split_ifs <;> simp_all
    _ ≤ g ω₀ * (c * W.μ.pr (W.All (h ∪ leaf ω₀))) := mul_le_mul_of_nonneg_left (not_lt.1 (flat ω₀ mem e)) (nonneg _)
    _ ≤ _ := by
        rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_const_mul]
        refine Law.ex_mono_support _ fun ω hω => ?_
        by_cases all : W.All (h ∪ leaf ω₀) ω
        · simp [all, (all_union.1 all).1, same ω hω (all_union.1 all).2, mul_comm]
        · rw [ite_eq_right all, mul_zero, mul_zero]
          split
          exacts [right ω, le_rfl]

/-- Some leaf keeps `E` as likely as it was. -/
theorem Raises.refine {leaf : Ω → Finset F} (raises : W.Raises E c h) (cert : W.Certifies leaf fun _ => (1 : ℝ))
    (normal : ∀ ω, E ω → W.Normal ω) (hc : 0 ≤ c) : ∃ ω ∈ W.μ.support, E ω ∧ W.Raises E c (h ∪ leaf ω) := by
  by_contra none
  have := cert.ex_le (h := h) (fun _ => zero_le_one) normal hc fun ω hω e r => none ⟨ω, hω, e, r⟩
  rw [← Law.pr_eq, ← Law.pr_eq] at this
  exact not_lt.2 this raises

theorem Raises.pr_pos (raises : W.Raises E c h) (hc : 0 ≤ c) : 0 < W.μ.pr fun ω => W.All h ω ∧ E ω :=
  (mul_nonneg hc (Law.pr_nonneg ..)).trans_lt raises

theorem Raises.lt_one (raises : W.Raises E c h) : c < 1 :=
  not_le.1 fun large =>
    not_lt.2 ((Law.pr_mono _ fun _ => And.left).trans (le_mul_of_one_le_left (Law.pr_nonneg ..) large)) raises

/-- If `n` more facts cannot make `E` likelier by a factor `1 + δ`, then conditioning on `E` cannot raise the mean of
a function that they certify by more than this factor. -/
theorem Raises.dense (raises : W.Raises E c h) (normal : ∀ ω, E ω → W.Normal ω) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (last : ∀ more : Finset F, more.card ≤ n → (∀ f ∈ more, U f) → ¬W.Raises E (c * (1 + δ)) (h ∪ more)) :
    W.Dense E h U n δ := by
  intro G certified
  have pos := raises.pr_pos hc
  obtain ⟨ω, mem, below⟩ := (W.μ.cond fun ω => W.All h ω ∧ E ω).exists_mem_le_ex fun ω => G.ex (· ω)
  obtain ⟨-, -, inE⟩ := (Law.mem_support_cond pos).1 mem
  refine ⟨ω, inE, below.trans ?_⟩
  rw [Law.ex_comm, Law.ex_comm (W.given _), ← Law.ex_const_mul]
  refine Law.ex_mono_support _ fun g hg => ?_
  obtain ⟨⟨leaf, cert, small⟩, nonneg⟩ := certified g hg
  have share := cert.ex_le (h := h) (c := c * (1 + δ)) nonneg normal (by positivity) fun ω hω _ =>
    last _ (small ω hω).1 (small ω hω).2
  rw [← Law.pr_mul_ex_cond, ← Law.pr_mul_ex_cond] at share
  refine le_of_mul_le_mul_left (share.trans ?_) pos
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_of_lt raises)
    (mul_nonneg (by positivity) (Law.ex_nonneg _ _ nonneg)))
  simp only [given]
  ring

/-- **The dense source.** That point is reached within `J` steps of `n` facts each, since a probability is at most 1. -/
theorem Raises.exists_dense {J : ℕ} (start : W.Raises E c h₀) (normal : ∀ ω, E ω → W.Normal ω) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (enough : 1 ≤ c * (1 + δ) ^ J) (U : F → Prop) (n : ℕ) :
    ∃ h : Finset F, h.card ≤ J * n ∧ (∀ f ∈ h, U f) ∧ 0 < W.μ.pr (W.All (h₀ ∪ h)) ∧ W.Dense E (h₀ ∪ h) U n δ := by
  let Step (j : ℕ) := ∃ h : Finset F, h.card ≤ j * n ∧ (∀ f ∈ h, U f) ∧ W.Raises E (c * (1 + δ) ^ j) (h₀ ∪ h)
  have bounded {j : ℕ} : Step j → j < J := fun ⟨_, _, _, raises⟩ =>
    not_le.1 fun _ => raises.lt_one.not_ge (enough.trans (by gcongr; linarith))
  obtain ⟨j, step, last⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (¬Step ·))
    (not_not.2 ⟨∅, by simp, by simp, by simpa using start⟩) ⟨J, fun step => (bounded step).false⟩
  have le := (bounded (not_not.1 step)).le
  obtain ⟨h, card, small, raises⟩ := not_not.1 step
  refine ⟨h, card.trans (Nat.mul_le_mul_right _ le), small,
    (raises.pr_pos (by positivity)).trans_le (Law.pr_mono _ fun _ => And.left),
    raises.dense normal (by positivity) hδ fun more few small' raises' => last ⟨h ∪ more, ?_, ?_, ?_⟩⟩
  · exact (Finset.card_union_le ..).trans (Nat.succ_mul j n ▸ Nat.add_le_add card few)
  · exact Finset.forall_mem_union.2 ⟨small, small'⟩
  · rwa [← Finset.union_assoc, pow_succ, ← mul_assoc]

end Evidence
end EvaluationWithoutOT
