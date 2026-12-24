import KeysThatCompose.Background.Groups
import Shared.Probability.Concentration.Hoeffding

/-!
# A short list of keys is as good as one key

Both attacks of the reduction use `160 n` known pairs, and end with a list of polynomially many candidates for the key.
The last `n` pairs are spare. By Hoeffding's bound they measure how well each candidate works, so the candidate that
explains the most of them is nearly the best on the list.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Complexity Cryptography Filter Finset

section
variable {G X : Type} [Group G] [MulAction G X] (μ : Law X) (g : G) {t : ℕ}

/-! ## Short lists -/

/-- The probability that `g'` encrypts a fresh plaintext as `g` does. -/
def agreement (g' : G) : ℝ := μ.pr fun y => g' • y = g • y

/-- How well the best of the candidates works. -/
def bestAgreement (candidates : List G) : ℝ := candidates.foldr (fun g' => max (agreement μ g g')) 0

theorem bestAgreement_le_iff {candidates : List G} {c : ℝ} :
    bestAgreement μ g candidates ≤ c ↔ (∀ g' ∈ candidates, agreement μ g g' ≤ c) ∧ 0 ≤ c := by
  induction candidates with
  | nil => simp [bestAgreement]
  | cons g' rest ih => rw [List.forall_mem_cons, and_assoc, ← ih]; exact max_le_iff

theorem bestAgreement_nonneg (candidates : List G) : 0 ≤ bestAgreement μ g candidates :=
  ((bestAgreement_le_iff μ g).1 le_rfl).2

theorem le_bestAgreement {candidates : List G} {g' : G} (h : g' ∈ candidates) :
    agreement μ g g' ≤ bestAgreement μ g candidates :=
  ((bestAgreement_le_iff μ g).1 le_rfl).1 g' h

/-- From `t` known pairs, `candidates` makes a list of at most `size` keys. Whatever the real key is, the best of them
works seven times out of ten, on average. -/
structure IsShortlist (size : ℕ) (candidates : (Fin t → X × X) → List G) : Prop where
  short : ∀ pairs, (candidates pairs).length ≤ size
  works : ∀ g : G, 7 / 10 ≤ (μ.iid (Fin t)).ex fun u => bestAgreement μ g (candidates fun i => (u i, g • u i))

/-! ## Choosing with spare pairs -/

open Classical in
/-- The number of pairs that the key explains. -/
def hits (pairs : Fin t → X × X) (g' : G) : ℕ := #{i | g' • (pairs i).1 = (pairs i).2}

/-- The candidate that explains the most pairs. The identity counts as a candidate, in case there is no other. -/
def favorite (pairs : Fin t → X × X) (candidates : List G) : G :=
  (1 :: candidates).maxOn (hits pairs) (List.cons_ne_nil _ _)

theorem favorite_eq_foldl (pairs : Fin t → X × X) (candidates : List G) : favorite pairs candidates =
    candidates.foldl (fun best g' => if hits pairs g' ≤ hits pairs best then best else g') 1 :=
  congrArg (candidates.foldl · 1) (funext₂ fun _ _ => maxOn_eq_ite)

/-- Tested on `t` spare pairs, the favorite is nearly as good as the best candidate. -/
theorem bestAgreement_le_favorite (candidates : List G) {δ : ℝ} (hδ : 0 ≤ δ) :
    bestAgreement μ g candidates ≤
      ((μ.iid (Fin t)).ex fun u => agreement μ g (favorite (fun i => (u i, g • u i)) candidates)) +
        2 * δ + (candidates.length + 1) * (2 * Real.exp (-(2 * t * δ ^ 2))) := by
  classical
  let Misleads (u : Fin t → X) : Prop :=
    ∃ g' ∈ (1 :: candidates).toFinset, δ ≤ |(hits (fun i => (u i, g • u i)) g' : ℝ) / t - agreement μ g g'|
  have rare : (μ.iid (Fin t)).pr Misleads ≤ (candidates.length + 1) * (2 * Real.exp (-(2 * t * δ ^ 2))) := by
    refine (Law.pr_exists_mem_le_card_mul _ _ fun g' _ => ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le (1 :: candidates)) (by positivity))
    simpa only [Fintype.card_fin, hits, agreement] using μ.hoeffding_frequency (Fin t) (fun y => g' • y = g • y) hδ
  have loss := (μ.iid (Fin t)).ex_le_add_pr (bad := Misleads) (c := 2 * δ)
    (φ := fun u => bestAgreement μ g candidates - agreement μ g (favorite (fun i => (u i, g • u i)) candidates))
    (by linarith)
    (fun u => (sub_le_self _ (μ.pr_nonneg _)).trans
      ((bestAgreement_le_iff μ g).2 ⟨fun _ _ => μ.pr_le_one _, zero_le_one⟩))
    fun u accurate => by
      simp only [Misleads, List.mem_toFinset, not_exists, not_and, not_le, abs_lt] at accurate
      let pairs (i : Fin t) := (u i, g • u i)
      refine sub_le_iff_le_add.2
        ((bestAgreement_le_iff μ g).2 ⟨fun g' h => ?_, add_nonneg (by linarith) (μ.pr_nonneg _)⟩)
      have mem : g' ∈ 1 :: candidates := List.mem_cons_of_mem _ h
      have most : (hits pairs g' : ℝ) / t ≤ hits pairs (favorite pairs candidates) / t := by
        gcongr
        exact List.le_apply_maxOn_of_mem mem
      linarith [(accurate (favorite pairs candidates) List.maxOn_mem).2, (accurate g' mem).1]
  rw [Law.ex_sub, Law.ex_const] at loss
  linarith

/-! ## The solver -/

variable {n : ℕ} {Y : Type}

def firstPart (u : Fin (161 * n) → Y) (i : Fin (160 * n)) : Y := u ⟨i, by omega⟩

def sparePart (u : Fin (161 * n) → Y) (i : Fin n) : Y := u ⟨160 * n + i, by omega⟩

/-- The two parts of a sample are independent. -/
theorem ex_firstPart_sparePart (f : (Fin (160 * n) → X) → (Fin n → X) → ℝ) :
    ((μ.iid (Fin (161 * n))).ex fun u => f (firstPart u) (sparePart u)) =
      (μ.iid (Fin (160 * n))).ex fun u => (μ.iid (Fin n)).ex (f u) := by
  have injective : Function.Injective (Sum.elim (firstPart (n := n) id) (sparePart id)) := by
    rintro (i | i) (j | j) <;> simp [firstPart, sparePart, Fin.ext_iff] <;> omega
  exact congrArg (Law.ex · fun v => f (fun i => v (.inl i)) fun i => v (.inr i))
    ((Law.pi_map_comp (fun _ => μ) injective).trans (Law.pi_sumElim _))

/-- Make candidates from the first `160 n` pairs, and choose among them with the last `n`. -/
def solver (candidates : (Fin (160 * n) → X × X) → List G) (pairs : Fin (161 * n) → X × X) : G :=
  favorite (sparePart pairs) (candidates (firstPart pairs))

end

theorem eventually_pow_mul_exp_lt (c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c * Real.exp (-(n * δ)) < ε := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt c (Real.one_lt_exp_iff.2 hδ)).eventually (gt_mem_nhds hε)]
    with n small
  rwa [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg] at small

/-- **A short list is enough.** For large `n`, the solver finds a working key three times out of five. -/
theorem shortlist_suffices (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [MulAction (Key n) X] (μ : Law X)
    (candidates : (Fin (160 * n) → X × X) → List (Key n)),
    IsShortlist μ (n ^ c) candidates → 3 / 5 ≤ recoveryRate μ (solver candidates) := by
  filter_upwards [eventually_pow_mul_exp_lt c (δ := 2 / 625) (ε := 1 / 200) (by norm_num) (by norm_num),
    eventually_gt_atTop 0] with n small pos X _ μ candidates h
  have error (pairs) : ((candidates pairs).length + 1) * (2 * Real.exp (-(2 * n * (1 / 25) ^ 2))) ≤ 1 / 50 := by
    have short : ((candidates pairs).length + 1 : ℝ) ≤ 2 * n ^ c := by
      exact_mod_cast (Nat.add_le_add (h.short pairs) (Nat.one_le_pow c n pos)).trans (two_mul _).ge
    rw [show 2 * (n : ℝ) * (1 / 25) ^ 2 = n * (2 / 625) by ring]
    exact (mul_le_mul_of_nonneg_right short (by positivity)).trans (by linarith)
  refine Law.const_le_ex _ fun g => ?_
  have loss := (μ.iid (Fin (160 * n))).ex_mono fun u =>
    (bestAgreement_le_favorite μ g (t := n) (candidates fun i => (u i, g • u i)) (δ := 1 / 25) (by norm_num)).trans
      (add_le_add le_rfl (error _))
  rw [Law.ex_add, Law.ex_add, Law.ex_const, Law.ex_const, ← ex_firstPart_sparePart] at loss
  rw [knownPairs, Law.iid, Law.pi_map]
  show 3 / 5 ≤ (μ.iid (Fin (161 * n))).ex fun u => agreement μ g
    (favorite (fun i => (sparePart u i, g • sparePart u i)) (candidates fun i => (firstPart u i, g • firstPart u i)))
  linarith [h.works g]

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ} {X : α → Type} [∀ a, Coded (X a)] [∀ a, MulAction (Key (n a)) (X a)]

theorem ptime_solver {candidates : ∀ a, (Fin (160 * n a) → X a × X a) → List (Key (n a))}
    (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n)
    (h : PTime (ext e fun a => Fin (160 * n a) → X a × X a) fun p => candidates p.1 p.2) :
    PTime (ext e fun a => Fin (161 * n a) → X a × X a) fun p => solver (candidates p.1) p.2 := by
  simp only [solver, favorite_eq_foldl]
  unfold hits firstPart sparePart
  ptime

end KeysThatCompose.Reduction
