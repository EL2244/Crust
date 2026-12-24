import Shared.Complexity.Classes.Witness
import Shared.Complexity.Definitions.Promise
import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Probability.Basic
import Shared.Probability.Part
import Shared.Probability.Concentration.Hoeffding

/-!
# Making the error small

A test whose chances of passing differ by an inverse polynomial in two cases is repeated on blocks of fresh coins, and the
passes are counted. This works for tests in P and for tests in NP.
-/

noncomputable section

namespace Complexity

/-! ## Strings of fair coins -/

section Coins
variable {m N : ℕ} {F G : List Bool → Prop}

theorem coinProb_eq_pr (m : ℕ) (F : List Bool → Prop) :
    coinProb m F = (unif (Fin m → Bool)).pr fun r => F (List.ofFn r) := by
  rw [pr_unif', coinProb, Nat.card_eq_fintype_card (α := Fin m → Bool)]
  simp

theorem coinProb_mono (h : ∀ r, r.length = m → F r → G r) : coinProb m F ≤ coinProb m G := by
  simp only [coinProb_eq_pr]
  exact Law.pr_mono _ fun r => h _ (by simp)

theorem coinProb_nonneg : 0 ≤ coinProb m F := by rw [coinProb_eq_pr]; exact Law.pr_nonneg ..
theorem coinProb_le_one : coinProb m F ≤ 1 := by rw [coinProb_eq_pr]; exact Law.pr_le_one ..
theorem coinProb_not : (coinProb m fun r => ¬F r) = 1 - coinProb m F := by simp only [coinProb_eq_pr, Law.pr_not]
theorem coinProb_eq_zero (h : ∀ r, ¬F r) : coinProb m F = 0 := by simp [coinProb_eq_pr, h]
theorem coinProb_eq_one (h : ∀ r, F r) : coinProb m F = 1 := by simp [coinProb_eq_pr, h]

theorem coinProb_or_le : (coinProb m fun r => F r ∨ G r) ≤ coinProb m F + coinProb m G := by
  simp only [coinProb_eq_pr]
  exact Law.pr_or_le ..

theorem exists_not_of_coinProb_lt (h : coinProb m F < 1) : ∃ r, r.length = m ∧ ¬F r := by
  by_contra! all
  exact h.not_ge ((coinProb_eq_one fun _ => trivial).ge.trans (coinProb_mono fun r hr _ => all r hr))

/-- The union bound over all short strings. -/
theorem coinProb_exists_le {F : List Bool → List Bool → Prop} {ε : ℝ} (b : ℕ)
    (h : ∀ w, w.length ≤ b → coinProb m (F w) ≤ ε) :
    (coinProb m fun r => ∃ w, w.length ≤ b ∧ F w r) ≤ 2 ^ (b + 1) * ε := by
  suffices (coinProb m fun r => ∃ w, w.length ≤ b ∧ F w r) ≤ 2 ^ (b + 1) * ε - ε from
    this.trans (sub_le_self _ (coinProb_nonneg.trans (h [] b.zero_le)))
  induction b generalizing F with
  | zero =>
    refine (coinProb_mono (G := F []) fun r _ => by simp).trans ((h [] le_rfl).trans_eq (by ring))
  | succ b ih =>
    have step (c : Bool) := ih (F := fun w => F (c :: w)) fun w hw => h _ (Nat.succ_le_succ hw)
    refine le_trans (coinProb_mono ?_) ((coinProb_or_le.trans (add_le_add (h [] (Nat.zero_le _))
      (coinProb_or_le.trans (add_le_add (step false) (step true))))).trans_eq (by ring))
    rintro r - ⟨_ | ⟨_ | _, w⟩, short, holds⟩
    exacts [.inl holds, .inr (.inl ⟨w, Nat.le_of_succ_le_succ short, holds⟩),
      .inr (.inr ⟨w, Nat.le_of_succ_le_succ short, holds⟩)]

/-- The coins at distinct places are independent and fair. -/
theorem coinProb_select {ι : Type} [Finite ι] (place : ι → ℕ) (inj : Function.Injective place) (lt : ∀ i, place i < N)
    (F : (ι → Bool) → Prop) : (coinProb N fun r => F fun i => r.getD (place i) false) = (unif (ι → Bool)).pr F := by
  rw [coinProb_eq_pr, ← pr_unif_comp (law_restrict (Ω := Bool) (e := fun i => (⟨place i, lt i⟩ : Fin N))
    fun _ _ h => inj (Fin.mk.inj h)) F]
  simp [lt]

/-- The block number `i` of `m` coins. -/
def coinBlock (m i : ℕ) (r : List Bool) : List Bool := List.ofFn fun j : Fin m => r.getD (j + m * i) false

theorem coinProb_blocks {k : ℕ} (h : k * m ≤ N) (F : (Fin k → List Bool) → Prop) :
    (coinProb N fun r => F fun i => coinBlock m i r) =
      (Law.pi fun _ : Fin k => unif (Fin m → Bool)).pr fun x => F fun i => List.ofFn (x i) := by
  refine (coinProb_select (fun p : Fin k × Fin m => (finProdFinEquiv p).val)
    (Fin.val_injective.comp (Equiv.injective _)) (fun p => (Fin.isLt _).trans_le h)
    fun x => F fun i => List.ofFn fun j => x (i, j)).trans ?_
  rw [← unif_pi]
  exact pr_unif_equiv (Equiv.curry (Fin k) (Fin m) Bool) fun x => F fun i => List.ofFn (x i)

/-- At least `θ` of the first `k` blocks of `m` coins pass the test `F`. -/
def PassesOften (m k θ : ℕ) (F : List Bool → Prop) (r : List Bool) : Prop :=
  ∃ S : Finset (Fin k), θ ≤ S.card ∧ ∀ i ∈ S, F (coinBlock m i r)

theorem exists_card_le_iff {ι : Type} [Fintype ι] (θ : ℕ) (p : ι → Prop) [DecidablePred p] :
    (∃ S : Finset ι, θ ≤ S.card ∧ ∀ i ∈ S, p i) ↔ θ ≤ (Finset.univ.filter p).card :=
  ⟨fun ⟨S, le, h⟩ => le.trans (Finset.card_le_card fun i hi => by simpa using h i hi), fun h => ⟨_, h, by simp⟩⟩

theorem coinProb_passesOften {d j t : ℕ} (hd : 0 < d) (h : 2 * d ^ 2 * t * m ≤ N) :
    ((j + 1) / d ≤ coinProb m F → 1 - 1 / 2 ^ t ≤ coinProb N (PassesOften m (2 * d ^ 2 * t) ((2 * j + 1) * d * t) F)) ∧
    (coinProb m F ≤ j / d → coinProb N (PassesOften m (2 * d ^ 2 * t) ((2 * j + 1) * d * t) F) ≤ 1 / 2 ^ t) := by
  classical
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have blocks : coinProb N (PassesOften m (2 * d ^ 2 * t) ((2 * j + 1) * d * t) F) = _ :=
    coinProb_blocks h fun x => ∃ S : Finset _, (2 * j + 1) * d * t ≤ S.card ∧ ∀ i ∈ S, F (x i)
  have card : ((Finset.univ : Finset (Fin (2 * d ^ 2 * t))).card : ℝ) = 2 * d ^ 2 * t := by simp
  have tail : Real.exp (-(2 * (2 * (d : ℝ) ^ 2 * t) * (1 / (2 * d)) ^ 2)) ≤ 1 / 2 ^ t := by
    rw [show 2 * (2 * (d : ℝ) ^ 2 * t) * (1 / (2 * d)) ^ 2 = t * 1 by field_simp, Real.exp_neg, Real.exp_nat_mul, ← one_div]
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    gcongr
  rw [blocks, coinProb_eq_pr]
  simp only [exists_card_le_iff]
  constructor <;> intro bound
  · have few := Law.hoeffding_count_lower (μ := fun _ : Fin (2 * d ^ 2 * t) => unif (Fin m → Bool)) (S := .univ)
      (E := fun _ r => F (List.ofFn r)) (ε := 1 / (2 * d)) (fun _ _ => bound) (by positivity)
    rw [card, show 2 * (d : ℝ) ^ 2 * t * ((j + 1) / d - 1 / (2 * d)) = ((2 * j + 1) * d * t : ℕ) by
      push_cast; field_simp; ring] at few
    rw [sub_le_comm, ← Law.pr_not]
    exact le_trans (Law.pr_mono _ fun x h => Nat.cast_le.2 (not_le.1 h).le) (few.trans tail)
  · have many := Law.hoeffding_count_upper (μ := fun _ : Fin (2 * d ^ 2 * t) => unif (Fin m → Bool)) (S := .univ)
      (E := fun _ r => F (List.ofFn r)) (ε := 1 / (2 * d)) (fun _ _ => bound) (by positivity)
    rw [card, show 2 * (d : ℝ) ^ 2 * t * (j / d + 1 / (2 * d)) = ((2 * j + 1) * d * t : ℕ) by
      push_cast; field_simp] at many
    exact le_trans (Law.pr_mono _ fun x h => Nat.cast_le.2 h) (many.trans tail)

end Coins

/-! ## Classes that can count passes -/

/-- The class can ask that at least `θ` of `k` instances be members. -/
class Thresholds (C : Set Lang) : Prop where
  atLeast {α : Type} {e : α → Tree} {k θ : α → ℕ} {r : ∀ a, Fin (k a) → Prop} : PTime e k → PTime e θ →
    PIn (ext e fun a => Fin (k a)) (fun x => r x.1 x.2) C →
    PIn e (fun a => ∃ S : Finset (Fin (k a)), θ a ≤ S.card ∧ ∀ i ∈ S, r a i) C

instance : Thresholds P where
  atLeast hk hθ h := by
    classical
    have := pIn_P.1 h
    simp only [exists_card_le_iff]
    exact pIn_P.2 (by ptime)

instance {C : Set Lang} [Robust C] : Thresholds (withWitness C) where
  atLeast {α e k θ r} hk hθ h := by
    have all := PIn.ballList (e := ext e fun a => Finset (Fin (k a))) (r := fun x i => r x.1 i) PTime.var.sorted
      (h.pull (fun x : Σ x : Σ a, Finset (Fin (k a)), Fin (k x.1) => ⟨x.1.1, x.2⟩) (ptree_ext.ext_map fun a => Fin (k a)))
    simp only [mem_sorted] at all
    exact (PIn.exists_bounded (e := e) (C := withWitness C) (q := fun a (S : Finset (Fin (k a))) => θ a ≤ S.card ∧ ∀ i ∈ S, r a i)
      (.guard (by ptime) all)).mono withWitness_withWitness.subset

instance : Thresholds NP := inferInstanceAs (Thresholds (withWitness P))

/-- **Amplification.** A test on `m` coins that passes with probability at least `(j + 1) / d` or at most `j / d` gives
one with error `2 ^ -t`, on any large enough number of coins. -/
theorem PIn.amplify {α : Type} {e : α → Tree} {C : Set Lang} [Thresholds C] {q : α → List Bool → Prop} {m d j t : α → ℕ}
    (hq : PIn (ext e fun _ => List Bool) (fun x => q x.1 x.2) C) (hm : PTime e m) (hd : PTime e d) (hj : PTime e j)
    (ht : PTime e t) (pos : ∀ a, 0 < d a) :
    ∃ q' : α → List Bool → Prop, PIn (ext e fun _ => List Bool) (fun x => q' x.1 x.2) C ∧
      ∀ a N, 2 * d a ^ 2 * t a * m a ≤ N →
        ((j a + 1) / d a ≤ coinProb (m a) (q a) → 1 - 1 / 2 ^ t a ≤ coinProb N (q' a)) ∧
        (coinProb (m a) (q a) ≤ j a / d a → coinProb N (q' a) ≤ 1 / 2 ^ t a) := by
  refine ⟨fun a => PassesOften (m a) (2 * d a ^ 2 * t a) ((2 * j a + 1) * d a * t a) (q a), ?_,
    fun a N le => coinProb_passesOften (pos a) le⟩
  have block : PTime (ext (ext e fun _ => List Bool) fun x => Fin (2 * d x.1 ^ 2 * t x.1))
    fun x => coinBlock (m x.1.1) x.2 x.1.2 := by unfold coinBlock; ptime
  exact Thresholds.atLeast (r := fun (x : Σ _ : α, List Bool) i => q x.1 (coinBlock (m x.1) i x.2)) (by ptime) (by ptime)
    (hq.pull (fun x : Σ x : Σ _ : α, List Bool, Fin (2 * d x.1 ^ 2 * t x.1) => ⟨x.1.1, coinBlock (m x.1.1) x.2 x.1.2⟩)
      (PTree.self.fst.fst.node block))

end Complexity
