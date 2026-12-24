import NearLinearGoldreich.Parities.AnyNoise
import NearLinearGoldreich.Parities.Components
import NearLinearGoldreich.Parities.Useful

/-! # One attempt to find the key (Steps 4 to 6 of Lemma 7.1)

A batch of the given samples becomes one of the ν components, and we make the others ourselves, without noise. With
constant probability, one of many such trials with the same batch gives a predictor that is good enough for the vote. -/
open scoped Classical

set_option synthInstance.maxSize 2048
noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke
open Pke.F2 (sign)

variable {v k r ν h τ : ℕ} {I J N N' : Type} [Fintype I] [Fintype J] [Finite N] [Nonempty N] [Finite N'] [Nonempty N']

/-- A list of tuples and a key. -/
abbrev Component (I : Type) (v k : ℕ) : Type := (I → Tuple v k) × Secret v
/-- A predictor reads the tuples of all components, the outputs, and a fresh tuple for each component. -/
abbrev Predictor (I : Type) (v k ν : ℕ) : Type := (I → Fin ν → Tuple v k) × (I → F2) × (Fin ν → Tuple v k) → F2

/-- The error of A at a, on the instance with the tuples W, the keys x and the noise n. -/
def error (A : Predictor I v k ν) (W : I → Fin ν → Tuple v k) (x : Fin ν → Secret v) (n : I → F2) (a : Fin ν → Tuple v k) : F2 :=
  A (W, fun α => total x (W α) + n α, a) + total x a

/-- The paper's G: it is 1 if A is right at a, and -1 if not. -/
def gain (A : Predictor I v k ν) (Z : Fin ν → Component I v k) (n : I → F2) (a : Fin ν → Tuple v k) : ℝ :=
  sign (error A (fun α i => (Z i).1 α) (fun i => (Z i).2) n a)

/-- What can be computed of the error when component i is a batch of samples, whose key is shifted by t. -/
def guess (A : Predictor I v k ν) (t : Secret v) (Z : Fin ν → Component I v k) (n : I → F2) (i : Fin ν)
    (batch : I → Tuple v k × F2) : (Fin ν → Tuple v k) → F2 :=
  error A (fun α => update (fun j => (Z j).1 α) i (batch α).1) (update (fun j => (Z j).2) i t) fun α => (batch α).2 + n α

/-- All that is missing is the parity of the unknown key. -/
theorem gain_eq_guess (A : Predictor I v k ν) (t x : Secret v) (Z : Fin ν → Component I v k) (e n : I → F2) (i : Fin ν)
    (W : I → Tuple v k) (a : Fin ν → Tuple v k) : gain A (update Z i (W, t + x)) (fun α => e α + n α) a =
      sign (xorAt x (a i)) * sign (guess A t Z n i (fun α => (W α, xorAt x (W α) + e α)) a) := by
  have tuples (α : I) : (fun j => (update Z i (W, t + x) j).1 α) = update (fun j => (Z j).1 α) i (W α) :=
    funext (apply_update (fun _ (z : Component I v k) => z.1 α) Z i _)
  have keys (a : Fin ν → Tuple v k) :
      total (fun j => (update Z i (W, t + x) j).2) a = total (update (fun j => (Z j).2) i t) a + xorAt x (a i) := by
    rw [total, total, show xorAt x (a i) = ∑ j, if j = i then xorAt x (a j) else 0 by simp, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by by_cases same : j = i <;> simp [same, xorAt_add]
  rw [mul_comm, ← F2.sign_add]
  rw [gain, funext tuples]
  simp only [guess, error, keys, update_self, add_assoc]

/-- For half of all noise strings there is a place i with the following property. One component in 256, put in this place,
makes i useful with probability 256^-h over the other components and the further noise. -/
theorem exists_place {e : N → F2} {f : N' → F2} (strong : |bias f| ≤ 1 / 4) (h0 : 0 < h) {A : Predictor I v k (2 * h)}
    (works : 2 / 4 ^ h ≤ |correlation total (law fun (c : (I → N) × (I → N')) α => e (c.1 α) + f (c.2 α)) A|) :
    1 / 2 ≤ (unif (I → N)).pr fun c => ∃ i, 1 / 256 ≤ (unif (Component I v k)).pr fun z =>
      1 / 256 ^ h ≤ (unif ((Fin (2 * h) → Component I v k) × (I → N'))).pr fun w =>
        Useful (gain A (update w.1 i z) fun α => e (c α) + f (w.2 α)) i := by
  classical
  let Good (n : I → F2) (Z : Fin (2 * h) → Component I v k) : Prop := ∃ U : Finset (Fin (2 * h)), h ≤ #U ∧ ∀ i ∈ U, Useful (gain A Z n) i
  have pos : (0 : ℝ) < 1 / 4 ^ h := by positivity
  have abs_le_ex {α : Type} (μ : Law α) {φ ψ : α → ℝ} (le : ∀ a, |φ a| ≤ 1 / 4 ^ h + ψ a) : |μ.ex φ| ≤ 1 / 4 ^ h + μ.ex ψ := by
    have := μ.abs_ex_sub_le (φ := φ) (ψ := fun _ => 0) fun a => (sub_zero (φ a)).symm ▸ le a
    rwa [Law.ex_const, sub_zero, Law.ex_add, Law.ex_const] at this
  -- Many instances are good.
  have often := works.trans (abs_le_ex _ (ψ := fun n => (unif _).pr (Good n)) fun n => by
    let regroup : (Fin (2 * h) → Component I v k) × (Fin (2 * h) → Tuple v k) ≃
        (Fin (2 * h) → Secret v) × (I → Fin (2 * h) → Tuple v k) × (Fin (2 * h) → Tuple v k) :=
      ⟨fun p => (fun i => (p.1 i).2, fun α i => (p.1 i).1 α, p.2), fun ω => (fun i => (fun α => ω.2.1 α i, ω.1 i), ω.2.2),
        fun _ => rfl, fun _ => rfl⟩
    rw [← ex_of_law (law_bijective regroup.bijective), ex_unif_pair, Law.pr_eq]
    refine abs_le_ex _ fun Z => ?_
    show |(unif _).ex (gain A Z n)| ≤ _
    have bounded (a) : |gain A Z n a| ≤ 1 := (F2.abs_sign _).le
    split_ifs with good
    · linarith [abs_ex_le (unif _) bounded]
    · linarith [not_le.1 (_root_.mt (many_useful bounded) good)])
  -- So they are for half of the noise strings,
  refine (most_noise_will_do (ν := fun _ => e) strong (good := fun n => (unif _).pr (Good n)) (fun _ => Law.pr_nonneg _ _)
    (fun _ => Law.pr_le_one _ _) pos (le_of_add_le_add_left (a := 1 / 4 ^ h) ((le_of_eq (by ring)).trans often))).trans
    (Law.pr_mono _ fun c typical => ?_)
  -- and then some place is good for many components.
  by_contra none
  have rare := pr_many_le (h := h) (θ := 1 / 256 ^ h)
    (fun i (w : _ × (I → N')) => Useful (gain A w.1 fun α => e (c α) + f (w.2 α)) i) (by positivity)
    fun i => (not_le.1 fun place => none ⟨i, place⟩).le
  rw [← law_id, law_prod', Law.pr_bind] at rare
  have absurd := typical.trans rare
  have four : (4 : ℝ) ≤ 4 ^ h := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) (show 1 ≤ h from h0)
  have less : ((2 * h : ℕ) : ℝ) < 2 ^ (2 * h) := by exact_mod_cast Nat.lt_two_pow_self
  have square : (2 : ℝ) ^ (2 * h) = 4 ^ h := by rw [pow_mul]; norm_num
  rw [square] at less absurd
  rw [show (256 : ℝ) ^ h = (4 ^ h) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at absurd
  generalize (4 : ℝ) ^ h = y at four less absurd
  generalize ((2 * h : ℕ) : ℝ) = n at less absurd
  have y0 : 0 < y := by linarith
  have := mul_le_mul_of_nonneg_right absurd (pow_pos y0 4).le
  rw [show (1 / y) ^ 2 / 2 * y ^ 4 = y * y / 2 by field_simp, show (n * (1 / y ^ 4) + y / y ^ 4) * y ^ 4 = n + y by field_simp] at this
  linarith [mul_le_mul_of_nonneg_left four y0.le]

/-- A candidate for the key. The samples with indices in I are the batch, and those in J vote. The list has one candidate
for each place i, each choice a₀ of tuples for the earlier places, and each choice of j₀ and the flip in the vote. -/
def candidate (A : Predictor I v (r + 1) ν) (t : Secret v) (Z : Fin ν → Component I v (r + 1)) (n : I → F2)
    (s : I ⊕ J → Tuple v (r + 1) × F2) : Fin ν × (Fin ν → Tuple v (r + 1)) × V v × F2 → Secret v
  | (i, a₀, j₀, flip) =>
    vote (fun a a' => guess A t Z n i (fun α => s (.inl α)) (splice (i + 1) (update a₀ i a) a')) (fun j => s (.inr j)) j₀ flip

/-- With 256^h trials, some candidate is the key with probability 2^-11. -/
theorem attempt_succeeds {e : N → F2} {f : N' → F2} {Q : ℕ} (noise : 1 ≤ bias e * Q) (strong : |bias f| ≤ 1 / 4) (h0 : 0 < h)
    (many : 128 * (v + 1) * Q ^ 2 * 2 ^ v ≤ Fintype.card J) {A : Predictor I v (r + 1) (2 * h)}
    (works : 2 / 4 ^ h ≤ |correlation total (law fun (c : (I → N) × (I → N')) α => e (c.1 α) + f (c.2 α)) A|) (x : Secret v) :
    1 / 2 * (1 / 256 * (1 / 2 * (1 / 2))) ≤
      (unif ((Secret v × (Fin (256 ^ h) → (Fin (2 * h) → Component I v (r + 1)) × (I → N'))) × (I ⊕ J → Tuple v (r + 1) × N))).pr
      fun w => ∃ l : _ × _, candidate A w.1.1 (w.1.2 l.1).1 (fun α => f ((w.1.2 l.1).2 α)) (fun i => sample e x (w.2 i)) l.2 = x := by
  let Trials := Fin (256 ^ h) → (Fin (2 * h) → Component I v (r + 1)) × (I → N')
  let stages : (I → N) × Component I v (r + 1) × Trials × (J → Tuple v (r + 1) × N) ≃ (Secret v × Trials) × (I ⊕ J → Tuple v (r + 1) × N) :=
    ⟨fun p => ((p.2.1.2 - x, p.2.2.1), Sum.elim (fun α => (p.2.1.1 α, p.1 α)) p.2.2.2),
      fun w => (fun α => (w.2 (.inl α)).2, (fun α => (w.2 (.inl α)).1, w.1.1 + x), w.1.2, fun j => w.2 (.inr j)),
      fun p => Prod.ext rfl (Prod.ext (Prod.ext rfl (sub_add_cancel ..)) rfl),
      fun w => Prod.ext (Prod.ext (add_sub_cancel_right ..) rfl) (funext fun i => by cases i <;> rfl)⟩
  rw [← pr_of_law (law_bijective stages.bijective)]
  -- The noise of the batch is favorable, its component fits some place, some trial makes that place useful,
  refine mul_le_pr (by norm_num) (exists_place strong h0 works) fun c ⟨i, place⟩ => ?_
  refine mul_le_pr (by norm_num) place fun ⟨W, t⟩ fits => ?_
  refine mul_le_pr (by norm_num) (le_trans (by norm_num) (some_trial (I := Fin (256 ^ h)) (k := 1) fits (by simp)))
    fun trials ⟨n, a₀, μ, pos, bounded, correlated⟩ => ?_
  -- and the vote is right.
  let G (a : Tuple v (r + 1)) (a' : Fin (2 * h) → Tuple v (r + 1)) : F2 := guess A (t - x) (trials n).1 (fun α => f ((trials n).2 α)) i
    (fun α => (W α, xorAt x (W α) + e (c α))) (splice (i + 1) (update a₀ i a) a')
  have mean (a : Tuple v (r + 1)) :
      partialMean (gain A (update (trials n).1 i (W, t)) fun α => e (c α) + f ((trials n).2 α)) (i + 1) (update a₀ i a) =
        ((unif _).ex fun a' => sign (G a a')) * sign (xorAt x a) := by
    rw [mul_comm _ (sign _), ← Law.ex_const_mul]
    refine ex_congr _ fun a' => ?_
    have := gain_eq_guess A (t - x) x (trials n).1 (fun α => e (c α)) (fun α => f ((trials n).2 α)) i W (splice (i + 1) (update a₀ i a) a')
    rwa [sub_add_cancel, show splice (i + 1) (update a₀ i a) a' i = a by simp [splice]] at this
  simp only [mean, abs_mul, F2.abs_sign, mul_one] at bounded correlated
  exact (vote_finds_key noise many (guess := G) (fun _ => rfl) pos bounded correlated).trans
    (Law.pr_mono _ fun ω ⟨j₀, flip, found⟩ => ⟨(n, i, a₀, j₀, flip), found⟩)

theorem small_candidate {A : Predictor I v (r + 1) ν} (hA : Small τ 20 A) (batch : Fintype.card I ≤ 2 ^ τ)
    (votes : Fintype.card (J × (Fin ν → Tuple v (r + 1)) × F2) ≤ 2 ^ τ) (tuples : ν * ((r + 1) * v) ≤ τ) (tuple : (r + 1) * v + 2 ≤ τ)
    (t Z n l) : Small τ 50 fun s : I ⊕ J → _ => candidate A t Z n s l := by
  obtain ⟨i, a₀, j₀, flip⟩ := l
  have local' {γ : Type} [Bits γ] (q : I ⊕ J) (g : Tuple v (r + 1) × F2 → γ) (short : len γ ≤ τ) :
      Small τ 4 fun s : I ⊕ J → Tuple v (r + 1) × F2 => g (s q) :=
    (Small.proj (f := fun s : I ⊕ J → Tuple v (r + 1) × F2 => s q) (by fun_prop)).table g (by simp; omega) short
  have bit : len F2 ≤ τ := by simp; omega
  have all : len (Fin ν → Tuple v (r + 1)) ≤ τ := by simpa using tuples
  have key : Fintype.card (V v) ≤ 2 ^ τ := by
    simpa using Nat.pow_le_pow_right two_pos (show v ≤ τ by rw [add_one_mul] at tuple; omega)
  let x := update (fun j => (Z j).2) i t
  let W (α : I) (o : Tuple v (r + 1) × F2) := update (fun j => (Z j).1 α) i o.1
  refine (Small.pi key fun j => Small.most (a := 30) votes fun q => ?_).mono (by decide)
  let a (o : Tuple v (r + 1) × F2) := splice (i + 1) (update a₀ i (update o.1 0 j₀)) q.2.1
  have answer := hA.comp ((Small.pi batch fun α => local' (.inl α) (W α) all).pair
    ((Small.pi batch fun α => local' (.inl α) (fun o => total x (W α o) + (o.2 + n α)) bit).pair (local' (.inr q.1) a all)))
  exact ((answer.pair (Small.proj (f := fun s => s (.inr q.1)) (by fun_prop))).table
    (fun p => if p.2.1 0 = j then p.1 + total x (a p.2) + (p.2.2 + flip) else q.2.2) (by simp; omega) bit).mono (by decide)

end NearLinearGoldreich.Recovery
