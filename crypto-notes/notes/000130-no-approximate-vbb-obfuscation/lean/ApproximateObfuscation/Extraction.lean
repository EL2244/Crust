import ApproximateObfuscation.Extraction.Extractor
import Shared.Cryptography.OneWay.Losses

/-!
# Extracting the key (Section 4)

A circuit with a low error rate offers seven services that are accurate on uniform arguments (`Calls`). Because nonces are
asked for in shares, they are fresh whatever went wrong before (`Nonces`). Hence voting works at each gate (`Voting`), and so
it works along a computation of any length (`Lists`). Here we go from the last lists to the key, and choose the numbers.

Nothing in this section is pseudorandom. We use only that the `πᵢ` are permutations.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- The error that we allow each service is `ε = 1 / precision n`. -/
def precision (n : ℕ) : ℕ := 200000 * (n + 1)

/-- The length of the lists for a circuit with `s` gates. It is logarithmic in the number of lists, and `ε` does not depend on
`s` at all. -/
def listLength (n s : ℕ) : ℕ := precision n * precision n * Nat.clog 2 (100 * ((s + 1 + n + 1) * (n + (2 + s))))

section
variable {n : ℕ} {K J : Type} [AddCommGroup K] [Fintype J] {C : Services n K} {s : Secrets n} {k : K} {ε β : ℝ}

/-- With such lists, it is unlikely that any one of them is worse than it should be. -/
theorem lists_long_enough {gates : ℕ} (long : listLength n gates ≤ Fintype.card J) :
    ((gates + 1 + n : ℕ) + 1) * (Fintype.card (Wire n gates) * Real.exp (-(2 * Fintype.card J * (1 / precision n) ^ 2))) ≤
      (1 / 100 : ℝ) := by
  have pos : (0 : ℝ) < precision n := by unfold precision; positivity
  have few := Nat.le_pow_clog one_lt_two (100 * ((gates + 1 + n + 1) * (n + (2 + gates))))
  rw [show Fintype.card (Wire n gates) = n + (2 + gates) by simp, ← mul_assoc]
  unfold listLength at long
  generalize Nat.clog 2 _ = l at few long
  refine (mul_le_mul_of_nonneg_left (exp_neg_le_one_div_two_pow (k := l) ?_) (by positivity)).trans ?_
  · rw [one_div_pow, mul_one_div, le_div_iff₀' (by positivity), sq]
    exact_mod_cast long.trans (by omega)
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast few

/-- Ciphertexts with fresh nonces that encrypt `π₅ (π₄ σ)` unlock the key. -/
theorem Services.pr_unmask_ne_le (σ : Str n) {source : Fin n → Law (Ciphertext n)}
    (h : ∀ i, s.Carries ε β (source i) (s.π₅ (s.π₄ σ) i)) :
    (Law.pi source).pr (C.unmask σ · ≠ k) ≤
      ((unif (Fin n → Str n)).pr fun r => C.key (r, σ) + C.mask (s.matching (r, σ)) ≠ k) + n * (3 * ε + β) := by
  have fresh := (Close.pi fun i => (h i).fresh).pr_le fun r => C.key (r, σ) + C.mask (s.matching (r, σ)) ≠ k
  rw [Law.pi_map, ← unif_pi, Law.pr_map] at fresh
  have right := (Law.pi source).pr_exists_le_card_mul_const fun i => (Law.pr_pi_apply source i _).trans_le (h i).right
  refine ((Law.pr_le_add _ fun c wrong => ?_).trans (add_le_add fresh right)).trans_eq (by simp; ring)
  by_contra! fine
  refine wrong (Eq.trans ?_ fine.1)
  have masked : (fun i => s.H (c i).1) + s.π₅ (s.π₄ σ) = fun i => (c i).2 := funext fun i => by
    rw [Pi.add_apply, ← fine.2 i, Secrets.decrypt, ← add_assoc, LinearBits.add_add_cancel_middle]
  rw [unmask, Secrets.matching, masked]

/-- The extractor succeeds with accurate services, however large the circuit for `Perm` is. -/
theorem Services.Accurate.pr_extract_ne_le [Nonempty J] (h : C.Accurate s k (1 / precision n)) {gates : ℕ}
    {D : Gates (Fin n) (Fin n) gates} (hD : D.run = C.perm) (long : listLength n gates ≤ Fintype.card J) :
    (C.extract J D).pr (· ≠ k) ≤ 7 / 100 := by
  have long := lists_long_enough long
  have unit : (n + 1) * (1 / precision n : ℝ) = 1 / 200000 := by unfold precision; push_cast; field_simp
  generalize (1 / precision n : ℝ) = ε at h long unit
  have hε := h.nonneg
  have hnε : 0 ≤ n * ε := by positivity
  -- The index `σ` is unlucky if the circuit computes `Perm` wrongly on the hidden string, or often loads one of its bits wrongly.
  let Unlucky (σ : Str n) : Prop := C.perm (s.π₄ σ) ≠ s.π₅ (s.π₄ σ) ∨
    ∃ i, 3 * ε + 1 / 48 < ((loadInstruction (σ, i)).bind C.eval).pr (s.decrypt · ≠ bitAt (s.π₄ σ) i)
  have unlucky : (unif (Str n)).pr Unlucky ≤ ε + 96 * (2 * n + 1) * ε := by
    have positions : Nat.card (Position n) ≤ 2 * n + 1 := by
      classical simpa [card_idx] using two_pow_clog_le n
    refine (Law.pr_or_le ..).trans (add_le_add ((pr_unif_equiv s.π₄ _).trans_le h.perm) (h.pr_load_le.trans ?_))
    gcongr
    exact_mod_cast positions
  -- For any other index, the last lists carry `π₅ (π₄ σ)` with an error well below `1 / n`.
  let keyError (σ : Str n) := (unif (Fin n → Str n)).pr fun r => C.key (r, σ) + C.mask (s.matching (r, σ)) ≠ k
  let lists (σ : Str n) := C.compute J (.ofGates D) (fun w => loadInstruction (σ, w.position)) (gates + 1 + n)
  let failure (σ : Str n) := (lists σ).ex fun B => (Law.pi fun i => C.draw (B (D.out i))).pr (C.unmask σ · ≠ k)
  have lucky (σ) (hσ : ¬Unlucky σ) : failure σ - keyError σ ≤ 6 / 100 := by
    simp only [Unlucky, not_or, not_not, not_exists, not_lt] at hσ
    have spoiled := (h.pr_spoiled_le (J := J) (by linarith) (.ofGates D) (fun w => hσ.2 w.position) _).trans long
    have decayed : n * (1 / 48 / 4 ^ (gates + 1 + n) : ℝ) ≤ 1 / 48 := by
      rw [mul_div_left_comm]
      refine mul_le_of_le_one_right (by norm_num) (div_le_one_of_le₀ ?_ (by positivity))
      exact_mod_cast (Nat.le_add_left ..).trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    have bound : failure σ ≤ keyError σ + n * (3 * ε + (2760 * ε + 1 / 48 / 4 ^ (gates + 1 + n))) + 1 / 100 := by
      refine (Law.ex_le_add_pr _ (add_nonneg (Law.pr_nonneg _ _) (by positivity)) (fun _ => Law.pr_le_one _ _)
        fun B fine => pr_unmask_ne_le σ fun i => ?_).trans (add_le_add le_rfl spoiled)
      have carries := h.carries fine (D.out i)
      rw [Network.iterate_ofGates D _ (by omega)] at carries
      simpa only [Wire.position, Sum.elim_inl, bitAt_bits, hD, hσ.1] using carries
    linarith
  have total := (unif (Str n)).ex_le_add_pr (by norm_num)
    (fun σ => (sub_le_self _ (Law.pr_nonneg _ _)).trans (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)) lucky
  have key : (unif (Str n)).ex keyError ≤ ε :=
    (Law.pr_prod' _ _ fun p => C.key p + C.mask (s.matching p) ≠ k).ge.trans (by rw [unif_prod_unif]; exact h.key)
  rw [Law.ex_sub] at total
  change (unif (Str n)).ex failure ≤ _
  linarith

end

/-- **Proposition 3.2.** Anyone who can compute `g` in polynomial time, as the holder of a circuit can, also finds every key
with respect to which `g` has a low error rate. The code of `g` is read in one place only: to write down a circuit for its
service `Perm`. -/
theorem exists_extractor {α : Type} {e : α → Tree} {n : α → ℕ} {K : α → Type} [∀ a, Coded (K a)] [∀ a, AddCommGroup (K a)]
    (g : ∀ a, Query (n a) → Answer (n a) (K a)) (hn : PTime e n) (hK : PAdd e K)
    (hg : PTime (ext e fun a => Query (n a)) fun p => g p.1 p.2) :
    ∃ Ext : ∀ a, Law (K a), PSample e Ext ∧
      ∀ a (s : Secrets (n a)) k, s.errorRate k (g a) ≤ 1 / (2000 * precision (n a)) → 9 / 10 ≤ (Ext a).pr (· = k) := by
  have services : Services.Computed (ext e fun a => Arguments (n a)) fun p => .ofFunction (g p.1) p.2 := by
    constructor <;> (try dsimp only [Services.ofFunction]) <;> ptime
  obtain ⟨D, hD, computes⟩ := PTime.exists_netlist (e := ext e fun a => Arguments (n a))
    (f := fun p => (Services.ofFunction (g p.1) p.2).perm) (by dsimp only [Services.ofFunction]; ptime)
  have length : PTime (ext e fun a => Arguments (n a)) fun p => listLength (n p.1) (D p).1 := by
    unfold listLength precision
    ptime
  have fast := services.extract (J := fun p => Str (Nat.clog 2 (listLength (n p.1) (D p).1))) (by ptime)
    (.words (by ptime) (by ptime)) (by ptime) hD.sigmaSnd
  refine ⟨fun a => (unif (Arguments (n a))).bind fun pad =>
    (Services.ofFunction (g a) pad).extract (Str (Nat.clog 2 (listLength (n a) (D ⟨a, pad⟩).1))) (D ⟨a, pad⟩).2,
    .bind (by ptime) fast, fun a s k low => ?_⟩
  have pos : (0 : ℝ) < precision (n a) := by unfold precision; positivity
  have padding : 48 * s.errorRate k (g a) / (1 / precision (n a)) ≤ 48 / 2000 := by
    grw [low]
    exact le_of_eq (by field_simp)
  rw [← sub_le_sub_iff_left 1, ← Law.pr_not]
  refine (Law.ex_le_add_pr _ (c := 7 / 100) (by norm_num) (fun _ => Law.pr_le_one _ _) fun pad accurate => ?_).trans
    ((add_le_add le_rfl ((pr_not_accurate_le s k (g a) (one_div_pos.2 pos)).trans padding)).trans (by norm_num))
  exact (not_not.1 accurate).pr_extract_ne_le (computes ⟨a, pad⟩) ((Nat.le_pow_clog one_lt_two _).trans_eq (by simp))

end ApproximateObfuscation
