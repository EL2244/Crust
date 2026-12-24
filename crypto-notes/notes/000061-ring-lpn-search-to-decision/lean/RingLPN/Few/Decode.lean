import RingLPN.Detector.Symmetry
import RingLPN.Programs.Arithmetic
import RingLPN.Ring.Erasures

/-!
# Recovering the secret from error-free positions (Step 2 of Theorem 7.1)

Four groups of samples take turns at being the first group, in which error-free positions are found. The equations at these
positions, with the guessed parity of the secret, have the secret as their only solution (Lemma 7.4).
-/

noncomputable section
namespace RingLPN.Few
open Complexity Finset

section
variable {n ℓ d : ℕ} [NeZero n]

/-- The equations of four samples at the positions `found`, and one equation that gives the secret the parity `σ`. -/
def equations (σ : F2) (S : Samples n 4) (found : Fin 4 → Finset (ZMod n)) (x : Option (Fin 4 × ZMod n)) : Equation n :=
  x.elim (Φ, 0, σ) fun x => if x.2 ∈ found x.1 then ((S x.1).1, x.2, (S x.1).2.coeff x.2) else (0, 0, 0)

theorem holds_equations_iff (σ : F2) (S : Samples n 4) (found : Fin 4 → Finset (ZMod n)) (s : R n) :
    (∀ x, (equations σ S found x).Holds s) ↔ s.parity = σ ∧ ∀ τ, ∀ j ∈ found τ, ((S τ).1 * s).coeff j = (S τ).2.coeff j := by
  rw [Option.forall, Prod.forall]
  refine and_congr (by simp [equations, Equation.Holds, mul_comm Φ, R.mul_Φ]) (forall₂_congr fun τ j => ?_)
  by_cases h : j ∈ found τ <;> simp [equations, Equation.Holds, h]

/-- If the positions that were found are error-free, and some of them determine the secret, elimination finds it. -/
theorem solve_equations {a e : Fin 4 → R n} {G found : Fin 4 → Finset (ZMod n)} (s : R n)
    (good : ∀ τ, G τ ⊆ found τ ∧ ∀ j ∈ found τ, (e τ).coeff j = 0)
    (determine : ¬ ∃ x : R n, x ≠ 0 ∧ x.parity = 0 ∧ ∀ τ, ∀ j ∈ G τ, (a τ * x).coeff j = 0) :
    solve (equations s.parity (samplesOf a s e) found) = s := by
  obtain ⟨parity, holds⟩ := (holds_equations_iff s.parity (samplesOf a s e) found _).1
    (holds_solve ((holds_equations_iff _ _ _ s).2 ⟨rfl, fun τ j hj => by simp [samplesOf, (good τ).2 j hj]⟩))
  refine CharTwo.add_eq_zero.1 (by_contra fun ne =>
    determine ⟨_, ne, by rw [R.parity_add, parity, CharTwo.add_self_eq_zero], fun τ j hj => ?_⟩)
  have mem := (good τ).1 hj
  rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, show (a τ * _).coeff j = _ from holds τ j mem]
  simp [samplesOf, (good τ).2 j mem, CharTwo.add_self_eq_zero]

/-- Use `find` on sample `i` of the four groups `turn τ`, and solve the equations that it selects. -/
def decode (find : (Fin (d + 1) → Samples n ℓ) → Law (Finset (ZMod n))) (turn : Fin 4 → Fin (d + 1)) (i : Fin ℓ) (σ : F2)
    (S : Fin (d + 1) → Samples n ℓ) : Law (R n) :=
  (Law.pi fun τ => find fun t => S (Equiv.swap 0 (turn τ) t)).map fun found =>
    solve (equations σ (fun τ => S (turn τ) i) found)

theorem iid_samples (ψ : Law (R n)) (s : R n) : (samples ℓ ψ s).iid (Fin d) =
    ((ψ.iid (Fin ℓ)).iid (Fin d)).bind fun e => law fun (a : Fin d → Fin ℓ → R n) t => samplesOf (a t) s (e t) := by
  rw [samples, iid_sample]
  exact (Law.pi_bind _ _).trans (Law.bind_congr _ fun e => (law_pi_eq_pi fun t a => samplesOf a s (e t)).symm)

end

variable {n : Nat.Primes} {ℓ d : ℕ}

/-- Lemma 7.4 together with Markov's inequality: the bound grows with the number of erased positions. -/
theorem pr_undetermined_le (odd : 2 < n.val) (G : Fin 4 → Finset (ZMod n)) :
    ((unif (Fin 4 → R n)).pr fun a => ∃ x : R n, x ≠ 0 ∧ x.parity = 0 ∧ ∀ τ, ∀ j ∈ G τ, (a τ * x).coeff j = 0) ≤
      2 / n.val + (∑ τ, (#(univ.filter (· ∉ G τ)) : ℝ)) / n.val := by
  have pos : (0 : ℝ) < n.val := cast_pos
  have total : ∑ τ, #(G τ) + ∑ τ, #(univ.filter (· ∉ G τ)) = 4 * n.val := by
    have each (τ : Fin 4) : #(G τ) + #(univ.filter (· ∉ G τ)) = n.val := by
      simpa using card_filter_add_card_filter_not (s := univ) (· ∈ G τ)
    simp [← sum_add_distrib, each]
  rcases le_total (3 * n.val) (∑ τ, #(G τ)) with large | small
  · exact (pr_erasures_le n odd G large).trans
      (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) pos.le))
  · exact (Law.pr_le_one _ _).trans
      (le_add_of_nonneg_of_le (by positivity) ((one_le_div pos).2 (by exact_mod_cast (by omega))))

/-- If `find` has the properties of Lemma 7.3, the secret is recovered with probability at least `4 / 5`. -/
theorem le_pr_decode {find : (Fin (d + 1) → Samples n ℓ) → Law (Finset (ZMod n))} {turn : Fin 4 → Fin (d + 1)} {i : Fin ℓ}
    {μ : ℝ} {s : R n} {G : (Fin (d + 1) → Errors n ℓ) → Finset (ZMod n)} (large : 100 ≤ n.val)
    (distinct : Function.Injective turn) (most : ∀ j, (((errors n ℓ μ).iid (Fin (d + 1))).pr fun e => j ∉ G e) ≤ 1 / 30)
    (finds : (((errors n ℓ μ).iid (Fin (d + 1))).ex fun e => (unif (Fin (d + 1) → Fin ℓ → R n)).ex fun a =>
      (find fun t => samplesOf (a t) s (e t)).pr fun found => ¬(G e ⊆ found ∧ ∀ j ∈ found, (e 0 i).coeff j = 0)) ≤ 1 / 100) :
    4 / 5 ≤ (((samples ℓ (poisson n μ) s).iid (Fin (d + 1))).bind (decode find turn i s.parity)).pr (· = s) := by
  classical
  have pos : (0 : ℝ) < n.val := cast_pos
  set E := (errors n ℓ μ).iid (Fin (d + 1))
  set A := unif (Fin (d + 1) → Fin ℓ → R n) with hA
  let swapped (τ : Fin 4) (x : Fin (d + 1) → Fin ℓ → R n) (t : Fin (d + 1)) := x (Equiv.swap 0 (turn τ) t)
  have symmetric (ρ : Law (Fin ℓ → R n)) (τ : Fin 4) (g : (Fin (d + 1) → Fin ℓ → R n) → ℝ) :
      ((ρ.iid (Fin (d + 1))).ex fun x => g (swapped τ x)) = (ρ.iid (Fin (d + 1))).ex g :=
    congrArg (·.ex g) (Law.pi_map_comp (fun _ => ρ) (Equiv.swap 0 (turn τ)).injective)
  -- Decoding fails only if some search for positions misses, or if the sure positions do not determine the secret.
  let misses (e a : Fin (d + 1) → Fin ℓ → R n) : ℝ :=
    (find fun t => samplesOf (a t) s (e t)).pr fun found => ¬(G e ⊆ found ∧ ∀ j ∈ found, (e 0 i).coeff j = 0)
  let Undetermined (e a : Fin (d + 1) → Fin ℓ → R n) : Prop :=
    ∃ x : R n, x ≠ 0 ∧ x.parity = 0 ∧ ∀ τ, ∀ j ∈ G (swapped τ e), (a (turn τ) i * x).coeff j = 0
  have fails (e a : Fin (d + 1) → Fin ℓ → R n) :
      (decode find turn i s.parity fun t => samplesOf (a t) s (e t)).pr (¬ · = s) ≤
        ∑ τ, misses (swapped τ e) (swapped τ a) + if Undetermined e a then 1 else 0 := by
    split_ifs with determine
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => Law.pr_nonneg _ _))
    rw [add_zero, decode, Law.pr_map]
    refine le_trans (Law.pr_mono _ fun found wrong => ?_) ((Law.pr_exists_le _ _).trans_eq (sum_congr rfl fun τ _ =>
      Law.pr_pi_apply (fun τ => find fun t => samplesOf (swapped τ a t) s (swapped τ e t)) τ _))
    exact not_forall.1 fun good =>
      wrong (solve_equations (e := fun τ => e (turn τ) i) s (by simpa [swapped] using good) determine)
  have missing (τ : Fin 4) : (E.ex fun e => A.ex fun a => misses (swapped τ e) (swapped τ a)) ≤ 1 / 100 := by
    refine le_of_eq_of_le (Eq.trans (E.ex_congr fun e => ?_) (symmetric _ τ fun e => A.ex (misses e))) finds
    rw [hA, unif_fun, symmetric]
  have undetermined (e : Fin (d + 1) → Errors n ℓ) :
      A.pr (Undetermined e) ≤ 2 / n.val + (∑ τ, (#(univ.filter (· ∉ G (swapped τ e))) : ℝ)) / n.val := by
    have uniform : (law fun (a : Fin (d + 1) → Fin ℓ → R n) τ => a (turn τ) i) = unif (Fin 4 → R n) :=
      law_of_surjective (AddMonoidHom.mk' _ fun _ _ => rfl) fun b =>
        ⟨fun t _ => b (Function.invFun turn t), funext fun τ => congrArg b (Function.leftInverse_invFun distinct τ)⟩
    exact (pr_unif_comp uniform _).trans_le (pr_undetermined_le (by omega) fun τ => G (swapped τ e))
  have erased (τ : Fin 4) : (E.ex fun e => (#(univ.filter (· ∉ G (swapped τ e))) : ℝ)) ≤ n.val * (1 / 30) := by
    rw [symmetric _ τ fun e => (#(univ.filter (· ∉ G e)) : ℝ), Law.ex_card_filter]
    exact (sum_le_sum fun j _ => most j).trans (by simp)
  have total := calc
    (((samples ℓ (poisson n μ) s).iid (Fin (d + 1))).bind (decode find turn i s.parity)).pr (¬ · = s)
      ≤ E.ex fun e => A.ex fun a => ∑ τ, misses (swapped τ e) (swapped τ a) + if Undetermined e a then 1 else 0 := by
        rw [iid_samples]
        exact E.ex_mono fun e => A.ex_mono (fails e)
    _ ≤ ∑ _τ : Fin 4, 1 / 100 + E.ex fun e => 2 / n.val + (∑ τ, (#(univ.filter (· ∉ G (swapped τ e))) : ℝ)) / n.val := by
        conv_lhs => simp only [Law.ex_add, Law.ex_sum]
        exact add_le_add (sum_le_sum fun τ _ => missing τ)
          (E.ex_mono fun e => (A.pr_eq _).ge.trans (undetermined e))
    _ ≤ ∑ _τ : Fin 4, 1 / 100 + (2 / 100 + 4 / 30) := by
        rw [Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sum]
        refine add_le_add le_rfl (add_le_add (by gcongr; exact_mod_cast large) ((div_le_iff₀ pos).2 ?_))
        exact (sum_le_sum fun τ _ => erased τ).trans_eq (by simp; ring)
  rw [Law.pr_not, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  push_cast at total
  linarith

end RingLPN.Few
