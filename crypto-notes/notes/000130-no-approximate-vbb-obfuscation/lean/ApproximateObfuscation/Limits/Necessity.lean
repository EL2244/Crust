import ApproximateObfuscation.Background.Inverters
import ApproximateObfuscation.Limits.Examples
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# A one-way function from a family as in Theorem 1.1

The function takes a key and some inputs to the list of these inputs with their values. An inverter finds a key that fits the
list. By Occam's razor, its function is close to the true one, so the extractor reads both secrets from one circuit, and they are
equal. Thus the inverter has learned the secret from queries.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Filter

/-- Every function has a circuit. -/
theorem exists_netlist_run_eq {a b : ℕ} (f : Str a → Str b) : ∃ C : Netlist (Fin a) (Fin b), C.run = f :=
  let ⟨C, _, run⟩ := (PTime.of_finite (e := (enc : Unit → Tree)) f).exists_netlist (f := fun _ => f)
  ⟨C (), run ()⟩

/-- Of two different outcomes, one has probability at most one half. -/
theorem eq_of_half_lt_pr {X : Type} {μ : Law X} {x y : X} (hx : 1 / 2 < μ.pr (· = x)) (hy : 1 / 2 < μ.pr (· = y)) : x = y := by
  by_contra ne
  have total := μ.pr_le_one fun z => z = x ∨ z = y
  rw [Law.pr_or_of_disjoint _ fun _ left right => ne (left.symm.trans right)] at total
  linarith

namespace Family

variable {𝒜 : Attackers} {F : Family}

/-- Keys whose functions are close have the same secret. -/
theorem Extractable.secret_eq {δ : ℕ → ℝ} (h : F.Extractable δ) {n : ℕ} (large : 1 < n) {κ κ' : F.Key n}
    (close : distance (F.eval n κ') (F.eval n κ) ≤ δ n) : κ'.1 = κ.1 := by
  obtain ⟨Ext, -, finds⟩ := h
  obtain ⟨C, run⟩ := exists_netlist_run_eq (F.eval n κ')
  have small : (1 / 2 ^ n : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (lt_self_pow₀ one_lt_two large)
  have own := finds n κ' C (le_trans (Law.pr_mono _ fun x ne => (ne (congrFun run x)).elim) close)
  have other := finds n κ C (run ▸ close)
  exact eq_of_half_lt_pr (μ := Ext n C) (by linarith) (by linarith)

/-- No attacker finds the secret from random examples. This is hiding, for the distinguisher that compares its input with the
attacker's guess. -/
theorem Hides.from_examples (hides : F.Hides 𝒜) (hF : F.IsEfficient) {e : ℕ → Tree} (he : 𝒜.Knows e) {m : ℕ → ℕ} (hm : PTime e m)
    (A : ∀ n, (Fin (m n) → Str (F.inputs n) × Str (F.outputs n)) → Law (Str n))
    (hA : PSample (ext e fun n => Fin (m n) → Str (F.inputs n) × Str (F.outputs n)) fun p => A p.1 p.2) :
    Negligible fun n => (unif (F.Key n)).ex fun κ => ((examples (m n) (F.eval n κ)).bind (A n)).pr (· = κ.1) := by
  have hn := he.parameter
  obtain ⟨D, hD, accepts⟩ := exists_machine_on_examples (X := fun n => Str n) (by ptime) (he.ptime hF.inputs.ptime)
    (he.ptime hF.outputs.ptime) hm (fun n v => (A n v.2).map fun w => if w = v.1 then 1 else 0) (by ptime)
  refine ((hides D (he.canRun hD)).add .inv_two_pow).congr fun n => ?_
  have names (w O) : (D n).accepts w O = ((examples (m n) O).bind (A n)).pr (· = w) := by
    simp only [accepts, Law.pr_bind, Law.pr_map, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  have blind (μ : Law (Str n)) : ((unif (Str n)).ex fun w => μ.pr (· = w)) = 1 / 2 ^ n := by
    rw [ex_unif, μ.sum_pr]
    simp
  simp only [names, ex_unif_pair, Law.ex_comm (unif (Str n)) (unif (Str (F.rest n)))]
  simp only [Law.ex_sub, Law.ex_const, blind, sub_add_cancel]

/-- So many examples that no key which is far from the true one is likely to fit them all. -/
def enoughExamples (F : Family) (n : ℕ) : ℕ := 2 * (n + F.rest n + n)

/-- **The one-way function.** It takes a key and some inputs to these inputs with their values. -/
def tabulate (F : Family) (n : ℕ) (z : F.Key n × (Fin (F.enoughExamples n) → Str (F.inputs n))) :
    Fin (F.enoughExamples n) → Str (F.inputs n) × Str (F.outputs n) := fun i => (z.2 i, F.eval n z.1 (z.2 i))

/-- Almost surely, all the preimages of an output have the same secret. -/
theorem Extractable.pr_ambiguous_le (h : F.Extractable fun _ => 1 / 3) {n : ℕ} (large : 1 < n) (κ : F.Key n) :
    ((unif _).pr fun x => ∃ z, F.tabulate n z = F.tabulate n (κ, x) ∧ z.1.1 ≠ κ.1) ≤ 1 / 2 ^ n := by
  refine le_trans (Law.pr_mono _ ?_) ((pr_far_fits_le (F.eval n) (F.eval n κ) (δ := 1 / 3) (by norm_num) _).trans ?_)
  · rintro x ⟨z, same, ne⟩
    refine ⟨z.1, not_le.1 (mt (h.secret_eq large) ne), fun i => ?_⟩
    obtain ⟨input, value⟩ := Prod.mk.inj (congrFun same i)
    rwa [input] at value
  · rw [enoughExamples, pow_mul, show (Fintype.card (F.Key n) : ℝ) = 2 ^ (n + F.rest n) by simp [pow_add]]
    grw [show (1 - 1 / 3 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
    rw [one_div_pow, pow_add _ _ n]
    exact le_of_eq (by field_simp)

/-- So an inverter would find the secret. -/
theorem cannotInvert_tabulate (hF : F.IsEfficient) (hides : F.Hides 𝒜) (extractable : F.Extractable fun _ => 1 / 3)
    (hm : PTime enc F.enoughExamples) : 𝒜.CannotInvert F.tabulate := fun e he A hA => by
  have fails := hides.from_examples hF he (he.ptime hm) (fun n E => (A n E).map fun z => z.1.1) (hA.map PTime.var.fst.fst)
  refine (fails.add .inv_two_pow).of_le ((eventually_gt_atTop 1).mono fun n large => ?_)
  rw [abs_of_nonneg (inversionRate_nonneg _ _), inversionRate, ex_unif_pair, ← (unif (F.Key n)).ex_const (1 / 2 ^ n),
    ← Law.ex_add]
  refine Law.ex_mono _ fun κ => ?_
  let experiment := (unif _).bind fun x => (A n (F.tabulate n (κ, x))).map fun z => (x, z)
  have either := experiment.pr_le_add (E := fun p => F.tabulate n p.2 = F.tabulate n (κ, p.1)) (F := fun p => p.2.1.1 = κ.1)
    (G := fun p => ∃ z, F.tabulate n z = F.tabulate n (κ, p.1) ∧ z.1.1 ≠ κ.1)
    fun p same => (em _).imp_right fun ne => ⟨p.2, same, ne⟩
  refine either.trans (add_le_add le_rfl (le_trans ((unif _).ex_mono fun x => ?_) (extractable.pr_ambiguous_le large κ)))
  exact (A n _).ex_le_const fun _ => by simp

end Family

end ApproximateObfuscation
