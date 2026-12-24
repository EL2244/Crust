import SymmetricActions.Statements
import SymmetricActions.Solver.Costs
import SymmetricActions.Quantum.Subroutines
import SymmetricActions.Agreement.Yao
import Shared.Cryptography.Efficient

/-! # From random pairs to all pairs (Proposition 15.5, Step 1)

A solver that sometimes undoes a random relabeling is run on many relabeled copies of the second object. The paper draws these
relabelings at random. Here they are wired in: some choice of them serves for all pairs. -/

noncomputable section
namespace SymmetricActions
open Equiv Finset Complexity Cryptography
open scoped SymmetricActions.Quantum

variable {Q : QuantumModel}

/-- Run all the circuits, and keep an answer that passes the check. -/
theorem exists_any {X Y ι : Type} [Bits X] [Bits Y] [Nonempty Y] {good : X → Y → Prop} [∀ x y, Decidable (good x y)] {t : ℕ}
    {S : ℝ} (check : HasCirc (fun p : X × Y => if good p.1 p.2 then (1 : F2) else 0) t) {f : ι → X → Law Y}
    (h : ∀ i, Q.Computes (f i) S) (T : Finset ι) :
    ∃ any : X → Law Y, Q.Computes any (#T * (S + 1000 * (t + len X + len Y)) + 100 * len Y) ∧
      ∀ x, 1 - (any x).pr (good x) ≤ ∏ i ∈ T, (1 - (f i x).pr (good x)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨_, (QuantumModel.Computes.of_hasCirc (s := 0) (IsProj.const (Classical.arbitrary Y)).hasCirc).mono (by simp),
      fun x => by simp [Law.pr_nonneg]⟩
  | insert j T new ih =>
    obtain ⟨any, circ, le⟩ := ih
    have pick : HasCirc (fun p : (X × Y) × Y => if good p.1.1 p.1.2 then p.1.2 else p.2) (t + 0 + 0 + 3 * len Y) :=
      ((check.comp_proj IsProj.id.fst).ite IsProj.id.fst.snd.hasCirc IsProj.id.snd.hasCirc).congr fun p => by
        by_cases ok : good p.1.1 p.1.2 <;> simp [ok]
    refine ⟨_, (circ.bind (((h j).comp (s := 0) (IsProj.id (α := X × Y)).fst.hasCirc).map pick)).mono ?_, fun x => ?_⟩
    · rw [card_insert_of_notMem new, len_prod]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) (len X), Nat.cast_nonneg (α := ℝ) (len Y)]
    have both : ((any x).ex fun y => (f j x).pr fun y' => good x (if good x y then y else y')) =
        (any x).ex fun y => 1 - (1 - (f j x).pr (good x)) * (1 - if good x y then 1 else 0) :=
      Law.ex_congr _ fun y => by by_cases ok : good x y <;> simp [ok]
    simp only [Law.pr_bind, Law.pr_map]
    rw [prod_insert new, both, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_sub, Law.ex_const, ← Law.pr_eq, sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left (le x) (sub_nonneg.2 (Law.pr_le_one ..))

/-- Some list of shifts makes every product small, if the mean of the factors is below 1. -/
theorem exists_shifts {G : Type} [Group G] [Fintype G] (φ : G → ℝ) (nonneg : ∀ g, 0 ≤ φ g) (N : ℕ) :
    ∃ π : Fin N → G, ∀ g, ∏ j, φ (π j * g) ≤ Fintype.card G * (unif G).ex φ ^ N := by
  obtain ⟨π, le⟩ := ((unif G).iid (Fin N)).exists_le_ex fun π => ∑ g, ∏ j, φ (π j * g)
  refine ⟨π, fun g => (single_le_sum (fun g _ => prod_nonneg fun j _ => nonneg _) (mem_univ g)).trans (le.trans_eq ?_)⟩
  have each (g : G) : (((unif G).iid (Fin N)).ex fun π => ∏ j, φ (π j * g)) = (unif G).ex φ ^ N :=
    (Law.ex_pi_prod _ fun _ k => φ (k * g)).trans (by simp [ex_unif_comp (law_mul_right g) φ])
  simp [Law.ex_sum, each]

theorem hardOnAverage : HardOnAverage := by
  intro A hA
  classical
  obtain ⟨t, ht, sub⟩ := Quantum.exists_subroutines hA (p := fun _ => 0) (.const 0)
  obtain ⟨c, small⟩ := polyBounded_of_pbound
    ((((PTime.self.pbound.mul PTime.self.pbound).add (.const 2)).mul (.const 20000)).mul ht)
  refine ⟨c + c + 1, fun Q n two x T one hard solver size => ?_⟩
  by_contra! often
  obtain ⟨short, mul, -, smul⟩ := (sub n).acts
  obtain ⟨π, rare⟩ := exists_shifts (fun g : Perm (Fin n) => 1 - success solver x (g • x))
    (fun _ => sub_nonneg.2 (Law.pr_le_one ..)) (⌈T⌉₊ * (n * n + 2))
  have shift (j) : HasCirc (fun q : A.Object n × A.Object n => (q.1, π j • q.2)) (0 + (0 + 0 + t n)) :=
    IsProj.id.fst.hasCirc.prodMk (smul.comp₂ (IsProj.const _).hasCirc IsProj.id.snd.hasCirc)
  have undo (j) : HasCirc (fun q : (A.Object n × A.Object n) × Perm (Fin n) => (π j)⁻¹ * q.2) (0 + 0 + t n) :=
    mul.comp₂ (IsProj.const _).hasCirc IsProj.id.snd.hasCirc
  have check := (smul.comp₂ (s := 0) (t := 0) (IsProj.id (α := (A.Object n × A.Object n) × Perm (Fin n))).snd.hasCirc
    IsProj.id.fst.fst.hasCirc).eqTest (t := 0) IsProj.id.fst.snd.hasCirc
  obtain ⟨any, circuit, finds⟩ := exists_any (good := fun (q : A.Object n × A.Object n) (h : Perm (Fin n)) => h • q.1 = q.2) check
    (fun j => (size.comp (shift j)).map (undo j)) univ
  have pos : 0 < T := by linarith
  refine hard ⟨any, circuit.mono ?_, fun g => ?_⟩
  · have bound : (n * n + 2) * 20000 * t n ≤ n ^ (c + c + 1) :=
      calc _ ≤ n ^ c + n ^ c := (small n).trans (Nat.add_le_add_left ((Nat.lt_pow_self two).le) _)
        _ ≤ n ^ c * n := by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ two
        _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have lengths : (len (Perm (Fin n)) : ℝ) + len (A.Object n) + 1 ≤ t n := by exact_mod_cast short
    have runs : (⌈T⌉₊ : ℝ) ≤ 2 * T := (Nat.ceil_lt_add_one pos.le).le.trans (by linarith)
    have p : (0 : ℝ) ≤ len (Perm (Fin n)) := by positivity
    have o : (0 : ℝ) ≤ len (A.Object n) := by positivity
    have many : (1 : ℝ) ≤ T * (n * n + 2) := one_le_mul_of_one_le_of_one_le one (by linarith [mul_self_nonneg (n : ℝ)])
    calc _ ≤ 2 * T * (n * n + 2) * (9000 * (T * t n)) + T * (n * n + 2) * (100 * (T * t n)) := by
          simp only [card_univ, Fintype.card_fin, len_prod]
          push_cast
          have : t n ≤ T * t n := le_mul_of_one_le_left (by positivity) one
          have : T ≤ T * t n := le_mul_of_one_le_right pos.le (by linarith)
          refine add_le_add (mul_le_mul (by gcongr) (by linarith) (by positivity) (by positivity)) ?_
          exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) many)
      _ ≤ T ^ 2 * ((n * n + 2) * 20000 * t n) := by
          have : 0 ≤ T ^ 2 * ((n * n + 2) * t n) := by positivity
          linarith
      _ ≤ _ := by gcongr; exact_mod_cast bound
  · have each (j) : ((solver (x, π j • g • x)).map ((π j)⁻¹ * ·)).pr (· • x = g • x) = success solver x ((π j * g) • x) := by
      simp only [success, Law.pr_map, mul_smul, inv_smul_eq_iff]
    have fails := finds (x, g • x)
    simp only [each] at fails
    have mean : (unif (Perm (Fin n))).ex (fun g => 1 - success solver x (g • x)) ^ (⌈T⌉₊ * (n * n + 2)) ≤ 1 / 2 ^ (n * n) / 4 := by
      rw [Law.ex_sub, Law.ex_const]
      refine (pow_le_pow_left₀ (sub_nonneg.2 (Law.ex_le_const _ fun _ => Law.pr_le_one ..)) (sub_le_sub_left often 1) _).trans
        (one_sub_pow_le (div_le_self zero_le_one one) ?_)
      rw [mul_one_div, le_div_iff₀ pos, mul_comm]
      push_cast
      gcongr
      exact Nat.le_ceil T
    have count : (Fintype.card (Perm (Fin n)) : ℝ) ≤ 2 ^ (n * n) := by
      rw [Fintype.card_perm, Fintype.card_fin, pow_mul]
      exact_mod_cast n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
    have := (fails.trans (rare g)).trans (mul_le_mul count mean (pow_nonneg (Law.ex_nonneg _ _ fun _ => sub_nonneg.2 (Law.pr_le_one ..)) _)
      (by positivity))
    rw [show (2 : ℝ) ^ (n * n) * (1 / 2 ^ (n * n) / 4) = 1 / 4 by field_simp] at this
    show _ ≤ (any (x, g • x)).pr _
    linarith

end SymmetricActions
