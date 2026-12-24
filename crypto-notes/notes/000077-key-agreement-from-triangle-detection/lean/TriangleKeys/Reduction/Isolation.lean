import TriangleKeys.Definitions.Layouts
import Shared.Probability.Basic
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Logb

/-!
# Isolation (Lemma 8.6)

Vertices are deleted at random, in the manner of Valiant and Vazirani, so that one solution remains.
-/

noncomputable section
namespace TriangleKeys
open Finset

/-! ## One class -/

/-- Draw a level, and keep each element with probability `2 ^ -level`, namely if its first `level` coins are zero. -/
def survivors (V : Type) [Finite V] (bits : ℕ) : Law (V → Prop) :=
  (unif (Fin (bits + 1))).bind fun level => (unif (V → Str bits)).map fun coins v =>
    ∀ j : Fin bits, j.val < level.val → coins v j = 0

/-- Of any nonempty set, the random set keeps exactly one element with probability at least `c`. -/
def Isolates {V : Type} (μ : Law (V → Prop)) (c : ℝ) : Prop :=
  ∀ S : V → Prop, (∃ v, S v) → c ≤ μ.pr fun kept => ∃! v, S v ∧ kept v

private theorem pr_zeros {bits level : ℕ} (le : level ≤ bits) :
    ((unif (Str bits)).pr fun coins => ∀ j : Fin bits, j.val < level → coins j = 0) = 1 / 2 ^ level := by
  simpa [unif_fun, pr_unif_eq, Fin.card_filter_val_lt, le] using
    Law.pr_pi_forall_mem (fun _ : Fin bits => unif F2) {j | j.val < level} fun _ c => c = 0

/-- The probability that exactly one of `#S` independent trials succeeds. -/
private theorem le_pr_existsUnique {V C : Type} [Finite V] (μ : Law C) (E : C → Prop) (S : Finset V) :
    #S * (μ.pr E * (1 - μ.pr E) ^ (#S - 1)) ≤ (μ.iid V).pr fun coins => ∃! v, v ∈ S ∧ E (coins v) := by
  classical
  let Only (v : V) (coins : V → C) := ∀ w ∈ S, (E (coins w) ↔ w = v)
  have each (v) (mem : v ∈ S) : (μ.iid V).pr (Only v) = μ.pr E * (1 - μ.pr E) ^ (#S - 1) := by
    rw [Law.pr_pi_forall_mem (fun _ => μ) S fun w c => E c ↔ w = v, ← mul_prod_erase S _ mem,
      prod_congr rfl (g := fun _ => 1 - μ.pr E) fun w other => by simp [ne_of_mem_erase other, Law.pr_not]]
    simp [mem]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl each, ← Law.ex_card_filter, Law.pr_eq]
  refine Law.ex_mono _ fun coins => ?_
  split_ifs with one
  · refine Nat.cast_le_one.2 (card_le_one.2 fun v hv w hw => ?_)
    rw [mem_filter] at hv hw
    exact (hw.2 v hv.1).1 ((hv.2 v hv.1).2 rfl)
  · rw [filter_eq_empty_iff.2 fun v mem only => one ⟨v, ⟨mem, (only v mem).2 rfl⟩, fun w h => (only w h.1).1 h.2⟩]
    simp

/-- If between half a success and one success is expected, there is exactly one with probability at least 1/4. -/
private theorem quarter_le {N : ℕ} {ρ : ℝ} (nonneg : 0 ≤ ρ) (le : ρ ≤ 1) (low : 1 / 2 ≤ N * ρ) (high : N * ρ ≤ 1) :
    1 / 4 ≤ N * (ρ * (1 - ρ) ^ (N - 1)) := by
  have half : 1 - N * ρ / 2 ≤ (1 - ρ) ^ (N / 2) := by
    have round : ((N / 2 : ℕ) : ℝ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
    linarith [Real.one_sub_mul_le_one_sub_pow (x := ρ) (by linarith) (N / 2), mul_le_mul_of_nonneg_right round nonneg]
  calc (1 / 4 : ℝ)
      ≤ N * ρ * (1 - N * ρ / 2) ^ 2 := by
        have between := mul_nonneg (sub_nonneg.2 high) (sub_nonneg.2 low)
        linarith [mul_nonneg between (sub_nonneg.2 high)]
    _ ≤ N * ρ * ((1 - ρ) ^ (N / 2)) ^ 2 := by gcongr; linarith
    _ ≤ N * ρ * (1 - ρ) ^ (N - 1) := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)) (by linarith)
    _ = N * (ρ * (1 - ρ) ^ (N - 1)) := mul_assoc ..

/-- One of the levels is the logarithm of the size of the set. -/
theorem isolates_survivors {V : Type} [Fintype V] {bits : ℕ} (small : Fintype.card V ≤ 2 ^ bits) :
    Isolates (survivors V bits) (1 / (4 * (bits + 1))) := fun S ⟨v, mem⟩ => by
  classical
  have pos : 0 < #{v | S v} := card_pos.2 ⟨v, by simpa⟩
  let level : Fin (bits + 1) :=
    ⟨Nat.clog 2 #{v | S v}, Nat.lt_succ_of_le (Nat.clog_le_of_le_pow ((card_le_univ _).trans small))⟩
  have above : (#{v | S v} : ℝ) ≤ 2 ^ level.val := by exact_mod_cast Nat.le_pow_clog one_lt_two _
  have below : 2 ^ level.val < (2 * #{v | S v} : ℝ) := by exact_mod_cast Nat.pow_clog_lt_mul one_lt_two pos
  have one := le_pr_existsUnique (unif (Str bits)) (fun coins => ∀ j : Fin bits, j.val < level.val → coins j = 0) {v | S v}
  rw [pr_zeros (Nat.le_of_lt_succ level.2), ← unif_fun] at one
  have quarter := (quarter_le (by positivity) (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
    (by rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith)
    (by rwa [mul_one_div, div_le_one (by positivity)])).trans one
  rw [survivors, Law.pr_bind]
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg ..) level)
  rw [mass_unif, Fintype.card_fin, mul_comm 4, ← one_div_mul_one_div, Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left (by simpa using quarter) (by positivity)

/-! ## All classes -/

/-- In each class in turn, isolate one of the vertices that lie in a solution together with those already chosen. -/
theorem Isolates.pi {k : ℕ} {V : Fin k → Type} {μ : ∀ p, Law (V p → Prop)} {c : Fin k → ℝ} (nonneg : ∀ p, 0 ≤ c p)
    (h : ∀ p, Isolates (μ p) (c p)) : Isolates ((Law.pi μ).map fun kept (v : ∀ p, V p) => ∀ p, kept p (v p)) (∏ p, c p) := by
  classical
  induction k with
  | zero =>
    intro S ⟨v, mem⟩
    rw [Law.pr_map, Law.pr_eq_one _ fun _ => ⟨v, ⟨mem, (·.elim0)⟩, fun _ _ => funext (·.elim0)⟩]
    simp
  | succ k ih =>
    intro S ⟨v, mem⟩
    have first := h 0 (fun a => ∃ w, S (Fin.cons a w)) ⟨v 0, Fin.tail v, by simpa⟩
    rw [Fin.prod_univ_succ, Law.pr_map, Law.pi_finCons, Law.pr_bind]
    refine (mul_le_mul_of_nonneg_right first (prod_nonneg fun _ _ => nonneg _)).trans ?_
    rw [Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun kept => ?_
    split_ifs with one
    · obtain ⟨a, ⟨solvable, stays⟩, only⟩ := one
      rw [one_mul, Law.pr_map]
      have others := ih (fun p => nonneg p.succ) (fun p => h p.succ) _ solvable
      refine others.trans (Law.pr_mono (Law.pi _) fun rest ⟨w, good, unique⟩ => ?_)
      refine ⟨Fin.cons a w, by simpa [Fin.forall_fin_succ, stays] using good, fun u ⟨mem, all⟩ => ?_⟩
      rw [← Fin.cons_self_tail u] at mem ⊢
      obtain rfl := only (u 0) ⟨⟨_, mem⟩, all 0⟩
      rw [unique (Fin.tail u) ⟨mem, fun p => all p.succ⟩]
    · exact (zero_mul _).trans_le (Law.pr_nonneg ..)

namespace Layout
variable {P : Pattern} (Λ : Layout P)

/-- All the tables are 1 at the vertices `v`. -/
def IsSolution (e : Λ.Input F2) (v : ∀ p, Λ.Vertex p) : Prop := ∀ f, e f (fun p => v p) = 1

open Classical in
/-- Set the entries to zero at all vertices that are not kept. -/
def delete (e : Λ.Input F2) (kept : ∀ p, Λ.Vertex p → Prop) : Λ.Input F2 :=
  fun f v => if ∀ p : P.A f, kept p (v p) then e f v else 0

theorem isSolution_delete (e : Λ.Input F2) (kept : ∀ p, Λ.Vertex p → Prop) (v : ∀ p, Λ.Vertex p) :
    Λ.IsSolution (Λ.delete e kept) v ↔ Λ.IsSolution e v ∧ ∀ p, kept p (v p) := by
  have entry (f) : Λ.delete e kept f (fun p => v p) = 1 ↔ e f (fun p => v p) = 1 ∧ ∀ p : P.A f, kept p (v p) := by
    rw [delete]
    split_ifs with all
    exacts [(and_iff_left all).symm, iff_of_false zero_ne_one (all ·.2)]
  simp only [IsSolution, entry, forall_and]
  exact and_congr_right' ⟨fun all p => (P.covers p).elim fun f mem => all f ⟨p, mem⟩, fun all _ p => all p⟩

/-- Delete vertices at random, in each class independently. -/
def isolate (e : Λ.Input F2) : Law (Λ.Input F2) :=
  (Law.pi fun p => survivors (Λ.Vertex p) (Λ.blockBits p + Λ.positionBits p)).map (Λ.delete e)

/-- The product of the numbers `4 log (2 n_p)`. -/
def isolationLoss : ℕ := ∏ p, 4 * (Λ.blockBits p + Λ.positionBits p + 1)

/-- **Lemma 8.6.** -/
theorem isolation {e : Λ.Input F2} (solvable : Λ.HasSolution e) :
    1 / Λ.isolationLoss ≤ (Λ.isolate e).pr fun e => ∃! v, Λ.IsSolution e v := by
  have each (p) := isolates_survivors (V := Λ.Vertex p) (bits := Λ.blockBits p + Λ.positionBits p) (by simp [pow_add])
  have all := Isolates.pi (fun _ => by positivity) each (Λ.IsSolution e) solvable
  simp only [isolate, Law.pr_map, isSolution_delete]
  refine le_of_eq_of_le ?_ all
  simp only [isolationLoss, one_div, prod_inv_distrib]
  push_cast
  rfl

end Layout
end TriangleKeys
