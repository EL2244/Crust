import Foundations.Extra.Counting
import Foundations.Math.Binomial
import Foundations.Math.F2
import Foundations.Math.ReedSolomon
import Foundations.Extra

/-! A `Team` is a bivariate polynomial modulo `p`; fixing one variable gives its blocks of players, and fixing the
other gives its hash values. For prime `p`, counting roots bounds the collisions (`Team.ncard_mem_collide_le`). A
cancellation identity and some inequalities for the induction step of the deep forehead lemma are also proved. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

/-- A team is named by a square matrix, viewed as a bivariate polynomial. -/
abbrev Team (d p : ℕ) : Type := Fin d → Fin d → ZMod p

/-- The type of blocks of players. -/
abbrev Block (d p : ℕ) : Type := ZMod p × (Fin d → ZMod p)

/-- The block of team `g` with index `x`. -/
def Team.block {d p : ℕ} (g : Team d p) (x : ZMod p) : Block d p := (x, fun a => rsEval (g a) x)

/-- The inner product `⟨ν_ι, g⟩`, which is a univariate polynomial. -/
def Team.hash {d p : ℕ} (g : Team d p) (ι : ZMod p) : Fin d → ZMod p := fun b => rsEval (fun a => g a b) ι

/-- The set `M_ι(g)`: the blocks `(x, y)` such that `y ≠ g x` and `⟨ν_ι, y⟩ = ⟨ν_ι, g x⟩`. -/
def Team.collide {d p : ℕ} (g : Team d p) (ι : ZMod p) : Set (Block d p) :=
  {b | b.2 ≠ (g.block b.1).2 ∧ rsEval b.2 ι = rsEval (g.block b.1).2 ι}

theorem Team.rsEval_block {d p : ℕ} (g : Team d p) (x ι : ZMod p) :
    rsEval (g.block x).2 ι = rsEval (g.hash ι) x := by
  simp only [Team.block, Team.hash, rsEval, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

section prime

variable {d p : ℕ} [Fact p.Prime]

theorem ncard_rsEval_eq_le {c c' : Fin d → ZMod p} (h : c ≠ c') : {x | rsEval c x = rsEval c' x}.ncard ≤ d := by
  have h' := card_rsEval_eq_lt h
  rw [← Set.ncard_coe_finset, Finset.coe_filter_univ] at h'
  exact h'.le

/-- Each block belongs to `M_ι(g)` for at most `d` values of `ι`. -/
theorem Team.ncard_mem_collide_le (g : Team d p) (b : Block d p) : {ι | b ∈ g.collide ι}.ncard ≤ d := by
  by_cases h : b.2 = (g.block b.1).2
  · simp [Team.collide, h.symm]
  · exact (Set.ncard_le_ncard (fun ι hι => hι.2)).trans (ncard_rsEval_eq_le h)

/-- If `g'` is a different team with the same hash value as `g`, then at most `d` blocks of `g` lie outside
`M_ι(g')`. -/
theorem Team.ncard_not_mem_collide_le {g g' : Team d p} {ι : ZMod p} (hne : g' ≠ g) (h : g'.hash ι = g.hash ι) :
    {x | g.block x ∉ g'.collide ι}.ncard ≤ d := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  refine (Set.ncard_le_ncard fun x hx => ?_).trans (ncard_rsEval_eq_le ha)
  by_contra hx'
  refine hx ⟨fun e => hx' (congrFun e a).symm, ?_⟩
  exact (g.rsEval_block x ι).trans (h ▸ (g'.rsEval_block x ι).symm)

theorem Team.card_eq : Fintype.card (Team d p) = p ^ (d * d) := by
  simp [pow_mul]

theorem Block.card_eq : Fintype.card (Block d p) = p ^ (d + 1) := by
  simp [pow_succ']

end prime

/-- The identity behind the exchange step: adding the sums over the fibres of the hash values cancels the
parts belonging to `g` itself. -/
theorem sum_add_sum_fibre {G I H M : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq H]
    [AddCommGroup M] [Module F2 M] (h : G → I → H) (P : G → I → M) (g : G) :
    ∑ ι, P g ι + ∑ ι, ∑ g' with h g' ι = h g ι, P g' ι =
      ∑ ι, ∑ g' ∈ (Finset.univ.filter fun g' => h g' ι = h g ι).erase g, P g' ι := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← Finset.add_sum_erase _ _ (a := g) (by simp), ← add_assoc, ZModModule.add_self, zero_add]

/-- Counting the questions of one level together with those of the levels below it. -/
theorem exchange_count {p : ℕ} (hp : 2 ≤ p) (m d n : ℕ) :
    p ^ (d * d) * (m * p) + m * p ^ (d + 1) * p ^ ((d + 1) * n + d * d + n + 1) ≤
      m * p ^ ((d + 1) * (n + 1) + d * d + (n + 1) + 1) := by
  have h : p ^ (d * d + 1) ≤ p ^ ((d + 1) * (n + 1) + d * d + n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc _ = m * (p ^ (d * d + 1) + p ^ ((d + 1) * (n + 1) + d * d + n + 1)) := by ring
    _ ≤ m * (p ^ ((d + 1) * (n + 1) + d * d + n + 1) * 2) := Nat.mul_le_mul_left m (by omega)
    _ ≤ m * (p ^ ((d + 1) * (n + 1) + d * d + n + 1) * p) := by gcongr
    _ = _ := by ring

/-- Choice of the tuple length `d` and of the scale exponent `k` for the induction step of the deep forehead
lemma. -/
theorem exists_tuple_exponents (A : ℕ) :
    ∃ d k : ℕ, k = 2 * (d * d) + 2 * d + 3 ∧ (d + 1) * d ≤ k ∧ 2 * k * A ≤ d * d * d :=
  ⟨14 * A + 1, _, rfl, by nlinarith, by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * A * A)]⟩

theorem mul_mul_pow_le {p m m' a b n : ℕ} (hp : 1 ≤ p) (h : m * p ^ (n + 1) ≤ m') (ha : a ≤ p) (hb : b ≤ n) :
    a * (m * p ^ b) ≤ m' :=
  (Nat.mul_le_mul ha (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hb))).trans ((by ring : _ = _).trans_le h)

end Pke.NormalForm
