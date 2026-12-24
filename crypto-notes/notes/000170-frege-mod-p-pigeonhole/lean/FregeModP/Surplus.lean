import FregeModP.Statements
import FregeModP.Matchings.Board
import FregeModP.SmallRank.Ranks
import Shared.Algebra.Primes.Lucas
/-!
# Why the surplus matters (Section 11.2)

In degree p^s the equations can count the matched vertices up to their digit of order p^s, so they detect a surplus
that p^(s+1) does not divide. And a dimension is an ordinary integer, which is itself subject to the pigeonhole
principle.
-/
noncomputable section
namespace FregeModP
open Finset Module
variable {p m n : ℕ}

/-- Count the `k`-element sets of matched vertices on one side of the board. There are C(|μ|, k) of them, and modulo
the equations every vertex is matched. -/
theorem choose_card_mem {ι : Type} [Fintype ι] [DecidableEq ι] (side : ι → Vertex m n) (π : Cell m n → ι)
    (mem : ∀ e i, e ∈ cellsAt (side i) ↔ π e = i) (k : ℕ) :
    (fun μ => ((#μ.1).choose k - (Fintype.card ι).choose k : ZMod p)) ∈ (board p m n).I k := by
  have terms (S) (hS : S ∈ powersetCard k (univ : Finset ι)) :
      ∏ i ∈ S, (1 - unmatched p (side i)) - 1 ∈ (board p m n).I k := by
    simpa [(mem_powersetCard.1 hS).2] using (board p m n).prod_sub_prod_mem (s := S)
      (f := fun i => 1 - unmatched p (side i)) (g := fun _ => 1) (fun _ _ => Equations.one_mem _ 1)
      fun i _ => by simpa using unmatched_mem (p := p) (side i)
  refine mem_of_eq (sum_mem terms) (funext fun μ => ?_)
  have matched (S : Finset ι) : ∏ i ∈ S, (1 - unmatched p (side i) μ) = if S ⊆ μ.1.image π then 1 else 0 := by
    simp only [unmatched, sum_monomial subset_rfl, Pi.sub_apply, Pi.one_apply, sub_sub_cancel, indicator_apply,
      prod_boole, mem, subset_iff, mem_image, and_comm]
    congr
  have sets : {S ∈ powersetCard k (univ : Finset ι) | S ⊆ μ.1.image π} = powersetCard k (μ.1.image π) := by
    ext S
    simp [mem_powersetCard, and_comm]
  have size : #(μ.1.image π) = #μ.1 :=
    card_image_of_injOn fun e he e' he' eq => μ.2.eq_of_cellsAt he he' ((mem e _).2 eq) ((mem e' _).2 rfl)
  simp [matched, sets, size]

variable [Fact p.Prime]

/-- **Proposition 11.6(a).** By Lucas's theorem, the two sides of the board give different counts. -/
theorem nothing_survives {s : ℕ} (more : n ≤ m) (divides : p ^ s ∣ m - n) (largest : ¬p ^ (s + 1) ∣ m - n) (k : ℕ) :
    (board p m n).rank k (k + p ^ s) = 0 := by
  obtain ⟨a, ha⟩ := divides
  have lucas (r : ℕ) : (r.choose (p ^ s) : ZMod p) = (r / p ^ s : ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).2 (Choose.choose_pow_modEq_div s)
  have digit : m / p ^ s = n / p ^ s + a := by
    rw [← Nat.add_mul_div_left _ _ (Nat.pow_pos (Fact.out : p.Prime).pos), ← ha, Nat.add_sub_cancel' more]
  have nonzero : (a : ZMod p) ≠ 0 := fun h => largest (ha ▸ mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff ..).1 h))
  have rows := choose_card_mem (p := p) (m := m) (n := n) .inl Prod.fst (by simp) (p ^ s)
  have columns := choose_card_mem (p := p) (m := m) (n := n) .inr Prod.snd (by simp) (p ^ s)
  have one : 1 ∈ (board p m n).I (p ^ s) :=
    mem_of_eq (Submodule.smul_mem _ (a : ZMod p)⁻¹ (sub_mem columns rows))
      (funext fun μ => by simp [lucas m, lucas n, digit, nonzero])
  have : ((board p m n).B k).map ((board p m n).I (k + p ^ s)).mkQ = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
    exact fun f hf => by simpa using (board p m n).mul_test hf one le_rfl
  rw [Equations.rank, this, finrank_bot]

/-- The matrix M = (x_ij) has M Mᵀ = 1 modulo the equations. So `m` copies of the natural map factor through `n`. -/
theorem pigeonhole_for_ranks {k k' : ℕ} (le : k ≤ k') :
    m * (board p m n).rank k (k' + 1) ≤ n * (board p m n).rank (k + 1) k' := by
  set E := board p m n
  let φ (j : Fin n) : (Fin m → E.B k) →ₗ[ZMod p] _ := ∑ i, E.mulMap (monomial p {(i, j)}) k k' ∘ₗ LinearMap.proj i
  have apply_φ (j f) : φ j f = (E.I k').mkQ (∑ i, monomial p {(i, j)} * f i) := by
    rw [map_sum]
    exact LinearMap.sum_apply ..
  have gram (i) (f : Fin m → E.B k) :
      ∑ j, monomial p {(i, j)} * ∑ i', monomial p {(i', j)} * (f i').1 = (1 - unmatched p (.inl i)) * (f i).1 := by
    have one_row : cellsAt (.inl i) = {i} ×ˢ (univ : Finset (Fin n)) := by ext ⟨i', j⟩; simp [eq_comm]
    rw [unmatched, sub_sub_cancel, one_row, sum_product, sum_singleton, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum, ← mul_assoc, monomial_mul]
    rw [Fintype.sum_eq_single i, union_self]
    intro i' ne
    rw [monomial, indicator_eq_zero, zero_mul]
    exact fun μ sub => ne ((μ.2 (i', j) (sub (by simp)) (i, j) (sub (by simp))).2 rfl)
  have pigeons := sum_rank_le (LinearMap.pi φ) (fun _ => E.mulMap 1 k (k' + 1)) fun f zero i => by
    have tests (j) : ∑ i, monomial p {(i, j)} * (f i).1 ∈ E.I k' :=
      (Submodule.Quotient.mk_eq_zero _).1 ((apply_φ j f).symm.trans (congrFun zero j))
    have : (1 - unmatched p (.inl i)) * (f i).1 ∈ E.I (k' + 1) :=
      gram i f ▸ sum_mem fun j _ => E.mul_test (a := 1) (monomial_mem le_rfl) (tests j) (by omega)
    have equation := E.mul_test (c := k' + 1) (f i).2 (unmatched_mem (.inl i)) (by omega)
    exact E.mulMap_eq_zero.2 (mem_of_eq (add_mem this equation) (by ring))
  have holes := rank_le_sum univ φ (LinearMap.pi φ) fun f zero => funext fun j => zero j (mem_univ j)
  have each (j) : finrank (ZMod p) (LinearMap.range (φ j)) ≤ E.rank (k + 1) k' := Submodule.finrank_mono <| by
    rintro _ ⟨f, rfl⟩
    rw [apply_φ]
    exact Submodule.mem_map_of_mem (sum_mem fun i _ => E.mul_mem (a := 1) (monomial_mem le_rfl) (f i).2 (by omega))
  rw [E.rank_eq_mulRank k]
  simpa [Equations.mulRank] using (pigeons.trans holes).trans (sum_le_sum fun j _ => each j)

/-- **Proposition 11.6.** -/
theorem surplus_matters : SurplusMatters := by
  intro p prime m n k more
  have : Fact p.Prime := ⟨prime⟩
  refine ⟨fun s divides largest => nothing_survives more.le divides largest k, fun D => ?_⟩
  induction D generalizing k with
  | zero => simp [Equations.dim]
  | succ D ih =>
    rw [pow_succ', mul_assoc, show k + (D + 1) = k + 1 + D by omega, show k + 2 * (D + 1) = k + 1 + 2 * D + 1 by omega]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (k + 1)) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.2 (by omega))]
    exact_mod_cast pigeonhole_for_ranks (by omega)

end FregeModP
