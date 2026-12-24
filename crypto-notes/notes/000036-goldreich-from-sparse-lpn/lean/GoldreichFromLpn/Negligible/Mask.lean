import GoldreichFromLpn.Negligible.Hypergraph
import Shared.Complexity.PolyTime
import Shared.Probability.Basic

/-!
# A local mask whose bits are ω(1)-wise independent

The mask stretches `O(n)` bits to `n²`. Each of its bits is the parity of an edge of the explicit hypergraph, for a
value of `t` that grows very slowly with `n`.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Filter Finset

variable {ι D V : Type} [Fintype D]

/-- The parities of the edges. The edge `c` has the vertex `M c j` in the `j`-th part of the seed. -/
def mask (M : ι → D → V) (seed : D × V → F2) (c : ι) : F2 := ∑ j, seed (j, M c j)

/-- If among any `t` or fewer edges one has a vertex to itself, then any `t` parities are independent. They can be given
any values, by setting that vertex last. -/
theorem kWiseUniform_mask [Finite V] {M : ι → D → V} {t : ℕ}
    (unique : ∀ S : Finset ι, S.Nonempty → #S ≤ t → ∃ j, ∃ c ∈ S, ∀ c' ∈ S, M c' j = M c j → c' = c) :
    (law (mask M)).KWiseUniform t := by
  classical
  have additive (x y : D × V → F2) (c : ι) : mask M (x + y) c = mask M x c + mask M y c := sum_add_distrib
  have onto (y : ι → F2) (S : Finset ι) : #S ≤ t → ∃ seed, ∀ c ∈ S, mask M seed c = y c := by
    induction S using Finset.strongInduction with | _ S ih => ?_
    intro small
    rcases S.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨0, by simp⟩
    obtain ⟨j, c, mem, alone⟩ := unique S nonempty small
    obtain ⟨seed, others⟩ := ih _ (erase_ssubset mem) (card_erase_le.trans small)
    have single (b : F2) (c' : ι) : mask M (Pi.single (j, M c j) b) c' = if M c' j = M c j then b else 0 := by
      simp [mask, Pi.single_apply, ite_and]
    refine ⟨seed + Pi.single (j, M c j) (y c - mask M seed c), fun c' mem' => ?_⟩
    rw [additive, single]
    split_ifs with shared
    · rw [alone c' mem' shared, add_sub_cancel]
    · rw [add_zero, others c' (mem_erase.2 ⟨fun same => shared (same ▸ rfl), mem'⟩)]
  refine fun S small => law_of_surjective
    (AddMonoidHom.mk' (fun seed (c : S) => mask M seed c) fun x y => funext fun c => additive x y c) fun y => ?_
  obtain ⟨seed, eq⟩ := onto (fun c => if h : c ∈ S then y ⟨c, h⟩ else 0) S small
  exact ⟨seed, funext fun c => (eq c c.2).trans (dite_eq_left c.2)⟩

/-- **The mask can be written down in polynomial time.** -/
theorem exists_mask : ∃ M : ∀ n, Fin n × Fin n → Fin 10 → Fin (2 * (n + 1)),
    PTime enc M ∧ ∀ t, ∀ᶠ n in atTop, (law (mask (M n))).KWiseUniform t := by
  obtain ⟨p, hp, spec⟩ := PDec.exists_ptime_nat (e := enc) (b := fun n : ℕ => 2 * (n + 1))
    (p := fun n p => p.Prime ∧ n < p) (by polytime) (by polytime) fun n =>
      (Nat.exists_prime_lt_and_le_two_mul (n + 1) n.succ_ne_zero).imp fun _ h => ⟨h.2.2, h.1, Nat.lt_of_succ_lt h.2.1⟩
  have (n : ℕ) : NeZero (p n) := ⟨(spec n).2.1.ne_zero⟩
  -- Take the largest `t` for which the prime is large enough.
  obtain ⟨t, ht, grows⟩ :
      ∃ t : ℕ → ℕ, PTime enc t ∧ ∀ t₀, ∀ᶠ n in atTop, t₀ ≤ t n ∧ 2 ^ growthRate (t n) ^ (10 * (t n * t n)) ≤ n := by
    let Fits (n t : ℕ) := growthRate t ^ (10 * (t * t)) ≤ Nat.log 2 n
    refine ⟨fun n => Nat.findGreatest (Fits n) n, .findGreatest .self (.leBinary (by polytime) (by polytime)),
      fun t₀ => ?_⟩
    filter_upwards [eventually_gt_atTop t₀, eventually_ge_atTop (2 ^ growthRate t₀ ^ (10 * (t₀ * t₀)))] with n lt large
    have fits : Fits n t₀ := Nat.le_log_of_pow_le one_lt_two large
    exact ⟨Nat.le_findGreatest lt.le fits,
      Nat.pow_le_of_le_log (by omega) (Nat.findGreatest_spec (P := Fits n) lt.le fits)⟩
  let point (n : ℕ) (c : Fin n × Fin n) : ZMod (p n) × ZMod (p n) := (c.1.val, c.2.val)
  have evaluate (u : ∀ n, Fin 10 → Fin (t n) × Fin (t n) → ZMod (p n)) (hu : PTime enc u) : PTime enc fun n c j =>
      (⟨(monomials (t n) (point n c) ⬝ᵥ u n j).val, (ZMod.val_lt _).trans_le (spec n).1⟩ : Fin (2 * (n + 1))) := by
    simp only [dotProduct, monomials, point]
    polytime
  have coefficients : PTime enc fun n => coefficient (p n) (t n) :=
    .lam (.const _)
      (.lam (by polytime) (BTime.ptimeZMod (.powZMod (by polytime) (by polytime) (by polytime)) (by polytime)))
  refine ⟨_, evaluate _ coefficients, fun t₀ => ?_⟩
  filter_upwards [grows t₀] with n ⟨le, large⟩
  refine kWiseUniform_mask fun S nonempty small => ?_
  obtain ⟨j, _, inImage, alone⟩ := exists_unique_neighbour (spec n).2.1 (large.trans (spec n).2.2.le)
    (nonempty.image (point n)) (card_image_le.trans (small.trans le))
  obtain ⟨c, mem, rfl⟩ := mem_image.1 inImage
  refine ⟨j, c, mem, fun c' mem' shared => ?_⟩
  have same := alone _ (mem_image_of_mem _ mem') (ZMod.val_injective _ (congrArg Fin.val shared))
  have value (i : Fin n) : (i.val : ZMod (p n)).val = i := ZMod.val_natCast_of_lt (i.2.trans (spec n).2.2)
  simpa only [point, Prod.ext_iff, ← (ZMod.val_injective (p n)).eq_iff, value, Fin.val_inj] using same

end GoldreichFromLpn
