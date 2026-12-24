import Shared.LinearAlgebra.Definitions.Growth

/-! # Limits of rounded logarithms and roots, and slowly growing functions -/

open Filter Topology Asymptotics Real

theorem Nat.tendsto_log_atTop {b : ℕ} (hb : 1 < b) : Tendsto (Nat.log b) atTop atTop :=
  tendsto_atTop_atTop.2 fun k => ⟨b ^ k, fun _ h => Nat.le_log_of_pow_le hb h⟩

theorem Nat.tendsto_clog_atTop {b : ℕ} (hb : 1 < b) : Tendsto (Nat.clog b) atTop atTop :=
  tendsto_atTop_mono (Nat.log_le_clog b) (Nat.tendsto_log_atTop hb)

theorem Nat.tendsto_sqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 fun k => ⟨k * k, fun _ h => Nat.le_sqrt.2 h⟩

/-- Every power of the logarithm grows more slowly than every positive power. -/
theorem isLittleO_log_pow_rpow_atTop (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (fun x => log x ^ k) =o[atTop] fun x => x ^ s := by
  simpa only [rpow_natCast] using isLittleO_log_rpow_rpow_atTop k hs

/-- If each of countably many properties holds for all large `n`, then the first `k(n)` of them hold at `n`, for some
`k(n)` that tends to infinity. This turns "for every `δ > 0`" into "for some `δ(n) = o(1)`". -/
theorem Filter.exists_tendsto_atTop_forall_lt {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ ∀ n, ∀ j < k n, P j n := by
  classical
  choose N hN using fun j => eventually_atTop.1 (h j)
  have ex (n : ℕ) : ∃ j, n < N j + j := ⟨n + 1, by omega⟩
  refine ⟨fun n => Nat.find (ex n), fun a b hab => Nat.find_min' _ (hab.trans_lt (Nat.find_spec (ex b))),
    tendsto_atTop.2 fun K => ?_, fun n j hj => hN j n ?_⟩
  · filter_upwards [eventually_ge_atTop (∑ j ∈ Finset.range K, (N j + j))] with n hn
    by_contra hK
    have := Finset.single_le_sum (f := fun j => N j + j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (not_le.1 hK))
    exact (Nat.find_spec (ex n)).not_ge (this.trans hn)
  · have := Nat.find_min (ex n) hj
    omega
