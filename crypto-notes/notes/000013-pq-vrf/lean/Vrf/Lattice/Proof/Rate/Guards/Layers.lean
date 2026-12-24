import Vrf.Lattice.Proof.Rate.Guards.Check
import Vrf.Lattice.Proof.Moves.Message
import Vrf.Lattice.Proof.Claims.Count
/-! # The guards of one layer of Fan, of the binding rows and of the values -/
noncomputable section
namespace Vrf.Lattice.Rate.Guards
open Classical Common Vrf.Leftover Finset
open scoped ENNReal
variable {P : Params} {good : Drawn P → State P → Prop} {δ : ℝ≥0∞} {others : Drawn P → Drawn P}

theorem sum_odds {T τ : ℕ} (hτ : 0 < τ) (c : Fin T → ℤ) : ∑ j ∈ range τ, odds (low c) j τ ≤ oddCount c := by
  have : ∑ j ∈ range τ, odds (low c) j τ = #{n : Fin 256 | low c n % 2 = 1} := by
    rw [card_eq_sum_card_fiberwise (f := fun n : Fin 256 => n.val % τ) (t := range τ) fun n _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ hτ))]
    refine sum_congr rfl fun j hj => ?_
    rw [odds, filter_filter, Nat.mod_eq_of_lt (mem_range.1 hj)]
    simp only [and_comm]
  rw [this, oddCount, ← card_map Fin.valEmbedding, ← card_map (Fin.valEmbedding (n := T))]
  refine card_le_card fun n hn => ?_
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hn
  replace ha := (mem_filter.1 ha).2
  rw [low, Digest.Poly.of_apply] at ha
  split_ifs at ha with h
  · exact mem_map.2 ⟨⟨a, h⟩, mem_filter.2 ⟨mem_univ _, Int.odd_iff.2 ha⟩, rfl⟩
  · omega
theorem val_mod {q : ℕ} [NeZero q] (x : ℤ) : ((((x % q : ℤ) : ZMod q)).val : ℤ) = x % q := by
  rw [ZMod.val_intCast, Int.emod_emod]
theorem sum_div {ι : Type} (s : Finset ι) (a : ι → ℕ) (q : ℝ≥0∞) : ∑ i ∈ s, (a i : ℝ≥0∞) / q = (∑ i ∈ s, a i : ℕ) / q := by
  simp only [div_eq_mul_inv, ← sum_mul, Nat.cast_sum]
theorem mul_div_le {a b N : ℕ} (q : ℝ≥0∞) (h : a * b ≤ N) : a * ((b : ℝ≥0∞) / q) ≤ N / q := by
  rw [← mul_div_assoc, ← Nat.cast_mul]; exact ENNReal.div_le_div_right (by exact_mod_cast h) _

theorem fan_check {q Δ p τ r n n' : ℕ} [NeZero q] (hq : q = p * Δ + 1) (hΔ : 0 < Δ) (h : r * τ ∣ 256)
    (K : Drawn P → Layer r n n') (z : Drawn P → State P → ℕ → Lattice.Vec n') (hg : ∀ u, good (others u) = good u)
    (H : ∀ j < τ, ∀ a i k, Inner ⊤ δ others (fun _ => ()) fun u y => (fanPhase q τ (K u) (low y.1) (z u y) j a i k : ZMod q)) :
    Check good ((512 * n * (r * τ) : ℕ) * δ) (fun u _ y => ¬ FanGuard q Δ p τ (K u) (low y.1) (z u y))
      fun c => (256 * n * ((r * (2 * p + 1) + 2 * Δ) * oddCount c + r * τ) : ℕ) / q := by
  have p0 : 0 < r * τ := Nat.pos_of_dvd_of_pos h (by norm_num)
  have hτ : 0 < τ := Nat.pos_of_mul_pos_left p0
  have one := Check.some (range τ) fun j hj => Check.any (ι := Fin r × Fin n × Fin 256) fun x =>
    Check.of (H j (mem_range.1 hj) x.1 x.2.1 x.2.2) hg (fun _ c g => ¬ Keeps ((g.val : ℤ) % Δ) (odds (low c) j τ) Δ)
      fun _ _ c g => (mean_top g fun g => ind (¬ Keeps ((g.val : ℤ) % Δ) (odds (low c) j τ) Δ)).trans_le (rest_share hq hΔ _)
  have l (j) (hj : j < r * τ) (k : Fin 256) : k.val / τ % r < r ∧ k.val - k.val / τ % r * τ + j / τ * τ < 256 := by
    have := k.2; generalize k.val = k at this; clear * - h hj this; open Moves in strides h
  have two := Check.some univ fun (j : Fin (r * τ)) _ => Check.any (ι := Fin n × Fin 256) fun x =>
    Check.of (H (j % τ) (Nat.mod_lt _ hτ) ⟨_, (l j j.2 x.2).1⟩ x.1 ⟨_, (l j j.2 x.2).2⟩) hg
      (fun _ c g => ¬ Keeps ((g.val : ℤ) / Δ) (odds (low c) j (r * τ)) p)
      fun _ _ c g => (mean_top g fun g => ind (¬ Keeps ((g.val : ℤ) / Δ) (odds (low c) j (r * τ)) p)).trans_le (floor_share hq hΔ _)
  refine (one.or two).mono (le_of_eq ?_) (fun u _ y f => ?_) fun c => ?_
  · simp; ring
  · simp only [FanGuard, not_and_or, not_forall] at f
    rcases f with ⟨j, hj, a, i, k, f⟩ | ⟨j, hj, i, k, f⟩
    · exact .inl ⟨j, mem_range.2 hj, (a, i, k), by rwa [fanPhase, coef, Digest.Poly.of_apply, val_mod]⟩
    · refine .inr ⟨⟨j, hj⟩, mem_univ _, (i, k), ?_⟩
      rw [fanLayer, sum_shift_part h _ _ _ ⟨_, (l j hj k).1⟩ rfl, at'_of_lt _ (l j hj k).2] at f
      rwa [fanPhase, coef, Digest.Poly.of_apply, val_mod]
  · rw [← mul_sum, ← mul_sum, sum_div, sum_div, Fin.sum_univ_eq_sum_range fun j => 2 * odds (low c) j (r * τ) * Δ + 1, mul_add (256 * n), add_mul, mul_add (256 * n), add_assoc, Nat.cast_add, ENNReal.add_div]
    have a := sum_odds hτ c
    have b := sum_odds p0 c
    refine add_le_add (mul_div_le _ ?_) (mul_div_le _ ?_)
    · rw [← sum_mul]; simp only [Fintype.card_prod, Fintype.card_fin]
      calc _ ≤ r * (n * 256) * (oddCount c * (2 * p + 1)) := by gcongr
        _ = _ := by ring
    · rw [sum_add_distrib, ← sum_mul, ← mul_sum]; simp only [Fintype.card_prod, Fintype.card_fin, sum_const, card_range, smul_eq_mul]
      calc _ ≤ n * 256 * (2 * oddCount c * Δ + r * τ * 1) := by gcongr
        _ = _ := by ring

theorem sum_parity {T : ℕ} (c : Fin T → ℤ) : ∑ j, (c j % 2).toNat = oddCount c := by
  rw [oddCount, card_filter]
  exact sum_congr rfl fun j _ => by rcases Int.emod_two_eq (c j) with h | h <;> simp [Int.odd_iff, h]
theorem bind_check [NeZero P.q] (hP : P.Sized) (K : Drawn P → Binding P) (z : Drawn P → State P → ℕ → Lattice.Vec P.n6)
    (hg : ∀ u, good (others u) = good u)
    (H : ∀ (j : Fin P.T) i k, Inner ⊤ δ others (fun _ => ()) fun u y => (bindPhase (K u) (y.1 j) (z u y j) i k : ZMod P.q)) :
    Check good ((P.T * (256 * P.bind) : ℕ) * δ)
      (fun u _ y => ∃ j : Fin P.T, ¬ ∀ i k, Keeps (bindPhase (K u) (y.1 j) (z u y j) i k % P.Δ) (y.1 j % 2) P.Δ)
      fun c => (256 * P.bind * (2 * P.p + 1) * oddCount c : ℕ) / P.q := by
  have one := Check.some univ fun j _ => Check.any (ι := Fin P.bind × Fin 256) fun x =>
    Check.of (H j x.1 x.2) hg (fun _ c g => ¬ Keeps ((g.val : ℤ) % P.Δ) (c j % 2).toNat P.Δ)
      fun _ _ c g => (mean_top g fun g => ind (¬ Keeps ((g.val : ℤ) % P.Δ) (c j % 2).toNat P.Δ)).trans_le
        (rest_share hP.prime.1 (by unfold Params.Δ; positivity) _)
  refine one.mono (le_of_eq ?_) (fun u _ y f => ?_) fun c => ?_
  · simp; ring
  · simp only [not_forall] at f
    obtain ⟨j, i, k, f⟩ := f
    refine ⟨j, mem_univ _, (i, k), ?_⟩
    rwa [Int.toNat_of_nonneg (by omega), bindPhase, coef, Digest.Poly.of_apply, val_mod]
  · rw [← mul_sum, sum_div, ← sum_mul, sum_parity]
    exact mul_div_le _ (le_of_eq (by simp; ring))

/-- Under an admissible claim U is even and G·U divides Q. -/
theorem unit_split (hP : P.Sized) {claim : Bytes} (k : ClaimOk P claim) :
    ∃ N V, P.unit claim.length = 2 * V ∧ P.Q = N * (P.G * (2 * V)) := by
  obtain ⟨k1, k2, k3⟩ := k
  have l := Moves.places_lt hP k2
  have f : Claims.Fits P := ⟨hP.value.2.1, by omega, hP.value.2.2.2.2.1.le⟩
  have m : 0 < P.m := Nat.pos_of_dvd_of_pos hP.value.2.1 (by norm_num)
  have g : P.logG ≤ P.places claim.length := by
    by_contra n
    refine Claims.never f k2 ?_ (unpack (P.places claim.length) claim 0) ?_
    · calc _ ≤ 2 ^ P.logG := Nat.pow_le_pow_right two_pos (by omega)
        _ = 1 * P.G * 1 * 1 := by simp [Params.G]
        _ ≤ _ := by gcongr; exacts [one_le_two, by decide, Nat.one_le_two_pow]
    · simpa [Claims.ClearAt, centres] using k3 ⟨0, m⟩
  refine ⟨2 ^ (P.places claim.length - P.logG), 2 ^ (P.logQ - P.places claim.length - 1), ?_, ?_⟩
  · rw [Moves.unit_eq hP k2, ← pow_succ']; congr 1; omega
  · rw [Params.Q, Params.G, ← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
theorem value_check (hP : P.Sized) (z : Drawn P → State P → ℕ → Lattice.Vec P.n6) (hg : ∀ u, good (others u) = good u)
    (H : ∀ (j : Fin P.T) i, Inner (multiples 2 _) δ others (fun _ => ()) fun u y => (dot P u.2.2 (z u y j) i : ZMod P.Q)) :
    Check good ((P.T * P.m : ℕ) * δ) (fun u claim y => let U : ℤ := P.unit claim.length
      ∃ j : Fin P.T, ¬ ∀ i, Keeps (valuePhase u.2.2 claim (y.1 j) (z u y j) i % (P.G * U)) (y.1 j % 2 * (U / 2)) (P.G * U))
      fun c => (P.m * oddCount c : ℕ) / P.G := by
  have one := Check.some univ fun j _ => Check.any (ι := Fin P.m) fun i =>
    Check.of (w := fun c => ((c j % 2).toNat : ℕ) / P.G) (H j i) hg (fun claim c g => let U : ℤ := P.unit claim.length
      ¬ Keeps (((g.val : ℤ) - c j * centres P claim i) % P.Q % (P.G * U)) (c j % 2 * (U / 2)) (P.G * U)) fun claim k c g => by
        obtain ⟨N, V, hU, hQ⟩ := unit_split hP k
        have h0 : 0 < N * (P.G * (2 * V)) := hQ ▸ Nat.pos_of_neZero P.Q
        rcases Int.emod_two_eq (c j) with h | h
        · refine (mean_le _ fun x _ => (ind_neg ?_).le).trans zero_le
          have : (0 : ℤ) < P.G * P.unit claim.length := by rw [hU]; exact_mod_cast Nat.pos_of_mul_pos_left h0
          simpa [Keeps, h] using ⟨Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩
        · have := value_share hQ g (c j * centres P claim i)
          simpa [h, hU] using this
  refine one.mono (le_of_eq ?_) (fun u _ y f => ?_) fun c => ?_
  · simp [mul_assoc]
  · simp only [not_forall] at f
    obtain ⟨j, i, f⟩ := f
    refine ⟨j, mem_univ _, i, ?_⟩
    rwa [dot, val_mod]
  · rw [← mul_sum, sum_div, sum_parity]
    exact mul_div_le _ (by simp)
end Vrf.Lattice.Rate.Guards
