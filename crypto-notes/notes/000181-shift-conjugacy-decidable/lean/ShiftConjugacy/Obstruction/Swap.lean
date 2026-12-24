import ShiftConjugacy.Obstruction.Graphs
import ShiftConjugacy.Obstruction.Involutions
/-!
# Swapping parallel edges has sign-gyration number 0

This is the compatibility condition of Boyle and Krieger, and the reason for combining sign and gyration as we do. For
example, swapping the symbols 0 and 1 exchanges the two fixed points, and turns the orbit of 01 by half a turn.

Let the swap turn h_j orbits of length j and exchange p_j pairs of them. Among the paths that it moves, as many return
to themselves after j steps as return swapped. This gives h_2j = h_j + p_j, so h_k = p_{k/2} + p_{k/4} + ⋯.
-/
namespace ShiftConjugacy.SignGyration
open Finset Classical SymbolicDynamics.FullShift

/-! ## Sums over divisors -/

/-- By Möbius inversion, a sequence is determined by its sums over divisors. -/
theorem eq_of_sum_divisors {u v : ℕ → ℕ} (h : ∀ j : ℕ, 0 < j → ∑ d ∈ j.divisors, u d = ∑ d ∈ j.divisors, v d) {j : ℕ}
    (hj : 0 < j) : u j = v j := by
  have invert (w : ℕ → ℕ) := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := fun d => (w d : ℤ)) (g := fun j => ∑ d ∈ j.divisors, (v d : ℤ))).1
  exact Int.natCast_inj.1 ((invert u (mod_cast h) j hj).symm.trans (invert v (fun _ _ => rfl) j hj))

theorem sum_divisors_two_mul {u : ℕ → ℕ} (odd : ∀ d, ¬ 2 ∣ d → u d = 0) (j : ℕ) :
    ∑ d ∈ (2 * j).divisors, u d = ∑ d ∈ j.divisors, u (2 * d) := by
  have double (d : ℕ) : 2 * d ∈ (2 * j).divisors ↔ d ∈ j.divisors := by simp [Nat.mul_dvd_mul_iff_left]
  refine (sum_of_injOn (2 * ·) (mul_right_injective₀ two_ne_zero).injOn (fun d => (double d).2)
    (fun d hd out => odd d ?_) fun _ _ => rfl).symm
  rintro ⟨d, rfl⟩
  exact out ⟨d, (double d).1 hd, rfl⟩

/-- If h_2j = h_j + p_j, and h_j = 0 for odd j, then h_k = p_{k/2} + p_{k/4} + ⋯. -/
theorem eq_sum_halves {h p : ℕ → ℕ} (odd : ∀ j, ¬ 2 ∣ j → h j = 0) (even : ∀ j, 0 < j → h (2 * j) = h j + p j) {k K : ℕ}
    (hk : 0 < k) (hK : k / 2 < K) : h k = ∑ j ∈ range K, if ∃ i, k = 2 ^ (i + 1) * j then p j else 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases two : 2 ∣ k
    · obtain ⟨m, rfl⟩ := two
      have : p m = ∑ j ∈ range K, if m = j then p j else 0 := by rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega))]
      rw [even m (by omega), ih m (by omega) (by omega) (by omega), this, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have double (i : ℕ) : 2 ^ (i + 1) * j = 2 * (2 ^ i * j) := by ring
      by_cases e : m = j
      · rw [ite_eq_left e, ite_eq_right, ite_eq_left ⟨0, by omega⟩, zero_add]
        rintro ⟨i, hi⟩
        have := Nat.le_mul_of_pos_left j (Nat.two_pow_pos i)
        rw [double] at hi
        omega
      · rw [ite_eq_right e, add_zero]
        refine if_congr ⟨fun ⟨i, hi⟩ => ⟨i + 1, by rw [double, hi]⟩, ?_⟩ rfl rfl
        rintro ⟨_ | i, hi⟩
        · omega
        · exact ⟨i, by rw [double] at hi; omega⟩
    · rw [odd k two, sum_eq_zero fun j _ => ite_eq_right fun ⟨i, hi⟩ => two ⟨2 ^ i * j, by rw [hi]; ring⟩]

/-! ## Counting the paths that are moved -/

variable {E : Type} [Edges E] {G : Finset E} {x : ℤ → E} {j : ℕ} {π : E → E}

/-- The paths with period `j`, which need not be the least. -/
noncomputable def periodic (G : Finset E) (j : ℕ) : Finset (ℤ → E) := j.divisors.biUnion (cycles G)

theorem mem_periodic (hj : 0 < j) : x ∈ periodic G j ↔ IsPath G x ∧ shift (j : ℤ) x = x := by
  simp only [periodic, mem_biUnion, Nat.mem_divisors, and_iff_left hj.ne', mem_cycles]
  exact ⟨fun ⟨d, hd, h, p⟩ => ⟨h, p.dvd_iff.2 hd⟩,
    fun ⟨h, e⟩ => (exists_period hj e).imp fun d p => ⟨p.dvd_iff.1 e, h, p⟩⟩

theorem card_periodic (Q : (ℤ → E) → Prop) [DecidablePred Q] :
    #((periodic G j).filter Q) = ∑ d ∈ j.divisors, #((cycles G d).filter Q) := by
  simp only [card_filter]
  exact sum_biUnion fun d _ d' _ ne => disjoint_left.2 fun x h h' => ne ((mem_cycles.1 h).2.unique (mem_cycles.1 h').2)

/-- `π` exchanges some edges of `G` with parallel ones. -/
structure IsSwap (G : Finset E) (π : E → E) : Prop where
  mem : ∀ {e}, e ∈ G → π e ∈ G
  parallel : ∀ e, Parallel (π e) e
  twice : Function.Involutive π

/-- Applies `π` in every other stretch of `j` steps. -/
def twist (π : E → E) (j : ℕ) (x : ℤ → E) (s : ℤ) : E := if s / j % 2 = 0 then x s else π (x s)

omit [Edges E] in
theorem twist_comp (x : ℤ → E) : twist π j (π ∘ x) = π ∘ twist π j x := funext fun s => by
  simp only [twist, Function.comp]; split_ifs <;> rfl

namespace IsSwap
variable (hπ : IsSwap G π)
include hπ

theorem isInvolution (j : ℕ) : IsInvolution (cycles G j) (π ∘ ·) := by
  have twice (x : ℤ → E) : π ∘ π ∘ x = x := funext fun s => hπ.twice _
  refine ⟨fun {x} hx => ?_, fun _ _ => rfl, twice⟩
  obtain ⟨path, period⟩ := mem_cycles.1 hx
  refine mem_cycles.2 ⟨path.parallel fun s => ⟨hπ.mem (path s).1, hπ.parallel _⟩, ?_⟩
  exact (period_congr (x := x) (y := π ∘ x) fun i => hπ.twice.injective.comp_left.eq_iff (a := shift i x)).2 period

theorem twist_twist (x : ℤ → E) : twist π j (twist π j x) = x := funext fun s => by
  simp only [twist]; split_ifs <;> simp [hπ.twice _]

theorem isPath_twist (h : IsPath G x) : IsPath G (twist π j x) := h.parallel fun s => by
  rw [twist]
  split_ifs
  exacts [⟨(h s).1, rfl, rfl⟩, ⟨hπ.mem (h s).1, hπ.parallel _⟩]

theorem shift_twist (hj : 0 < j) (x : ℤ → E) :
    shift (j : ℤ) (twist π j x) = π ∘ twist π j (shift (j : ℤ) x) := by
  funext s
  have next : (j + s) / j = s / j + 1 := by simpa [add_comm] using Int.add_mul_ediv_right s 1 (c := j) (by omega)
  simp only [twist, shift, Function.comp, next]
  split_ifs <;> first | omega | simp [hπ.twice _]

/-- Twisting matches the paths that return after `j` steps with those that return swapped. -/
theorem card_return_swapped (hj : 0 < j) : #((periodic G j).filter fun x => π ∘ x ≠ x) =
    #((periodic G (2 * j)).filter fun x => π ∘ x ≠ x ∧ shift (j : ℤ) x = π ∘ x) := by
  have moved {x} (h : π ∘ x ≠ x) : π ∘ twist π j x ≠ twist π j x := fun e =>
    h (by rw [← hπ.twist_twist (j := j) (π ∘ x), twist_comp, e, hπ.twist_twist])
  have twice : ∀ x : ℤ → E, π ∘ π ∘ x = x := (hπ.isInvolution j).twice
  refine card_bij' (fun x _ => twist π j x) (fun x _ => twist π j x) (fun x => ?_) (fun x => ?_)
    (fun x _ => hπ.twist_twist x) (fun x _ => hπ.twist_twist x) <;>
    simp only [mem_filter, mem_periodic hj, mem_periodic (show 0 < 2 * j by omega)]
  · rintro ⟨⟨path, returns⟩, ne⟩
    have swapped : shift (j : ℤ) (twist π j x) = π ∘ twist π j x := by rw [hπ.shift_twist hj, returns]
    refine ⟨⟨hπ.isPath_twist path, ?_⟩, moved ne, swapped⟩
    rw [two_mul, Nat.cast_add, shift_add, swapped]
    exact (congrArg (π ∘ ·) swapped).trans (twice _)
  · rintro ⟨⟨path, -⟩, ne, swapped⟩
    exact ⟨⟨hπ.isPath_twist path, by rw [hπ.shift_twist hj, swapped, twist_comp, twice]⟩, moved ne⟩

/-- A turned path with period 2j returns after j steps, either as it was or swapped. -/
theorem card_turned_two_mul (hj : 0 < j) : #((periodic G (2 * j)).filter (Turned (π ∘ ·))) =
    #((periodic G j).filter (Turned (π ∘ ·))) + #((periodic G j).filter fun x => π ∘ x ≠ x) := by
  have hj' : 0 < 2 * j := by omega
  rw [hπ.card_return_swapped hj, ← card_union_of_disjoint]
  · refine congrArg _ (Finset.ext fun x => ?_)
    simp only [mem_union, mem_filter, mem_periodic hj, mem_periodic hj']
    constructor
    · rintro ⟨⟨path, e⟩, t⟩
      obtain ⟨d, p⟩ := exists_period hj' e
      obtain ⟨even, half⟩ := t.half (hπ.isInvolution d) p
      generalize d / 2 = n at even half
      subst even
      obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left Nat.two_pos (p.dvd_iff.1 e)
      -- The j steps are an even or an odd number of half turns.
      obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' c
      · exact .inl ⟨⟨path, p.dvd_iff.2 ⟨c, by ring⟩⟩, t⟩
      · refine .inr ⟨⟨path, e⟩, t.1, ?_⟩
        rw [show n * (2 * c + 1) = 2 * n * c + n by ring, Nat.cast_add, shift_add, p.dvd_iff.2 ⟨c, rfl⟩, ← half]
    · rintro (⟨⟨path, e⟩, t⟩ | ⟨h, ne, e⟩)
      · exact ⟨⟨path, shift_of_dvd e (Int.natCast_dvd_natCast.2 (dvd_mul_left j 2))⟩, t⟩
      · exact ⟨h, ne, _, e.symm⟩
  · refine disjoint_left.2 fun x h h' => ?_
    simp only [mem_filter, mem_periodic hj] at h h'
    exact h'.2.1 (h'.2.2.symm.trans h.1.2)

/-! ## The compatibility condition -/

variable {L : Type} [LinearOrder L] {f : (ℤ → E) → ℤ → L}

/-- The recursion h_2j = h_j + p_j. -/
theorem turns_two_mul (hf : ∀ j, Reads j (cycles G j) f) (j : ℕ) (hj : 0 < j) :
    turns (2 * j) (cycles G (2 * j)) f (π ∘ ·) =
      turns j (cycles G j) f (π ∘ ·) + exchanges j (cycles G j) f (π ∘ ·) := by
  have hτ := hπ.isInvolution
  let h j := turns j (cycles G j) f (π ∘ ·)
  let p j := exchanges j (cycles G j) f (π ∘ ·)
  have odd j (hj : ¬ 2 ∣ j) : h j = 0 := turns_of_odd (hf j) (hτ j) hj
  -- Summed over the divisors of j, this is the count of paths above.
  have points : 2 * j * h (2 * j) = j * h j + j * (h j + 2 * p j) := by
    refine eq_of_sum_divisors (u := fun j => 2 * j * h (2 * j)) (v := fun j => j * h j + j * (h j + 2 * p j))
      (fun j hj => ?_) hj
    have count := hπ.card_turned_two_mul hj
    simp only [card_periodic, fun d => card_turned (hf d) (hτ d), fun d => card_moved (hf d) (hτ d)] at count
    rw [← sum_divisors_two_mul (u := fun d => d * h d) (fun d hd => by simp [odd d hd]), sum_add_distrib]
    exact count
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 * j by omega) (points.trans (show _ = 2 * j * (h j + p j) by ring))

/-- **A swap has sign-gyration number 0.** Each exchanged pair of orbits of length k/2, k/4, … contributes half a turn
to the sign, and another to the gyration. -/
theorem signGyration_eq_zero (hf : ∀ j, Reads j (cycles G j) f) (k : ℕ) :
    signGyration k (cycles G) f (f ∘ (π ∘ ·)) = 0 := by
  have hτ := hπ.isInvolution
  let h j := turns j (cycles G j) f (π ∘ ·)
  let p j := exchanges j (cycles G j) f (π ∘ ·)
  have odd j (hj : ¬ 2 ∣ j) : h j = 0 := turns_of_odd (hf j) (hτ j) hj
  have even : ∀ j, 0 < j → h (2 * j) = h j + p j := hπ.turns_two_mul hf
  have turned : gyration k (cycles G k) f (f ∘ (π ∘ ·)) = ∑ j ∈ range (k / 2 + 1), p j • halfTurns j k := by
    rw [gyration_involution (hf k) (hτ k)]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [halfTurns]
    change h k • _ = _
    rw [eq_sum_halves odd even hk (Nat.lt_succ_self _), sum_smul]
    exact sum_congr rfl fun j _ => by unfold halfTurns; split_ifs <;> simp
  rw [signGyration, turned, ← sum_add_distrib]
  exact sum_eq_zero fun j _ => by
    rw [sign_involution (hf j) (hτ j) (halfTurns_add_self j k), ← smul_add, halfTurns_add_self, smul_zero]

end IsSwap
end ShiftConjugacy.SignGyration
