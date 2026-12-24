import BraidConjugacy.LowerBound.Pairs
import BraidConjugacy.LowerBound.Centralizer

/-!
# Some marking needs a long conjugator

The second braid of the example marks one pair in each cycle by a half twist, where the paper takes a full twist. The
powers of the first braid move the marks along the cycles, and reach as many markings as the product of the primes. Two
conjugators that agree outside the tubes reach the same marking. Up to powers of the first braid there are only
polynomially many conjugators, and high powers stretch loops too much, so small conjugators reach few markings.
-/

noncomputable section

namespace BraidConjugacy

open Finset

/-- The half twists of the pairs that are `t` steps along their cycles. -/
def marking (p : ℕ → ℕ) (s t : ℕ) : Word := (List.range s).map fun k => (2 * (offset p k + t % p k), true)

variable {p : ℕ → ℕ} {s t x : ℕ}

theorem braid_marking_succ : braid (marking p (s + 1) t) = braid (marking p s t) * σ (2 * (offset p s + t % p s)) := by
  simp [marking, List.range_succ, braid_cons]

theorem onStrands_marking (pos : ∀ k, 0 < p k) (t : ℕ) : OnStrands 0 (2 * offset p s) (marking p s t) :=
  List.forall_mem_map.2 fun k hk => by
    dsimp only
    have := offset_add_le (p := p) (List.mem_range.1 hk)
    have := Nat.mod_lt t (pos k)
    omega

/-- The permutation of a marking moves exactly the strands of the marked pairs. -/
theorem perm_marking_ne (pos : ∀ k, 0 < p k) :
    perm (braid (marking p s t)) x ≠ x ↔ ∃ k < s, x / 2 = offset p k + t % p k := by
  induction s with
  | zero => simp [marking]
  | succ s ih =>
    rw [braid_marking_succ, map_mul, Equiv.Perm.mul_apply, perm_σ, Nat.exists_lt_succ_right, ← ih, Equiv.swap_apply_def]
    clear ih
    split_ifs
    · rw [perm_of_outside (onStrands_marking pos t).mem (.inr (by omega))]; omega
    · rw [perm_of_outside (onStrands_marking pos t).mem (.inr (by omega))]; omega
    · omega

/-- Every marking is reached by a power of the chain. -/
theorem pow_mul_marking (pos : ∀ k, 0 < p k) (t : ℕ) :
    braid (chainWord p s) ^ t * braid (marking p s 0) = braid (marking p s t) * braid (chainWord p s) ^ t := by
  have step (t k : ℕ) (hk : k ≤ s) :
      braid (chainWord p s) * braid (marking p k t) = braid (marking p k (t + 1)) * braid (chainWord p s) := by
    induction k with
    | zero => simp [marking]
    | succ k ih =>
      have slide := (doubles_doubled (altWord (chain p s))).slide (offset p k + t % p k)
      rw [← altBraid, perm_chain pos hk (Nat.mod_lt _ (pos k)), Nat.mod_add_mod] at slide
      rw [braid_marking_succ, braid_marking_succ]
      exact SemiconjBy.mul_right (ih (by omega)) slide
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ']; exact SemiconjBy.mul_left (step t s le_rfl) ih

/-- A conjugator takes the strands that one braid moves to those that the other moves. -/
theorem perm_ne_of_conj {φ β γ : Braid} (h : φ * β = γ * φ) (x : ℕ) : perm γ (perm φ x) ≠ perm φ x ↔ perm β x ≠ x := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← h, map_mul, Equiv.Perm.mul_apply, (perm φ).injective.ne_iff]

/-- Further straight strands do not help, because they can be deleted from a conjugator. -/
theorem OddPrimes.exists_conjugator_within (h : OddPrimes p s) {φ : Braid} {K : ℕ} (gentle : Gentle K φ)
    (comm : Commute φ (braid (chainWord p s))) (conj : φ * braid (marking p s 0) = braid (marking p s t) * φ) :
    ∃ ψ, (ψ ∈ Br 0 (2 * offset p s) ∧ Gentle K ψ ∧ Commute ψ (braid (chainWord p s))) ∧
      ψ * braid (marking p s 0) = braid (marking p s t) * ψ := by
  have keeps : φ • range (2 * offset p s) = range (2 * offset p s) := smul_strands_eq_self fun x hx => by
    obtain ⟨k, hk, e, r, rfl⟩ := exists_strandAt (mem_range.1 hx)
    refine mem_range.2 (not_le.1 fun out => (perm_ne_of_conj comm.eq _).2 (fun fixed => ?_)
      (perm_of_outside h.onStrands.mem (.inr out)))
    rw [← pow_one (braid _), h.perm_pow hk, strandAt, strandAt] at fixed
    have := Nat.sub_mod_eq_zero_of_mod_eq (show (r + 1) % p k = r % p k by omega)
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (h.prime k).one_lt] at this
    omega
  have deleted {β γ : Braid} (hβ : β ∈ Br 0 (2 * offset p s)) (hγ : γ ∈ Br 0 (2 * offset p s)) (e : φ * β = γ * φ) :
      delete (range (2 * offset p s)) φ * β = γ * delete (range (2 * offset p s)) φ := by
    simpa only [delete_mul, keeps, smul_range hβ, delete_range hβ, delete_range hγ] using
      congrArg (delete (range (2 * offset p s))) e
  exact ⟨_, ⟨by simpa using delete_mem (range (2 * offset p s)) φ, gentle.delete _,
    deleted h.onStrands.mem h.onStrands.mem comm.eq⟩,
    deleted (onStrands_marking h.pos 0).mem (onStrands_marking h.pos t).mem conj⟩

theorem OddPrimes.length_chainWord_le (h : OddPrimes p s) : (chainWord p s).length ≤ 8 * offset p s := by
  have := length_chain_le h.pos s
  rw [chainWord, length_doubled, altWord, List.length_map]
  omega

theorem OddPrimes.le_offset (h : OddPrimes p s) : s ≤ offset p s := by
  simpa [offset] using sum_le_sum (s := range s) (f := fun _ => 1) (g := p) fun k _ => h.pos k

/-- The Chinese remainder theorem. -/
theorem OddPrimes.modEq_prod (h : OddPrimes p s) {i j : ℕ} (same : ∀ k < s, i % p k = j % p k) :
    i ≡ j [MOD ∏ k ∈ range s, p k] :=
  (Nat.modEq_list_map_prod_iff <| List.nodup_range.pairwise_of_forall_ne fun k hk k' hk' ne =>
    (Nat.coprime_primes (h.prime k) (h.prime k')).2 <|
      mt (h.distinct k (List.mem_range.1 hk) k' (List.mem_range.1 hk')) ne).2 fun k hk => same k (List.mem_range.1 hk)

/-- Outside the tubes, a braid that stretches loops only a little cannot undo a high power of the chain. -/
theorem OddPrimes.le_of_mem_inside (h : OddPrimes p s) {δ : Braid} {K m : ℕ} {t : ℤ} (hδ : δ ∈ Br 0 (2 * offset p s))
    (gentle : Gentle K δ) (inside : turn (2 * offset p s) ^ t * δ * braid (chainWord p s) ^ m ∈
      (pairFrame (offset p s)).inside (2 * offset p s)) : m ≤ K + 3 := by
  have := h.le_offset; have := h.three; have := h.odd 0
  have fixed := (Frame.mem_inside.1 inside).2 4 (mem_pairFrame.2 (by omega))
  rw [pairFrame, braid_nil, one_smul, mul_smul, mul_smul, turns_smul_comm hδ, smul_eq_iff_eq_inv_smul] at fixed
  have short := gentle.inv_smul (around 0 4)
  have mem : around 0 4 ∈ Fr 0 (2 * offset p s) := around_mem_Fr le_rfl (by omega)
  -- Full twists only conjugate a loop.
  obtain ⟨c, e⟩ : ∃ c, braid (chainWord p s) ^ m • around 0 4 = c * δ⁻¹ • around 0 4 * c⁻¹ := by
    obtain ⟨k, rfl | rfl⟩ := t.eq_nat_or_neg
    · rw [← fixed, zpow_natCast, turn_pow_smul (smul_mem_Fr (pow_mem h.onStrands.mem m) mem)]
      exact ⟨around 0 (2 * offset p s) ^ k, by simp [mul_assoc]⟩
    · rw [zpow_neg, inv_smul_eq_iff, zpow_natCast, turn_pow_smul (smul_mem_Fr (inv_mem hδ) mem)] at fixed
      exact ⟨(around 0 (2 * offset p s) ^ k)⁻¹, by rw [fixed, inv_inv]⟩
  have long := two_pow_le_norm_of_doubled (w := chain p s) (mem_chain (by omega) (by omega))
    (mem_chain (by omega) (by omega)) e
  rw [show (around 0 4).norm = 4 from congrArg List.length toWord_around] at short
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (long.trans (by rw [pow_add]; omega))

/-- **If every marking has a conjugator that stretches loops by at most `2 ^ K`, then the product of the primes is
polynomial in `n` and `K`.** -/
theorem prod_le_of_gentle_conjugators : ∃ e, ∀ (p : ℕ → ℕ) (s n K : ℕ), OddPrimes p s → 2 * offset p s ≤ n →
    (∀ t, ∃ φ, Gentle K φ ∧ Commute φ (braid (chainWord p s)) ∧ φ * braid (marking p s 0) = braid (marking p s t) * φ) →
    ∏ k ∈ range s, p k ≤ (5 * n + 2) ^ e * (K + K + 4) := by
  obtain ⟨e, few⟩ := few_symmetries
  refine ⟨e, fun p s n K h le all => not_lt.1 fun many => ?_⟩
  choose φ hφ conj using fun t => let ⟨_, gentle, comm, conj⟩ := all t; h.exists_conjugator_within gentle comm conj
  have := h.length_chainWord_le; have := h.le_offset; have := h.three
  obtain ⟨i, hi, j, hj, ne, a, deep, ha, t, m, fixes⟩ := few _ _ _ _ _ φ (by omega) h.onStrands
    (fun _ ha t _ => h.not_periodic ha t) (fun i _ => ⟨(hφ i).1, (hφ i).2.2⟩) (by omega) (by omega) many
  have mem := mul_mem (inv_mem (hφ j).1) (hφ i).1
  have inside := h.mem_inside_pairFrame ha deep
    (mul_mem (mul_mem (zpow_mem (turn_mem _) t) mem) (pow_mem h.onStrands.mem _)) fixes
  -- The two conjugators are too gentle to differ by a high power of the chain, so they agree outside the pairs.
  obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun pos => by
    have := (Nat.le_mul_of_pos_right _ pos).trans (h.le_of_mem_inside mem ((hφ j).2.1.inv.mul (hφ i).2.1) inside)
    omega
  rw [mul_zero, pow_zero, mul_one] at inside
  refine ne ((h.modEq_prod fun k hk => ?_).eq_of_lt_of_lt hi hj)
  -- Follow a strand that `i` marks back to the first marking, and from there to the marking `j`.
  obtain ⟨x, hx⟩ := (perm (φ i)).surjective (2 * (offset p k + i % p k))
  obtain ⟨m, hm, first⟩ := (perm_marking_ne h.pos).1
    ((perm_ne_of_conj (conj i) x).1 ((perm_marking_ne h.pos).2 ⟨k, hk, by omega⟩))
  have pair := perm_div_two (x := x) inside
    (by have := offset_add_le (p := p) hm; have := Nat.mod_lt 0 (h.pos m); omega)
  obtain ⟨k', -, marked⟩ := (perm_marking_ne h.pos).1
    ((perm_ne_of_conj (conj j) _).2 ((perm_marking_ne h.pos).2 ⟨m, hm, pair.trans first⟩))
  rw [show perm (φ j) (perm (turn (2 * offset p s) ^ t * ((φ j)⁻¹ * φ i)) x) = perm (φ i) x by simp [turn],
    hx] at marked
  have := Nat.mod_lt i (h.pos k); have := Nat.mod_lt j (h.pos k')
  rcases lt_trichotomy k k' with lt | rfl | lt
  · have := offset_add_le (p := p) lt; omega
  · omega
  · have := offset_add_le (p := p) lt; omega

end BraidConjugacy
