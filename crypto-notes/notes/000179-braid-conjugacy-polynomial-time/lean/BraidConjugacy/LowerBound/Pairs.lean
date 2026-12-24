import BraidConjugacy.LowerBound.Chain
import BraidConjugacy.Leaf.Core
import BraidConjugacy.Algorithms.Orbit

/-!
# The pairs are the only tubes

If the cycles have distinct odd prime lengths, then a tube with two strands from different places of the chain contains
a whole cycle. A cycle that is linked with it cannot lie outside, since the linking number `2` would be a multiple of an
odd prime. So the tube would contain everything. The braid is not a rotation outside its tubes either, because only
neighbouring cycles are linked. So it is pseudo-Anosov outside the pairs, a fact for which the paper quotes Penner.
-/

noncomputable section

namespace BraidConjugacy

open Finset

/-- The lengths `p 0, …, p (s - 1)` are at least three distinct odd primes. -/
structure OddPrimes (p : ℕ → ℕ) (s : ℕ) : Prop where
  prime (k : ℕ) : (p k).Prime
  odd (k : ℕ) : 2 < p k
  distinct : ∀ k < s, ∀ k' < s, p k = p k' → k = k'
  three : 3 ≤ s

/-- The word of the doubled chain. -/
def chainWord (p : ℕ → ℕ) (s : ℕ) : Word := doubled (altWord (chain p s))

/-- The strand `e` of the pair that is `r` steps along the cycle `k`. -/
def strandAt (p : ℕ → ℕ) (k r : ℕ) (e : Fin 2) : ℕ := 2 * (offset p k + r % p k) + e

/-- One of the two cycles of strands in the block `k`. -/
def strandCycle (p : ℕ → ℕ) (k : ℕ) (e : Fin 2) : Finset ℕ := (Ico (offset p k) (offset p k + p k)).image (2 * · + e)

variable {p : ℕ → ℕ} {d k k' r r' s x y : ℕ} {e e' : Fin 2} {A : Finset ℕ} {T : Frame} {a : F} {γ : Braid}

theorem mem_strandCycle : x ∈ strandCycle p k e ↔ offset p k ≤ x / 2 ∧ x / 2 < offset p k + p k ∧ x % 2 = e := by
  simp only [strandCycle, mem_image, mem_Ico]
  exact ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨x / 2, by omega⟩⟩

theorem card_strandCycle : #(strandCycle p k e) = p k := by
  rw [strandCycle, card_image_of_injective _ fun _ _ h => by omega, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem exists_strandAt_of_mem (h : x ∈ strandCycle p k e) : ∃ r, strandAt p k r e = x := by
  rw [mem_strandCycle] at h
  exact ⟨x / 2 - offset p k, by rw [strandAt, Nat.mod_eq_of_lt (by omega)]; omega⟩

theorem exists_strandAt (h : x < 2 * offset p s) : ∃ k < s, ∃ e r, strandAt p k r e = x := by
  induction s with
  | zero => simp [offset] at h
  | succ s ih =>
    rw [offset_succ] at h
    by_cases lt : x < 2 * offset p s
    · exact (ih lt).imp fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    · exact ⟨s, s.lt_succ_self, ⟨x % 2, by omega⟩, exists_strandAt_of_mem (mem_strandCycle.2 ⟨by omega, by omega, rfl⟩)⟩

theorem offset_add_le (h : k < k') : offset p k + p k ≤ offset p k' := offset_succ.ge.trans (offset_mono h)

/-- The iterates of a loop fill the outside of some tubes, which the braid permutes. -/
theorem exists_frame_of_iterates {n : ℕ} {f : Word} (hf : OnStrands 0 n f) (ha : Essential n a) :
    ∃ T : Frame, T.Valid n ∧ braid f ∈ T.preserving n ∧ turn n ∉ T.inside n ∧
      ∀ γ, γ ∈ T.inside n ↔ γ ∈ Br 0 n ∧ FixesIterates γ (braid f) a := by
  obtain ⟨c, rfl⟩ : ∃ c, loop c = a := ⟨([], a.toWord), by simp [loop, FreeGroup.mk_toWord]⟩
  have words := List.forall_mem_singleton.2 hf
  have loops : ∀ d ∈ [c], IsLoop n (loop d) := List.forall_mem_singleton.2 ha.toIsLoop
  have inside (γ : Braid) :
      γ ∈ (orbitFrame n [f] [c]).inside n ↔ γ ∈ Br 0 n ∧ FixesIterates γ (braid f) (loop c) := by
    rw [inside_orbitFrame words loops, mem_fixing, generated,
      show {β | ∃ g ∈ [f], braid g = β} = {braid f} by ext; simp [eq_comm]]
    simp [orbitOf, Set.mem_smul, loopsOf, Subgroup.mem_closure_singleton, FixesIterates]
  refine ⟨_, valid_orbitFrame words loops, Frame.mapsTubes_iff.2 ⟨hf.mem, ?_⟩,
    fun h => ha.lt_turn.ne' (by simpa using ((inside _).1 h).2 0), inside⟩
  have conj (t : ℤ) (γ : Braid) (h : γ ∈ (orbitFrame n [f] [c]).inside n) :
      braid f ^ t * γ * braid f ^ (-t) ∈ (orbitFrame n [f] [c]).inside n := by
    rw [inside] at h ⊢
    refine ⟨mul_mem (mul_mem (zpow_mem hf.mem _) h.1) (zpow_mem hf.mem _), fun k => ?_⟩
    rw [mul_smul, mul_smul, smul_smul (braid f ^ (-t)), ← zpow_add, h.2, smul_smul, ← zpow_add, add_neg_cancel_left]
  exact ⟨by simpa using conj 1, by simpa using conj (-1)⟩

namespace OddPrimes

variable (h : OddPrimes p s)
include h

theorem pos (k : ℕ) : 0 < p k := (h.prime k).pos

theorem onStrands : OnStrands 0 (2 * offset p s) (chainWord p s) :=
  (onStrands_altWord fun i mem => ⟨i.zero_le, lt_of_mem_chain h.pos mem⟩).doubled

theorem strandAt_mem (k r : ℕ) (e : Fin 2) : strandAt p k r e ∈ strandCycle p k e :=
  mem_image_of_mem _ (mem_Ico.2 ⟨Nat.le_add_right .., Nat.add_lt_add_left (Nat.mod_lt r (h.pos k)) _⟩)

theorem strandAt_lt (hk : k < s) (r : ℕ) (e : Fin 2) : strandAt p k r e < 2 * offset p s := by
  have := mem_strandCycle.1 (h.strandAt_mem k r e)
  have := offset_add_le (p := p) hk
  omega

theorem perm_pow (hk : k < s) (d r : ℕ) (e : Fin 2) :
    perm (braid (chainWord p s) ^ d) (strandAt p k r e) = strandAt p k (r + d) e := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih]
    refine ((doubles_doubled _).perm_eq _).trans ?_
    rw [← altBraid, show strandAt p k (r + d) e / 2 = offset p k + (r + d) % p k by unfold strandAt; omega,
      perm_chain h.pos hk (Nat.mod_lt _ (h.pos k)), Nat.mod_add_mod, strandAt, strandAt, add_assoc r]
    omega

theorem smul_strandCycle (hk : k < s) (d : ℕ) (e : Fin 2) :
    braid (chainWord p s) ^ d • strandCycle p k e = strandCycle p k e :=
  smul_strands_eq_self fun _ hx => by
    obtain ⟨r, rfl⟩ := exists_strandAt_of_mem hx
    rw [h.perm_pow hk]
    exact h.strandAt_mem ..

/-- Only neighbouring cycles are linked. -/
theorem linkSets_strandCycle (lt : k < k') (hk : k' < s) (e e' : Fin 2) :
    linkSets (braid (chainWord p s)) (strandCycle p k e) (strandCycle p k' e') =
      if k' = k + 1 then 2 * altSign (offset p k' - 1) else 0 := by
  have h₁ := offset_add_le (p := p) lt
  have h₂ := offset_add_le (p := p) hk
  have := h.pos k; have := h.pos k'
  have adjacent : k' = k + 1 ↔ offset p k' = offset p k + p k := by
    refine ⟨fun e => e ▸ offset_succ, fun e => not_not.1 fun ne => ?_⟩
    have le := offset_add_le (p := p) (show k + 1 < k' by omega)
    have := h.pos (k + 1)
    rw [offset_succ] at le
    omega
  have one (x : ℕ) (hx : x ∈ strandCycle p k e) (y : ℕ) (hy : y ∈ strandCycle p k' e') :
      link (braid (chainWord p s)) x y =
        if y = 2 * offset p k' + e' then
          if x = 2 * (offset p k' - 1) + e then 2 * altSign (offset p k' - 1) else 0 else 0 := by
    rw [mem_strandCycle] at hx hy
    refine ((doubles_doubled _).link_eq (by omega)).trans
      ((link_chain h.pos (k := k') (by omega) hy.1 (by omega)).trans ?_)
    clear adjacent
    split_ifs <;> omega
  rw [linkSets, sum_congr rfl fun x hx => (sum_congr rfl (one x hx)).trans
    ((sum_ite_eq' ..).trans (ite_eq_left (mem_strandCycle.2 (by omega)))), sum_ite_eq']
  exact if_congr (by rw [mem_strandCycle, adjacent]; omega) rfl rfl

variable (hT : T.Valid (2 * offset p s)) (hf : braid (chainWord p s) ∈ T.preserving (2 * offset p s))
  (proper : turn (2 * offset p s) ∉ T.inside (2 * offset p s)) (hA : A ∈ T.tubes)
include hT hf proper hA

/-- No tube stays in its place. -/
theorem smul_tube_ne : braid (chainWord p s) • A ≠ A := fun fixed => by
  -- Such a tube is a union of cycles.
  have whole {k : ℕ} (hk : k < s) (e : Fin 2) (x : ℕ) (hx : x ∈ strandCycle p k e) : x ∈ A ↔ strandAt p k 0 e ∈ A := by
    obtain ⟨r, rfl⟩ := exists_strandAt_of_mem hx
    clear hx
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [← ih, ← h.perm_pow hk 1, pow_one, ← perm_mem_smul (β := braid (chainWord p s)) (i := strandAt p k r e), fixed]
  -- With one cycle it contains the neighbouring ones, since an odd prime does not divide their linking number `2`.
  have spread {k k' : ℕ} {e : Fin 2} (hk : k < s) (hk' : k' < s) (next : k' = k + 1 ∨ k = k' + 1) (e' : Fin 2)
      (mem : strandAt p k 0 e ∈ A) : strandAt p k' 0 e' ∈ A := not_not.1 fun out => by
    have dvd := hT.card_dvd_linkSets hf hA (by simpa using h.smul_strandCycle hk 1 e)
      (by simpa using h.smul_strandCycle hk' 1 e') (fun x hx => (whole hk e x hx).2 mem)
      fun y hy => (whole hk' e' y hy).not.2 out
    have two : (linkSets (braid (chainWord p s)) (strandCycle p k e) (strandCycle p k' e')).natAbs = 2 := by
      rcases next with eq | eq
      · rw [h.linkSets_strandCycle (by omega) hk', ite_eq_left eq, Int.natAbs_mul, natAbs_altSign]; rfl
      · rw [linkSets_comm, h.linkSets_strandCycle (by omega) hk, ite_eq_left eq, Int.natAbs_mul, natAbs_altSign]; rfl
    rw [Int.natCast_dvd, two, card_strandCycle] at dvd
    have := Nat.le_of_dvd Nat.two_pos dvd
    have := h.odd k
    omega
  have all {k : ℕ} (hk : k < s) (e : Fin 2) : strandAt p k 0 e ∈ A ↔ strandAt p 1 0 0 ∈ A := by
    have := h.three
    induction k with
    | zero => exact ⟨spread hk (by omega) (.inl rfl) 0, spread (by omega) hk (.inr rfl) e⟩
    | succ k ih => exact .trans ⟨spread hk (by omega) (.inr rfl) e, spread (by omega) hk (.inl rfl) e⟩ (ih (by omega))
  have same {x : ℕ} (lt : x < 2 * offset p s) : x ∈ A ↔ strandAt p 1 0 0 ∈ A := by
    obtain ⟨k, hk, e, r, rfl⟩ := exists_strandAt lt
    rw [whole hk e _ (h.strandAt_mem ..), all hk]
  -- So it contains all the strands, and the full twist acts inside it.
  obtain ⟨x, hx⟩ := Frame.tube_nonempty hA
  have large : #(range (2 * offset p s)) ≤ #A :=
    card_le_card fun y hy => (same (mem_range.1 hy)).2 ((same (hT.lt_of_mem_tube hA hx)).1 hx)
  obtain ⟨lo, hi, block, rfl⟩ := Frame.mem_tubes.1 hA
  rw [card_range, card_smul_strands, Nat.card_Ico] at large
  have := hT.le_last hi block.hi_mem
  have := block.lt
  have inside := hT.conj_mem_inside block (Br_mono (by omega) (by omega) (turn_mem (2 * offset p s)))
  rw [← (commute_turn hT.onStrands.mem).eq, mul_inv_cancel_right] at inside
  exact proper inside

/-- A tube meets only one block, and has at most one strand of each of its two cycles. -/
theorem eq_of_mem_tube (hk : k < s) (hk' : k' < s) (hx : strandAt p k r e ∈ A) (hy : strandAt p k' r' e' ∈ A) :
    k = k' ∧ (e = e' → strandAt p k r e = strandAt p k' r' e') := by
  have stays {x d : ℕ} (a : x ∈ A) (b : perm (braid (chainWord p s) ^ d) x ∈ A) :
      braid (chainWord p s) ^ d • A = A :=
    Frame.tube_eq (Frame.MapsTubes.smul_mem_tubes (pow_mem hf d) hT hT hA) hA (perm_mem_smul.2 a) b
  -- The tube returns only after multiples of `p k` steps. Otherwise it would return after one step.
  have period {d : ℕ} (fixed : braid (chainWord p s) ^ d • A = A) : p k ∣ d := not_not.1 fun coprime => by
    obtain ⟨m, -, inverse⟩ :=
      Nat.exists_mul_mod_eq_one_of_coprime ((h.prime k).coprime_iff_not_dvd.2 coprime).symm (h.prime k).one_lt
    have multiple : braid (chainWord p s) ^ (d * m) • A = A :=
      pow_mul (braid _) d m ▸ (MulAction.stabilizer Braid A).pow_mem fixed m
    have next := (perm_mem_smul (β := braid (chainWord p s) ^ (d * m))).2 hx
    rw [multiple, h.perm_pow hk, strandAt, ← Nat.add_mod_mod, inverse, ← strandAt, ← h.perm_pow hk] at next
    exact h.smul_tube_ne hT hf proper hA (by simpa using stays hx next)
  obtain rfl : k = k' := h.distinct k hk k' hk' <| (Nat.prime_dvd_prime_iff_eq (h.prime k) (h.prime k')).1 <|
    period (stays hy (by rwa [h.perm_pow hk', strandAt, Nat.add_mod_right]))
  refine ⟨rfl, ?_⟩
  rintro rfl
  obtain ⟨d, distance⟩ := Nat.exists_eq_add_of_le ((Nat.le_mul_of_pos_left r (h.pos k)).trans (Nat.le_add_left _ r'))
  have later : strandAt p k r' e = strandAt p k (r + d) e := by
    rw [← distance, strandAt, strandAt, Nat.add_mul_mod_self_left]
  obtain ⟨m, rfl⟩ := period (d := d) (stays hx (by rwa [h.perm_pow hk, ← later]))
  rw [later, strandAt, strandAt, Nat.add_mul_mod_self_left]

end OddPrimes

/-- **The doubled chain has no periodic loop.** -/
theorem OddPrimes.not_periodic (h : OddPrimes p s) (ha : Essential (2 * offset p s) a) (t : ℤ) {q : ℕ} (pos : 0 < q) :
    (turn (2 * offset p s) ^ t * braid (chainWord p s) ^ q) • a ≠ a := fun fixed => by
  obtain ⟨T, hT, hf, proper, inside⟩ := exists_frame_of_iterates h.onStrands ha
  have mem := h.onStrands.mem
  have within := (inside _).2 ⟨mul_mem (zpow_mem (turn_mem _) t) (pow_mem mem q), fun k => by
    rw [smul_smul, ((((commute_turn mem).zpow_left t).mul_left ((Commute.refl _).pow_left q)).zpow_right k).eq,
      mul_smul, fixed]⟩
  -- This power acts inside the tubes, so it links the first cycle with no other.
  have unlinked {k : ℕ} (lt : 0 < k) (hk : k < s) :
      -t * (p 0 * (p k * link (fullTwist (2 * offset p s)) 0 1)) +
        q * (if k = 0 + 1 then 2 * altSign (offset p k - 1) else 0) = 0 := by
    have pure (t : ℤ) (C : Finset ℕ) : fullTwist (2 * offset p s) ^ t • C = C := smul_strands_eq_self (by simp)
    have first := fun d => h.smul_strandCycle (lt.trans hk) d 0
    have second := fun d => h.smul_strandCycle hk d 0
    rw [turn, inv_zpow'] at within
    have zero := hT.linkSets_inside (C := strandCycle p 0 0) (C' := strandCycle p k 0) within
      (by rw [mul_smul, first, pure]) (by rw [mul_smul, second, pure]) fun x hx y hy => by
        obtain ⟨r, rfl⟩ := exists_strandAt_of_mem hx
        obtain ⟨r', rfl⟩ := exists_strandAt_of_mem hy
        obtain ⟨A, hA, a⟩ := hT.exists_tube (h.strandAt_lt (lt.trans hk) r 0)
        exact ⟨A, hA, a, fun b => lt.ne (h.eq_of_mem_tube hT hf proper hA (lt.trans hk) hk a b).1⟩
    have twist : linkSets (fullTwist (2 * offset p s)) (strandCycle p 0 0) (strandCycle p k 0) = _ :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
        have := offset_add_le (p := p) lt
        have := offset_add_le (p := p) hk
        have := mem_strandCycle.1 hx
        have := mem_strandCycle.1 hy
        link_fullTwist (by omega) (by omega)
    rw [linkSets_mul _ (first q) (second q), linkSets_zpow (by simpa using pure 1 _) (by simpa using pure 1 _), twist,
      ← zpow_natCast, linkSets_zpow (by simpa using first 1) (by simpa using second 1),
      h.linkSets_strandCycle lt hk] at zero
    simpa only [sum_const, nsmul_eq_mul, card_strandCycle] using zero
  -- Full twists cannot cancel the linking with the second cycle without creating some with the third.
  have near := unlinked Nat.one_pos (Nat.lt_of_succ_lt h.three)
  have far : t = 0 ∨ link (fullTwist (2 * offset p s)) 0 1 = 0 := by
    simpa [(h.pos _).ne'] using unlinked Nat.two_pos h.three
  have sign (i : ℕ) : altSign i ≠ 0 := by have := natAbs_altSign i; omega
  rcases far with e | e <;> simp [e, pos.ne', sign] at near

/-- The frame whose tubes are the first `m` pairs. -/
def pairFrame (m : ℕ) : Frame := ([], (range (m + 1)).image (2 * ·))

theorem mem_pairFrame {m c : ℕ} : c ∈ (pairFrame m).2 ↔ c ≤ 2 * m ∧ c % 2 = 0 := by
  simp only [pairFrame, mem_image, mem_range]
  exact ⟨fun ⟨_, _⟩ => by omega, fun _ => ⟨c / 2, by omega⟩⟩

theorem valid_pairFrame (m : ℕ) : (pairFrame m).Valid (2 * m) :=
  ⟨onStrands_nil, mem_pairFrame.2 (by omega), mem_pairFrame.2 (by omega), fun _ h => (mem_pairFrame.1 h).1⟩

theorem perm_div_two {m : ℕ} (h : γ ∈ (pairFrame m).inside (2 * m)) (lt : x < 2 * m) : perm γ x / 2 = x / 2 := by
  have tube : Ico (2 * (x / 2)) (2 * (x / 2) + 2) ∈ (pairFrame m).tubes :=
    Frame.mem_tubes.2 ⟨2 * (x / 2), 2 * (x / 2) + 2, ⟨by omega, mem_pairFrame.2 (by omega), mem_pairFrame.2 (by omega),
      fun c hc => by have := mem_pairFrame.1 hc; omega⟩, one_smul _ _⟩
  have := mem_Ico.1 (Frame.smul_tube h tube ▸ (perm_mem_smul (β := γ) (i := x)).2 (mem_Ico.2 (by omega)))
  omega

/-- The twist of a pair fixes the iterates of the loop around the first pair under any doubled braid. -/
theorem Doubles.fixesIterates {β : Braid} (h : Doubles β γ) (j : ℕ) : FixesIterates (σ (2 * j)) γ (around 0 2) := by
  have powers (t : ℤ) : Doubles (β ^ t) (γ ^ t) := by
    induction t using Int.induction_on with
    | zero => simpa using h.mul h.inv
    | succ t ih => simpa only [zpow_add_one] using ih.mul h
    | pred t ih => simpa only [zpow_sub_one] using ih.mul h.inv
  intro t
  obtain ⟨j, rfl⟩ := (perm (β ^ t)).surjective j
  rw [smul_smul, ← (powers t).slide, mul_smul, σ_smul_around (by omega) (by omega)]

/-- **A braid that fixes the iterates of a loop of the core only twists the pairs.** -/
theorem OddPrimes.mem_inside_pairFrame (h : OddPrimes p s) (ha : Essential (2 * offset p s) a)
    (deep : a ∈ core (2 * offset p s) (braid (chainWord p s))) (hγ : γ ∈ Br 0 (2 * offset p s))
    (fixes : FixesIterates γ (braid (chainWord p s)) a) : γ ∈ (pairFrame (offset p s)).inside (2 * offset p s) := by
  obtain ⟨T, hT, hf, proper, inside⟩ := exists_frame_of_iterates h.onStrands ha
  have large := offset_add_le (p := p) (show 0 < s by have := h.three; omega)
  have := h.odd 0
  -- The twists of the pairs fix the core, so each pair lies in a tube.
  have le : (pairFrame (offset p s)).inside (2 * offset p s) ≤ T.inside (2 * offset p s) :=
    (valid_pairFrame _).inside_le_iff.2 fun i lt cut => by
      obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by rw [mem_pairFrame] at cut; omega⟩
      have mem : σ (2 * j) ∈ Br 0 (2 * offset p s) := σ_mem_Br (Nat.zero_le _) (by omega)
      simpa [pairFrame] using (inside _).2 ⟨mem, fun k => zpow_smul_mem_core h.onStrands.mem deep k _ mem (around 0 2)
        (essential_around Nat.two_pos (by omega) (by omega)) ((doubles_doubled _).fixesIterates j)⟩
  -- A tube has at most one strand of each parity, so there are as many tubes as pairs.
  have thin (A : Finset ℕ) (hA : A ∈ T.tubes) : #A ≤ #(range 2) :=
    card_le_card_of_injOn (· % 2) (fun x _ => mem_range.2 (Nat.mod_lt x Nat.two_pos)) fun x hx y hy parity => by
      obtain ⟨k, hk, e, r, rfl⟩ := exists_strandAt (hT.lt_of_mem_tube hA hx)
      obtain ⟨k', hk', e', r', rfl⟩ := exists_strandAt (hT.lt_of_mem_tube hA hy)
      exact (h.eq_of_mem_tube hT hf proper hA hk hk' hx hy).2 (by simp only [strandAt] at parity; omega)
  have many := sum_le_sum thin
  rw [hT.sum_card_tubes, sum_const, card_range, smul_eq_mul] at many
  rw [(valid_pairFrame _).inside_eq_of_card_le hT le (card_image_le.trans (by rw [card_range, ← hT.card_tubes]; omega))]
  exact (inside γ).2 ⟨hγ, fixes⟩

end BraidConjugacy
