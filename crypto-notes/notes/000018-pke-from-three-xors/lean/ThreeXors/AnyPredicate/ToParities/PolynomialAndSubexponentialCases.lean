import ThreeXors.AnyPredicate.ToParities.TranslatingPredicateAssumptions
import ThreeXors.Statements.AnyPredicate
import ThreeXors.ThreeObjects.InvertingToDistinguishing.HypergraphsAsStrings
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PolynomialAndSubexponentialHardness
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SortingByPositions

/-! # From one key length to all

Given the steps at one key length, a predicate with non-constant mean that hides the key or looks uniform makes some
noisy parity pseudorandom, in the polynomial and the subexponential case (`predicate_gives_parities_of_steps`). For
parities this reduces search to decision (`search_gives_decision_of_steps`). So whatever follows from pseudorandom noisy
parities also follows from noisy and from one-way predicates (`parities_suffice_of_steps`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- The assumption T makes the key hard to find in the sense that `HiddenKeyGivesSums` needs, at all large key lengths
and after a polynomial loss in size. Here T depends on a class L of sizes, and L u j allows size 2^j for keys of 2^u
bits. -/
def ImpliesHardToFind {k b : ℕ} (P : V k → Fin (b + 1) → F2) (d : ℕ) (T : (ℕ → ℕ → Prop) → Prop) : Prop :=
  ∃ c, ∀ L, T L → ∃ N, ∀ u ≥ N, ∀ j, L u (j + c * u) →
    KeyHardToFind P u (2 ^ (u + u / d)) (2 ^ j) (1 - 1 / 2 ^ 2 ^ (u / (20 * d * (k + 1))))

/-- Such an assumption gives pseudorandom noisy parities, since both the polynomial and the subexponential case absorb a
polynomial loss in size. -/
theorem gives_of_impliesHardToFind (hf : HiddenKeyGivesSums) (hl : SumsAreParities) {k b r d : ℕ} {T' N : Type}
    [Finite T'] [Nonempty T'] [Finite N] [Nonempty N] {P : V k → Fin (b + 1) → F2} {e : Fin (r + 1) ↪ Fin k}
    {g : F2 → T' → F2} {ν : N → F2} (hd : 0 < d) (rd : Reads P) (pj : Proj P e g ν)
    (lt : ((unif N).pr fun n => ν n = 1) < 1 / 2) {T : (ℕ → ℕ → Prop) → Prop} (h : ImpliesHardToFind P d T) :
    Gives (r + 1) d T := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨c, h⟩ := h
  obtain ⟨u₀, hf⟩ := hf k r d _ T' N P e g ν hd rd pj
  obtain ⟨a', b', ab, fl⟩ := hl (r + 1) (60 * d) N ν lt
  -- Chain the reductions at each large length, for any class L' of sizes that lies polynomially below L.
  have go (L L' : ℕ → ℕ → Prop) (t : T L) (N' : ℕ) (up : ∀ u ≥ N', ∀ j, L' u j → L u (j + (C + c) * u)) :
      NoisyParity.ParitiesPseudorandom (60 * d * (r + 1)) (4 * d) a' (b' + 1) L' := by
    obtain ⟨N₁, h⟩ := h L t
    refine ⟨u₀ + N₁ + N',
      fun u hu j hj => fools_of_samplesPseudorandom (fl u _ _ _ (hf u (by omega) j (h u (by omega) _ ?_)))⟩
    rw [add_assoc, ← Nat.add_mul]
    exact up u (by omega) j hj
  refine ⟨a', b' + 1, by omega, fun t j => go _ _ (t (j + (C + c))) 0 fun u _ i hi => ?_, fun s s0 t => ?_⟩
  -- The polynomial case.
  · show _ ≤ (j + (C + c)) * u
    rw [Nat.add_mul j]
    exact Nat.add_le_add_right hi _
  -- The subexponential case.
  · obtain ⟨N', up⟩ := AnyPredicate.subexponential_absorbs_polynomial (C + c) s s0
    exact go _ _ t N' up

theorem keyHardToFind_mono {k u M s : ℕ} {T : Type} [Finite T] [Nonempty T] {P : V k → T → F2} {p q : ℝ}
    (h : KeyHardToFind P u M s p) (l : p ≤ q) : KeyHardToFind P u M s q :=
  fun A hA => (h A hA).trans l

/-- Failing with probability 2^-a implies failing with probability 2^(-2^v), for a ≤ 2^v. -/
theorem success_bound_le_of_le_two_pow {a v : ℕ} (h : a ≤ 2 ^ v) : (1 : ℝ) - 1 / 2 ^ a ≤ 1 - 1 / 2 ^ 2 ^ v :=
  sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)) 1

variable {k b d : ℕ}

/-- The search assumption with the failure probability of `rare` is just what the reduction needs. -/
theorem impliesHardToFind_keyHidden (P : V k → Fin (b + 1) → F2) : ImpliesHardToFind P d (KeyHidden P d (rare k d)) :=
  ⟨0, fun L ⟨N, H⟩ => ⟨N, fun u hu j hj => by
  rw [zero_mul, add_zero] at hj
  exact keyHardToFind_mono (hardToFind_of_keyHidden P _ (H u hu j hj)) (le_of_eq (by unfold rare; push_cast; rfl))⟩⟩

/-- The search assumption with failure probability 1/2 is stronger than needed. -/
theorem impliesHardToFind_keyHidden_half (P : V k → Fin (b + 1) → F2) :
    ImpliesHardToFind P d (KeyHidden P d fun _ => 2) := ⟨0, fun L ⟨N, H⟩ => ⟨N, fun u hu j hj => by
  rw [zero_mul, add_zero] at hj
  exact keyHardToFind_mono (hardToFind_of_keyHidden P 2 (H u hu j hj))
    (le_trans (le_of_eq (by norm_num)) (success_bound_le_of_le_two_pow (a := 1) (Nat.two_pow_pos _)))⟩⟩

/-- So is one-wayness of Goldreich's function. -/
theorem impliesHardToFind_oneWay (Q : V k → F2) :
    ImpliesHardToFind (fun z (_ : Fin (0 + 1)) => Q z) d (ThreeXors.GoldreichOneWay Q d) := ⟨0, fun L H => by
  obtain ⟨N, H⟩ := AnyPredicate.one_way_from_strings k d Q L H
  refine ⟨N, fun u hu j hj => ?_⟩
  rw [zero_mul, add_zero] at hj
  exact keyHardToFind_mono (find_inv Q (H u hu j hj))
    (le_trans (le_of_eq (by norm_num)) (success_bound_le_of_le_two_pow (a := 1) (Nat.two_pow_pos _)))⟩

/-- So is the decision assumption, because pseudorandom samples hide the key. -/
theorem impliesHardToFind_looksUniform (ht : PseudorandomnessHidesKey) (P : V k → Fin (b + 1) → F2) (hd : 0 < d)
    (rd : Reads P) : ImpliesHardToFind P d (LooksUniform P d) := by
  obtain ⟨c, ht⟩ := ht
  refine ⟨3 * c + 1, fun L ⟨N, H⟩ => ?_⟩
  -- For large u there are enough samples for the test.
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (4 * k + 12) * Nat.card (Fin (b + 1)) ^ 4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 20 * d * (k + 1) := ⟨_, rfl⟩
  have D0 : 0 < D := hD ▸ Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.succ_pos _)
  rw [← hD]
  refine ⟨N + Z * d + 2 * D + k + 7, fun u hu j hj => ?_⟩
  have z1 : Z ≤ u / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
  have z2 : 2 ≤ u / D := (Nat.le_div_iff_mul_le D0).2 (by omega)
  have z3 : u / d ≤ u := Nat.div_le_self _ _
  -- The test adds only polynomially many gates.
  have sz : 2 ^ j + 2 ^ (c * (2 * u) + c) + 1 ≤ 2 ^ (j + (3 * c + 1) * u) := by
    have b1 : c ≤ c * u := Nat.le_mul_of_pos_right _ (by omega)
    have e1 : (3 * c + 1) * u = 3 * (c * u) + u := by ring
    have e2 : c * (2 * u) = 2 * (c * u) := by ring
    rw [e1, e2]
    generalize c * u = p at b1
    have a1 : 2 ^ j ≤ 2 ^ (j + 3 * p) := Nat.pow_le_pow_right two_pos (by omega)
    have a2 : 2 ^ (2 * p + c) ≤ 2 ^ (j + 3 * p) := Nat.pow_le_pow_right two_pos (by omega)
    have a3 := Nat.two_pow_pos (j + 3 * p)
    exact raise_exponent _ (absorb_factor 2 (c := 4) (x := j + 3 * p) (by omega))
  -- So the key is missed with probability at least 1/8, which is more than needed.
  refine keyHardToFind_mono (ht u k _ _ (2 * u) _ P rd (by omega) (by omega) (by omega)
    (Nat.pow_le_pow_right two_pos (by omega)) ?_
    (samplesPseudorandom_of_looksUniform P fun C ⟨s, l, hC⟩ => H u (by omega) _ hj C ⟨s, l.trans sz, hC⟩))
    (le_trans (le_of_eq (by norm_num)) (success_bound_le_of_le_two_pow (a := 3) ?_))
  · rw [← hZ, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (le_two_pow_of_le z1)
  · exact le_trans (by decide) (Nat.pow_le_pow_right two_pos z2)

/-- A predicate with non-constant mean has one length r of parity that serves for every assumption under which its key
is hard to find. -/
theorem exists_parity_for_all_assumptions (h4 : PredicateContainsParity) (hf : HiddenKeyGivesSums)
    (hl : SumsAreParities) (P : V k → Fin (b + 1) → F2) (hd : 0 < d) (rd : Reads P) :
    ∃ r, 0 < r ∧ r ≤ k ∧ ∀ T, ImpliesHardToFind P d T → Gives r d T := by
  obtain ⟨r, e, T', N, _, _, _, _, g, ν, pj, lt⟩ := h4 k _ P rd
  refine ⟨r + 1, Nat.succ_pos _, ?_, fun T h => gives_of_impliesHardToFind hf hl hd rd pj lt h⟩
  have := Fintype.card_le_of_injective e e.injective
  rwa [Fintype.card_fin, Fintype.card_fin] at this

theorem noise_rate_lt_half {a : ℕ} (h : 2 * a < b + 1) : ((unif (Fin (b + 1))).pr fun n => nz a b n = 1) < 1 / 2 := by
  have c : #{n : Fin (b + 1) | nz a b n = 1} ≤ a := by
    rw [← card_image_of_injective _ Fin.val_injective]
    refine le_trans (card_le_card fun i hi => ?_) (card_range a).le
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hi
    refine mem_range.2 (by_contra fun l => ?_)
    have t := (mem_filter.1 hn).2
    unfold nz at t
    rw [ite_eq_right l] at t
    exact absurd t (by decide)
  rw [pr_unif, Fintype.card_fin, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast (show _ * 2 < b + 1 by omega)

/-- A non-constant predicate plus noise of rate below 1/2 has non-constant mean. -/
theorem reads_add_noise {a : ℕ} (h : 2 * a < b + 1) (Q : V k → F2) (v : ∃ z z', Q z ≠ Q z') :
    Reads fun z t => Q z + nz a b t := by
  have l := noise_rate_lt_half h
  have n := Law.pr_not (unif (Fin (b + 1))) fun n => nz a b n = 1
  have n1 (v : F2) : (1 + v = 1) = ¬v = 1 := by rcases F2.eq_zero_or_one v with rfl | rfl <;> decide
  obtain ⟨z, z', ne⟩ := v
  refine ⟨z, z', fun e => ?_⟩
  unfold mean at e
  rcases F2.eq_zero_or_one (Q z) with p | p <;> rcases F2.eq_zero_or_one (Q z') with q | q
  · exact ne (p.trans q.symm)
  · simp only [p, q, zero_add, n1] at e; linarith
  · simp only [p, q, zero_add, n1] at e; linarith
  · exact ne (p.trans q.symm)

/-- Both the search and the decision assumption make the key hard to find, so both give noisy parities. -/
theorem predicate_gives_parities_of_steps (h4 : PredicateContainsParity) (hf : HiddenKeyGivesSums)
    (hl : SumsAreParities) (ht : PseudorandomnessHidesKey) : PredicateGivesParities := fun k b d P hd v => by
  rcases b with _ | b
  · obtain ⟨z, z', n⟩ := v
    exact absurd (congrArg (ThreeXors.prob (List.finRange 0)) (funext fun c : Fin 0 => c.elim0)) n
  · obtain ⟨r, r0, rk, h⟩ := exists_parity_for_all_assumptions h4 hf hl P hd (reads_of_varies v)
    exact ⟨r, r0, rk, h _ (impliesHardToFind_keyHidden P),
      h _ (impliesHardToFind_looksUniform ht P hd (reads_of_varies v))⟩

/-- A noisy parity projects to itself, so the reduction applies to it with all of its inputs. -/
theorem search_gives_decision_of_steps (hf : HiddenKeyGivesSums) (hl : SumsAreParities) : SearchGivesDecision :=
  fun k d a b k0 hd ab => by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : @Eq (V (r + 1) → Fin (b + 1) → F2) (noisy (ThreeXors.sum (r + 1)) a (b + 1)) (par (r + 1) (nz a b)) :=
    funext fun z => funext fun t => congrArg (fun s : F2 => s + nz a b t) (ThreeXors.Split.sum_eq _ z)
  have rd : Reads (par (r + 1) (nz a b)) := reads_add_noise ab (fun z => ∑ i, z i) ⟨0, Fin.cons 1 0, by
    show ∑ i, (0 : V (r + 1)) i ≠ ∑ i, (Fin.cons 1 0 : V (r + 1)) i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact fun h => absurd
      (add_right_cancel (show (0 : F2) + ∑ _i : Fin r, (0 : F2) = 1 + ∑ _i : Fin r, (0 : F2) from h)) (by decide)⟩
  have pj : Proj (par (r + 1) (nz a b)) ⟨fun i => i, fun _ _ h => h⟩ (fun y (_ : F2) => y) (nz a b) := fun z => by
    refine Eq.trans ?_ ((pr_unif_snd (Ξ := V (r + 1)) fun w : Fin (b + 1) × F2 => par (r + 1) (nz a b) z w.1 = 1).trans
      (pr_unif_fst (Ξ := F2) fun t => par (r + 1) (nz a b) z t = 1))
    exact congrArg _
      (funext fun w => congrArg (fun y => par (r + 1) (nz a b) y w.2.1 = 1) (funext fun i => ite_eq_left ⟨i, rfl⟩))
  have g := gives_of_impliesHardToFind hf hl hd rd pj (noise_rate_lt_half ab) (impliesHardToFind_keyHidden _)
  rw [← e] at g
  exact g

/-- Each of the assumptions gives noisy parities. A one-way predicate cannot be constant, so that case needs no
condition on the predicate. -/
theorem parities_suffice_of_steps (h4 : PredicateContainsParity) (hf : HiddenKeyGivesSums) (hl : SumsAreParities)
    (ht : PseudorandomnessHidesKey) : ParitiesSuffice := fun A X S => by
  -- An assumption that gives noisy parities gives A and X.
  have fin {r d : ℕ} {T : (ℕ → ℕ → Prop) → Prop} (hd : 0 < d) (h : Gives r d T) : ThreeXors.InBothCases A X T := by
    obtain ⟨a, b, ab, p, s⟩ := h
    have t := S (60 * d * r) (4 * d) a b (by omega) ab
    exact ⟨fun h => t.1 (p h), fun s' s0 h => t.2 (2 * s') (by omega) (s s' s0 h)⟩
  refine ⟨fun k b d P hd v => ?_, fun k d a b Q hd ab v => ?_, fun k d Q hd => ?_⟩
  -- A randomized predicate.
  · obtain ⟨r, _, _, h, h'⟩ := predicate_gives_parities_of_steps h4 hf hl ht k b d P hd v
    exact ⟨fin hd h, fin hd h'⟩
  -- A non-constant predicate plus noise.
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨r, _, _, h⟩ := exists_parity_for_all_assumptions h4 hf hl (d := d) _ hd (reads_add_noise ab Q v)
    exact fin hd (h _ (impliesHardToFind_keyHidden_half _))
  -- A one-way predicate. Some argument matters to it, so its mean is not constant.
  · have rd (L : ℕ → ℕ → Prop) (l : ∀ u, L u 0) (h : ThreeXors.GoldreichOneWay Q d L) :
        ThreeXors.InBothCases A X (ThreeXors.GoldreichOneWay Q d) := by
      obtain ⟨N, H⟩ := AnyPredicate.one_way_from_strings k d Q L h
      obtain ⟨i, w, ne⟩ := AnyPredicate.argument_matters_of_one_way (H N le_rfl 0 (l N))
      have e : (fun (z : V k) (t : Fin (0 + 1)) => (show F2 from Q z) + nz 0 0 t) = fun z _ => Q z :=
        funext fun z => funext fun t => (congrArg _ (ite_eq_right (Nat.not_lt_zero _))).trans (add_zero _)
      have r := reads_add_noise (a := 0) (b := 0) (by decide) Q ⟨_, _, ne⟩
      obtain ⟨r, _, _, g⟩ := exists_parity_for_all_assumptions h4 hf hl (d := d) _ hd ((congrArg Reads e).mp r)
      exact fin hd (g _ (impliesHardToFind_oneWay Q))
    exact ⟨fun h => (rd (ThreeXors.polynomialSize 0) (fun _ => Nat.zero_le _) (h 0)).1 h,
      fun s s0 h => (rd (ThreeXors.subexponentialSize s) (fun _ => Nat.zero_le _) h).2 s s0 h⟩

end NoisyPredicate
