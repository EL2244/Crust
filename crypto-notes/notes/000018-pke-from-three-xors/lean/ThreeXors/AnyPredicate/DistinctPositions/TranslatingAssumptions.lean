import ThreeXors.AnyPredicate.DistinctPositions.SearchAndDecision
import ThreeXors.AnyPredicate.ToParities.TranslatingPredicateAssumptions
import ThreeXors.Background.Probability.UniformPairsAndRestrictions

/-! # Translating the assumptions for distinct positions

At key lengths that are powers of two, the assumptions `KeyHidden` and `OneWay` of the working definitions imply
`KeyHardToFindDistinct` (`hardToFindDistinct_of_keyHidden`, `hardToFindDistinct_of_oneWay`), and `LooksUniform` implies
`PseudorandomDistinct` (`pseudorandomDistinct_of_looksUniform`). The translated circuits read only the first M samples.
One-wayness also forces the predicate to be non-constant.

The main theorem does not need this file. -/

open scoped Classical

namespace ThreeXors.Bridge
open ThreeXors

theorem pairs_map {α α' β : Type} (l : List α) (f : α → α') (k : List β) :
    pairs (l.map f) k = (pairs l k).map fun p => (f p.1, p.2) := by
  unfold pairs
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext a; rw [List.map_map]; rfl

end ThreeXors.Bridge

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)
open ThreeXors.Split
variable {u k b m M S : ℕ}

section
open ThreeXors.Bridge

theorem tuples_map {α β : Type} (l : List α) (f : α → β) :
    ∀ n, ThreeXors.tuples (l.map f) n = (ThreeXors.tuples l n).map fun g i => f (g i)
  | 0 => congrArg (fun x => [x]) (funext nofun)
  | n + 1 => by
    show (ThreeXors.tuples (l.map f) n).flatMap (fun g => (l.map f).map (ThreeXors.snoc g)) =
      ((ThreeXors.tuples l n).flatMap fun g => l.map (ThreeXors.snoc g)).map _
    rw [tuples_map l f n, List.flatMap_map, List.map_flatMap]
    congr 1; funext g
    rw [List.map_map, List.map_map]
    congr 1; funext a; funext i
    show (if h : i.val < n then f (g ⟨i, h⟩) else f a) = f (if h : i.val < n then g ⟨i, h⟩ else a)
    split <;> rfl

/-- Drawing tuples from the image of a list is drawing them from the list and applying the map. -/
theorem prob_tuples_of_mapped_list {α β γ : Type} (l : List β) (f : β → α) (t : List γ) (E : (Fin M → α) × γ → Prop) :
    ThreeXors.prob (ThreeXors.pairs (ThreeXors.tuples (l.map f) M) t) E =
      ThreeXors.prob (ThreeXors.pairs (ThreeXors.tuples l M) t) fun p => E (fun i => f (p.1 i), p.2) := by
  rw [tuples_map, pairs_map, prob_map]

/-- Filtering a list that has every element once gives such a list for the subtype. -/
theorem exists_full_list_of_subtype {α : Type} {L : List α} (full : ThreeXors.Full L) (P : α → Prop) (b : α → Bool)
    (hb : ∀ a, b a = true ↔ P a) :
    ∃ l : List {a // P a}, ThreeXors.Full l ∧ L.filter b = l.map Subtype.val := by
  have H : ∀ w ∈ L.filter b, P w := fun w hw => (hb w).1 (List.mem_filter.1 hw).2
  have e : ((L.filter b).pmap (fun w h => (⟨w, h⟩ : {a // P a})) H).map Subtype.val = L.filter b := by
    rw [List.map_pmap]
    exact List.pmap_eq_self.2 (fun _ _ => rfl)
  refine ⟨_, ⟨?_, fun a => ?_⟩, e.symm⟩
  · have n : (L.filter b).Nodup := full.1.filter _
    rw [← e] at n
    exact (List.pairwise_map.1 n).imp fun h x => h (congrArg Subtype.val x)
  · have m : a.1 ∈ L.filter b := List.mem_filter.2 ⟨full.2 _, (hb _).2 a.2⟩
    rw [← e] at m
    obtain ⟨c, hc, x⟩ := List.mem_map.1 m
    exact (Subtype.ext x : c = a) ▸ hc

end

/-- The u binary digits of a position. -/
def bitsOf (u : ℕ) (j : Fin (2 ^ u)) : V u := fun t => if j.1.testBit t.1 then 1 else 0

theorem position_digits_bijective : Function.Bijective (bitsOf u) := by
  refine (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun j j' e => Fin.ext (Nat.eq_of_testBit_eq fun t => ?_), by simp⟩
  by_cases h : t < u
  · have w : (if j.1.testBit t then (1 : F2) else 0) = if j'.1.testBit t then 1 else 0 := congrFun e ⟨t, h⟩
    revert w
    cases j.1.testBit t <;> cases j'.1.testBit t <;> decide
  · have l : 2 ^ u ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le j.2 l), Nat.testBit_lt_two_pow (lt_of_lt_of_le j'.2 l)]

/-- Identifies positions as numbers with positions as strings of u bits. -/
def positionDigitsEquiv (u : ℕ) : Fin (2 ^ u) ≃ V u := Equiv.ofBijective (bitsOf u) position_digits_bijective

/-- A tuple of distinct positions, with the positions written as numbers. -/
def edgeOfTuple (a : DistinctTuple u k) : Fin k → Fin (2 ^ u) := fun l => (positionDigitsEquiv u).symm (a.1 l)

/-- The list `edges` has each tuple of distinct positions once. -/
theorem edges_eq_map_edgeOfTuple :
    ∃ l : List (DistinctTuple u k), ThreeXors.Full l ∧ edges (2 ^ u) k = l.map edgeOfTuple := by
  have f : ThreeXors.Full (List.finRange (2 ^ u)) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  obtain ⟨l, fl, e⟩ := exists_full_list_of_subtype (f.tuples k) (fun a => Function.Injective a)
    (fun S => decide (∀ i j, S i = S j → i = j))
    fun a => decide_eq_true_iff.trans ⟨fun h _ _ q => h _ _ q, fun h _ _ q => h q⟩
  refine ⟨l.map fun a =>
      ⟨fun i => positionDigitsEquiv u (a.1 i), fun _ _ q => a.2 ((positionDigitsEquiv u).injective q)⟩,
    ThreeXors.Bridge.full_map fl _
      (fun a => ⟨edgeOfTuple a, fun _ _ q => a.2 ((positionDigitsEquiv u).symm.injective q)⟩)
      (fun a => Subtype.ext (funext fun i => (positionDigitsEquiv u).symm_apply_apply _))
      fun a => Subtype.ext (funext fun i => (positionDigitsEquiv u).apply_symm_apply _), ?_⟩
  rw [List.map_map]
  exact e.trans
    (congrArg (fun g => l.map g) (funext fun a => funext fun i => ((positionDigitsEquiv u).symm_apply_apply _).symm))

variable [Nonempty (DistinctTuple u k)]

/-- So a hypergraph drawn from that list consists of uniform and independent tuples of distinct positions. -/
theorem prob_edges_eq_pr {γ : Type} [Finite γ] [Nonempty γ] {t : List γ} (ft : ThreeXors.Full t)
    (E : (Fin m → Fin k → Fin (2 ^ u)) × γ → Prop) :
    ((ThreeXors.prob (ThreeXors.pairs (ThreeXors.tuples (edges (2 ^ u) k) m) t) E : ℚ) : ℝ) =
      (unif ((Fin m → DistinctTuple u k) × γ)).pr fun p => E (fun i => edgeOfTuple (p.1 i), p.2) := by
  obtain ⟨l, fl, e⟩ := edges_eq_map_edgeOfTuple (u := u) (k := k)
  have := Fintype.ofFinite ((Fin m → DistinctTuple u k) × γ)
  rw [e, prob_tuples_of_mapped_list]
  exact cast_prob_eq_unif_pr ((fl.tuples m).pairs ft) _

omit [Nonempty (DistinctTuple u k)] in
/-- The working definitions write a position with u + 1 digits, so the first u are among them. -/
theorem digit_index_lt_width (t : Fin u) : t.1 < (2 ^ u).log2 + 1 := by
  rw [Nat.log2_two_pow]; exact Nat.lt_succ_of_lt t.2

/-- Reads the first M of the m samples from the one string of bits that an attacker gets in the working definitions. -/
def readFirstSamples (h : M ≤ m) (z : Fin m × Fin k × Fin ((2 ^ u).log2 + 1) ⊕ Fin m → F2) : View u k M :=
  (fun i l t => z (.inl (Fin.castLE h i, l, ⟨t.1, digit_index_lt_width t⟩)), fun i => z (.inr (Fin.castLE h i)))

omit [Nonempty (DistinctTuple u k)] in
theorem isProj_readFirstSamples (h : M ≤ m) : IsProj (readFirstSamples (u := u) (k := k) h) := by
  unfold readFirstSamples; fun_prop

omit [Nonempty (DistinctTuple u k)] in
/-- Reading gives back the first M tuples and outputs that were written. -/
theorem readFirstSamples_shown (h : M ≤ m) (G : Fin m → DistinctTuple u k) (y : V m) :
    readFirstSamples h (DistinctPositions.shown (fun i => edgeOfTuple (G i)) y) =
      (fun i => (G (Fin.castLE h i)).1, fun i => y (Fin.castLE h i)) :=
  Prod.ext (funext fun i => funext fun l => (positionDigitsEquiv u).apply_symm_apply ((G (Fin.castLE h i)).1 l)) rfl

/-- A key of 2^u bits, indexed by strings of u bits in place of numbers. -/
def keyByDigits (x : V (2 ^ u)) : Key u := fun v => x ((positionDigitsEquiv u).symm v)

/-- The first M tuples, their coins and the key are uniform and independent. -/
theorem first_samples_and_key_uniform (h : M ≤ m) (T : Type) [Finite T] [Nonempty T] :
    (law fun p : (Fin m → DistinctTuple u k) × V (2 ^ u) × (Fin m → T) =>
      ((fun i => (p.1 (Fin.castLE h i), p.2.2 (Fin.castLE h i)), keyByDigits p.2.1) :
        (Fin M → DistinctTuple u k × T) × Key u)) = unif _ := by
  let E : ((Fin m → DistinctTuple u k) × V (2 ^ u) × (Fin m → T)) ≃ ((Fin m → DistinctTuple u k × T) × V (2 ^ u)) :=
    ⟨fun p => (fun i => (p.1 i, p.2.2 i), p.2.1), fun q => (fun i => (q.1 i).1, q.2, fun i => (q.1 i).2), fun _ => rfl,
      fun _ => rfl⟩
  exact (law_equiv E
    fun q => ((fun i => q.1 (Fin.castLE h i), keyByDigits q.2) : (Fin M → DistinctTuple u k × T) × Key u)).trans
    (SampleTests.so_pair (law_restrict (Ω := DistinctTuple u k × T) (Fin.castLE_injective h))
       (law_restrict (Ω := F2) (positionDigitsEquiv u).symm.injective))

/-- An event about the first M samples and the key has the same probability in both descriptions. -/
theorem prob_distinct_draws_eq_pr (h : M ≤ m) (P : V k → Fin (b + 1) → F2) (E : View u k M → Key u → Prop)
    (E' : (Fin m → Fin k → Fin (2 ^ u)) × V (2 ^ u) × (Fin m → Fin (b + 1)) → Prop)
    (hE : ∀ ω, E' ω ↔ E (readFirstSamples h (DistinctPositions.shown ω.1 (DistinctPositions.outputs P ω.1 ω.2.1 ω.2.2)))
       (keyByDigits ω.2.1)) :
    ((ThreeXors.prob (DistinctPositions.draws (2 ^ u) m k (b + 1)) E' : ℚ) : ℝ) =
      (unif ((Fin M → DistinctTuple u k × Fin (b + 1)) × Key u)).pr fun ω => E (distinctView P ω.2 ω.1) ω.2 := by
  refine (prob_edges_eq_pr (γ := V (2 ^ u) × (Fin m → Fin (b + 1)))
    ((ThreeXors.full_bits (2 ^ u)).pairs ((finRange_is_full (b + 1)).tuples m)) E').trans ?_
  rw [← first_samples_and_key_uniform h, pr_law]
  exact congrArg _ (funext fun ω =>
    propext ((hE _).trans (iff_of_eq (congrArg (fun v => E v (keyByDigits ω.2.1)) (readFirstSamples_shown h ω.1 _)))))

omit [Nonempty (DistinctTuple u k)] in
/-- A circuit that finds keys becomes one for the working definitions, of the same size. -/
theorem hasCircuit_comp_readFirstSamples (h : M ≤ m) {A : View u k M → Key u} (hA : HasCirc A S) :
    ThreeXors.HasCircuit (ι := Fin m × Fin k × Fin ((2 ^ u).log2 + 1) ⊕ Fin m) (κ := Fin (2 ^ u))
      (fun z j => A (readFirstSamples h z) (positionDigitsEquiv u j)) S :=
  have pj : IsProj fun (x : Key u) (j : Fin (2 ^ u)) => x (positionDigitsEquiv u j) := by fun_prop
  circ_iff.2 (pj.comp_circ (hA.comp_proj (isProj_readFirstSamples h)))

omit [Nonempty (DistinctTuple u k)] in
/-- The bound 1 - n^-e on the probability of success, for n = 2^u, as a real number. -/
theorem cast_one_sub_inv_key_length_pow (e : ℕ) :
    ((1 - 1 / (((2 ^ u) ^ e : ℕ) : ℚ) : ℚ) : ℝ) = 1 - 1 / 2 ^ (u * e) := by
  rw [← pow_mul]; push_cast; rfl

omit [Nonempty (DistinctTuple u k)] in
theorem keyByDigits_comp_digits (x : V (2 ^ u)) : (fun j => keyByDigits x (positionDigitsEquiv u j)) = x :=
  funext fun j => congrArg x ((positionDigitsEquiv u).symm_apply_apply j)

variable {f : ℕ → ℕ} {e : ℕ}

/-- The search assumption at the key length 2^u, translated. -/
theorem hardToFindDistinct_of_keyHidden (h : M ≤ f (2 ^ u)) (P : V k → Fin (b + 1) → F2)
    (H : DistinctPositions.KeyHidden P f e (2 ^ u) S) : KeyHardToFindDistinct P u M S (1 - 1 / 2 ^ (u * e)) :=
  fun A hA => by
  have w := (Rat.cast_le (K := ℝ)).2 (H _ (hasCircuit_comp_readFirstSamples h hA))
  replace w := (prob_distinct_draws_eq_pr h P
    (fun v x => Same P (fun j => A v (positionDigitsEquiv u j)) fun j => x (positionDigitsEquiv u j)) _ fun ω =>
    iff_of_eq (congrArg (Same P _) (keyByDigits_comp_digits ω.2.1).symm)).symm.le.trans
      (w.trans_eq (cast_one_sub_inv_key_length_pow e))
  refine le_trans (Law.pr_mono _ fun ω h => ?_) w
  rcases h with h | ⟨h, h'⟩
  · exact .inl (funext fun j => congrFun h _)
  · exact .inr ⟨fun z => (rate_eq_iff_mean_eq P _ _).2 (h z), funext fun j => congrFun h' _⟩

/-- The decision assumption at the key length 2^u, translated. -/
theorem pseudorandomDistinct_of_looksUniform (h : M ≤ f (2 ^ u)) (P : V k → Fin (b + 1) → F2)
    (H : DistinctPositions.LooksUniform P f (2 ^ u) S) : PseudorandomDistinct P u M S (3 / 4) := fun D hD => by
  have w := (Rat.cast_le (K := ℝ)).2 (H (fun z _ => D (readFirstSamples h z))
    (circ_iff.2 ((HasCirc.pi_const (δ := fun _ : Unit => F2) fun _ => (hD.comp_proj (isProj_readFirstSamples h))).mono
      (by simp))))
  rw [Rat.cast_sub] at w
  have n : ((ThreeXors.prob (ThreeXors.pairs (ThreeXors.tuples (edges (2 ^ u) k) (f (2 ^ u)))
    (ThreeXors.bits (f (2 ^ u)))) fun p => D (readFirstSamples h (DistinctPositions.shown p.1 p.2)) = 1 : ℚ) : ℝ) =
      (unif ((Fin M → DistinctTuple u k) × V M)).pr fun ω => D (fun i => (ω.1 i).1, ω.2) = 1 := by
    refine (prob_edges_eq_pr (γ := V (f (2 ^ u))) (ThreeXors.full_bits _) _).trans ?_
    rw [← SampleTests.so_pair (law_restrict (Ω := DistinctTuple u k) (Fin.castLE_injective h))
      (law_restrict (Ω := F2) (Fin.castLE_injective h)), pr_law]
    exact congrArg _ (funext fun ω => congrArg (fun v => D v = 1) (readFirstSamples_shown h ω.1 ω.2))
  refine le_trans
    ((congrArg₂ (· - ·) (prob_distinct_draws_eq_pr h P (fun v _ => D v = 1) _ fun ω => Iff.rfl) n).symm.le.trans w)
    (le_of_eq ?_)
  push_cast
  rfl

omit [Nonempty (DistinctTuple u k)] in
/-- The mean of a deterministic predicate determines its value. -/
theorem eq_of_deterministic_mean_eq (Q : V k → F2) {z z' : V k}
    (t : mean (fun z (_ : Fin (0 + 1)) => Q z) z = mean (fun z (_ : Fin (0 + 1)) => Q z) z') : Q z = Q z' := by
  have mn (z : V k) : mean (fun z (_ : Fin (0 + 1)) => Q z) z = if Q z = 1 then 1 else 0 := by
    unfold mean; rw [Law.pr_eq, Law.ex_const]
  rw [mn, mn] at t
  generalize Q z = p at t
  generalize Q z' = q at t
  rcases F2.eq_zero_or_one p with rfl | rfl <;> rcases F2.eq_zero_or_one q with rfl | rfl
  · rfl
  · rw [ite_eq_right (by decide), ite_eq_left rfl] at t; linarith
  · rw [ite_eq_left rfl, ite_eq_right (by decide)] at t; linarith
  · rfl

/-- A one-way predicate is not constant. Its key is hard to find, because a key that is found is a preimage of all the
outputs. -/
theorem hardToFindDistinct_of_oneWay (h : M ≤ f (2 ^ u)) (Q : V k → F2) (H : OneWay Q f e (2 ^ u) S) :
    (∃ z z', Q z ≠ Q z') ∧ KeyHardToFindDistinct (fun z (_ : Fin (0 + 1)) => Q z) u M S (1 - 1 / 2 ^ (u * e)) := by
  -- A circuit that reads the first M samples finds a preimage with probability at most 1 - n^-e.
  have w (A : View u k M → Key u) (hA : HasCirc A S) :=
    (prob_edges_eq_pr (γ := V (2 ^ u)) (ThreeXors.full_bits _) _).symm.le.trans
    (((Rat.cast_le (K := ℝ)).2 (H _ (hasCircuit_comp_readFirstSamples h hA))).trans_eq
       (cast_one_sub_inv_key_length_pow e))
  refine ⟨by_contra fun no => ?_, fun A hA => le_trans ?_ (w A hA)⟩
  -- For a constant predicate, every key would be a preimage.
  · have c (z z' : V k) : Q z = Q z' := by_contra fun x => no ⟨z, z', x⟩
    have one : (1 : ℝ) ≤ (unif ((Fin (f (2 ^ u)) → DistinctTuple u k) × V (2 ^ u))).pr fun _ => True := by
      rw [Law.pr_eq]; exact Law.const_le_ex _ fun _ => by rw [ite_eq_left trivial]
    have t := (one.trans (Law.pr_mono _ fun ω _ => funext fun i => c _ _)).trans
      (w (fun _ => 0) (IsProj.const _).hasCirc)
    have p : (0 : ℝ) < 1 / 2 ^ (u * e) := by positivity
    linarith
  -- The key is a preimage, and so is its complement if complementing all inputs preserves Q.
  · rw [← first_samples_and_key_uniform h, pr_law,
      ← SampleTests.so_pair (law_id (Ω := Fin (f (2 ^ u)) → DistinctTuple u k))
      (law_fst (Ω := V (2 ^ u)) (Ξ := Fin (f (2 ^ u)) → Fin (0 + 1)) fun x => x), pr_law]
    refine Law.pr_mono _ fun ω g => ?_
    have s := congrArg A (readFirstSamples_shown h ω.1 (DistinctPositions.fn Q (fun i => edgeOfTuple (ω.1 i)) ω.2.1))
    rcases g with g | ⟨g, g'⟩
    · exact congrArg (DistinctPositions.fn Q fun i => edgeOfTuple (ω.1 i))
        ((congrArg (fun (x : Key u) j => x (positionDigitsEquiv u j)) (s.trans g)).trans (keyByDigits_comp_digits _))
    · refine (congrArg (DistinctPositions.fn Q fun i => edgeOfTuple (ω.1 i))
        ((congrArg (fun (x : Key u) j => x (positionDigitsEquiv u j)) (s.trans g')).trans
        (congrArg (fun (x : V (2 ^ u)) j => x j + 1) (keyByDigits_comp_digits ω.2.1)))).trans (funext fun i => ?_)
      exact eq_of_deterministic_mean_eq Q (g fun l => ω.2.1 (edgeOfTuple (ω.1 i) l))

end DistinctPositions
