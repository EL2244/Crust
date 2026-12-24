import Shared.Complexity.Circuit.Numbers
import Shared.Cryptography.Efficient
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.Pseudorandom.Basic
import Shared.Cryptography.Pseudorandom.LazyCircuits
import Shared.Cryptography.Spaces
import Shared.Sanity.AttackerLevels

/-!
# Circuits as attackers

This file tests the definitions in `Cryptography.Definitions.Attackers`, with `HasRandomCirc` and `advantage`: how data is
written for a circuit, `Indist`, `Indistinguishable`, `Unpredictable`, `PseudorandomGiven` and circuits with an oracle.
Large circuits see the statistical distance, and coins do not help. Some theorems show cases in which a definition asks
for nothing: inputs too long to be read, the size 1, and elements that their bits do not determine.
-/

noncomputable section
namespace Cryptography.Sanity.AttackerCircuits
open Complexity Shared Filter AttackerLevels

/-! ## How data is presented to a circuit -/

/-- The bits of a number below `n` are its binary digits. -/
theorem bit_fin {n : ℕ} (x : Fin n) (i : Fin (Nat.clog 2 n)) :
    bit (α := Fin n) i x = if x.val.testBit i.val then 1 else 0 := by
  change ((x.val / 2 ^ i.val : ℕ) : ZMod 2) = _
  rw [← ZMod.natCast_mod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h | h <;> simp [h]

/-- An output or a query in `Fin (N + 1)` has to be a number of that range on every input. This costs seven gates for each
digit: a circuit maps every string to the range, and leaves the numbers of the range as they are. -/
theorem exists_hasCirc_into_range (N : ℕ) : ∃ f : Str (Nat.clog 2 (N + 1)) → Fin (N + 1),
    HasCirc f (7 * Nat.clog 2 (N + 1)) ∧ ∀ x : Fin (N + 1), f (bin _ x) = x := by
  have fits : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog one_lt_two _
  refine ⟨fun s => if h : N < num s then 0 else ⟨num s, by omega⟩, ?_, fun x => ?_⟩
  · have above : HasCirc (fun s : Str (Nat.clog 2 (N + 1)) => if N < num s then (1 : F2) else 0) (4 * Nat.clog 2 (N + 1)) :=
      ((hasCirc_decide.1 (hasCirc_num_lt _)).comp_proj ((IsProj.const (bin _ N)).prodMk IsProj.id)).congr fun s => by
        simp only [num_bin (Nat.lt_of_succ_le fits)]
    obtain ⟨s, le, W, gates, mem⟩ :=
      above.ite ((IsProj.const (0 : Str (Nat.clog 2 (N + 1)))).hasCirc (s := 0)) (IsProj.id.hasCirc (s := 0))
    refine ⟨s, le.trans (by simp; omega), W, gates, fun j => ?_⟩
    convert mem ⟨j, ()⟩ using 2 with x
    by_cases h : N < num x
    · simp only [h, dite_true, ite_true]
      exact (bit_fin _ j).trans (by simp; rfl)
    · simp only [h, dite_false, ite_false, zero_ne_one]
      exact (bit_fin _ j).trans (congrFun (bin_num x) j)
  · have same : num (bin (Nat.clog 2 (N + 1)) x) = x := num_bin (x.2.trans_le fits)
    simp only [same, dite_eq_right (not_lt.2 x.is_le)]

/-- The bits of a residue are the binary digits of its least nonnegative representative. -/
theorem bit_zmod {q : ℕ} [NeZero q] (x : ZMod q) (i : Fin (Nat.clog 2 q)) :
    bit (α := ZMod q) i x = if x.val.testBit i then 1 else 0 := by
  change ((x.val / 2 ^ i.val : ℕ) : F2) = _
  rw [Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h | h <;> simp [h]

/-- The presentation of residues for a modulus that is not fixed. -/
abbrev residueBits (q : ℕ) [NeZero q] : Bits (ZMod q) := inferInstance

/-- For the modulus 2 the presentation of residues agrees with that of a bit. -/
theorem residueBits_two : @len _ (residueBits 2) = 1 ∧ ∀ i (x : F2), @bit _ (residueBits 2) i x = x := by
  have one : Nat.clog 2 2 = 1 := Nat.clog_pow 2 1 one_lt_two
  refine ⟨(len_zmod (q := 2)).trans one, fun i x => ?_⟩
  have small : i.val < Nat.clog 2 2 := i.2
  have zero : i.val = 0 := by omega
  change ((x.val / 2 ^ i.val : ℕ) : ZMod 2) = x
  simp [zero]

/-- A string of `n` bits takes `n` wires, and an optional one takes one more. -/
theorem len_str (n : ℕ) : len (Str n) = n ∧ len (Option (Str n)) = n + 1 := by
  refine ⟨by simp, ?_⟩
  have : len (Option (Str n)) = Nat.card Unit + len (Str n) := Nat.card_sum (α := Unit) (β := Idx (Str n))
  simp [this, add_comm]

/-- A circuit reads a number below `2 ^ k` in `k` bits, and a machine reads it in unary. -/
theorem binary_for_circuits_unary_for_machines (k : ℕ) :
    len (Fin (2 ^ k)) = k ∧ ∀ x : Fin (2 ^ k), codeLength x = 2 * x.val + 1 :=
  ⟨by simp, fun x => (codeLength_eq x).trans (size_enc_nat x.val)⟩

/-! ## Distinguishing and predicting -/

variable {X Y Q R : Type} [Bits X] [Bits Y] [Bits Q] [Bits R] {S : ℕ} {ε : ℝ}

/-- Against circuits that are large enough, indistinguishability is statistical closeness. -/
theorem indist_iff_close [Fintype X] [Faithful X] {μ ν : Law X} (large : Fintype.card X * (len X + 2) ≤ S) :
    μ ≈[S, ε] ν ↔ Close ε μ ν := by
  classical
  refine ⟨fun h E => ?_, Close.indist⟩
  simpa using h (fun x => if E x then 1 else 0) ((HasCirc.table _).mono (by simpa using large))

/-- Two different values are told apart with certainty, at every size. -/
theorem indist_pure_iff [Faithful X] {x y : X} (ne : x ≠ y) : Law.pure x ≈[S, ε] Law.pure y ↔ 1 ≤ ε := by
  refine ⟨fun h => ?_, fun h => ((close_one _ _).mono h).indist⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (Faithful.inj.ne ne)
  have differ : ∀ a b : F2, a ≠ b → |(if a = 1 then (1 : ℝ) else 0) - if b = 1 then 1 else 0| = 1 := by
    have cases : ∀ a b : F2, a ≠ b → a = 1 ∧ b ≠ 1 ∨ a ≠ 1 ∧ b = 1 := by decide
    intro a b ne
    rcases cases a b ne with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  have := h (bit i) (IsProj.id.bit i).hasCirc
  rwa [Law.pr_pure, Law.pr_pure, differ (bit i x) (bit i y) hi] at this

/-- A circuit with `S` gates and one output reads at most `2 S + 1` bits of its input. -/
theorem exists_few_bits {D : X → F2} (h : HasCirc D S) :
    ∃ T : Finset (Idx X), T.card ≤ 2 * S + 1 ∧ ∀ x y, (∀ i ∈ T, bit i x = bit i y) → D x = D y := by
  classical
  let Reads (T : Finset (Idx X)) (w : X → F2) : Prop := ∀ x y, (∀ i ∈ T, bit i x = bit i y) → w x = w y
  have widen {T U w} (h : Reads T w) (sub : T ⊆ U) : Reads U w := fun x y same => h x y fun i hi => same i (sub hi)
  have more {T w} (h : w ∈ inputs X ∨ Reads T w) : ∃ U, U.card ≤ 1 ∧ Reads (T ∪ U) w := by
    rcases h with (⟨i, rfl⟩ | ⟨c, rfl⟩) | h
    · exact ⟨{i}, by simp, fun x y same => same i (by simp)⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
    · exact ⟨∅, by simp, widen h Finset.subset_union_left⟩
  obtain ⟨n, le, W, hW, mem⟩ := hasCirc_F2.1 h
  have key : ∃ T : Finset (Idx X), T.card ≤ 2 * n ∧ ∀ w ∈ W, w ∈ inputs X ∨ Reads T w := by
    clear mem le
    induction hW with
    | start => exact ⟨∅, by simp, fun _ hw => .inl hw⟩
    | gate op _ ha hb ih =>
      obtain ⟨T, card, wires⟩ := ih
      obtain ⟨U, hU, left⟩ := more (wires _ ha)
      obtain ⟨V, hV, right⟩ := more (wires _ hb)
      refine ⟨T ∪ U ∪ V, ?_, ?_⟩
      · linarith [Finset.card_union_le (T ∪ U) V, Finset.card_union_le T U]
      · rintro w (rfl | hw)
        · refine .inr fun x y same => ?_
          exact congrArg₂ op (widen left Finset.subset_union_left x y same)
            (widen right (Finset.union_subset_union Finset.subset_union_left le_rfl) x y same)
        · exact (wires w hw).imp_right (widen · (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨T, card, wires⟩ := key
  obtain ⟨U, hU, reads⟩ := more (wires D mem)
  exact ⟨T ∪ U, by linarith [Finset.card_union_le T U], reads⟩

/-- The class `Bits` does not ask that an element is determined by its bits; `Faithful` does. If all elements are written
alike, then all laws are indistinguishable. -/
theorem indist_of_bits_eq (same : ∀ i (x y : X), bit i x = bit i y) (μ ν : Law X) : μ ≈[S, 0] ν := fun D hD => by
  obtain ⟨T, -, reads⟩ := exists_few_bits hD
  obtain ⟨x⟩ := μ.nonempty
  rw [μ.pr_congr (F := fun _ => D x = 1) fun y => by rw [reads y x fun i _ => same i y x],
    ν.pr_congr (F := fun _ => D x = 1) fun y => by rw [reads y x fun i _ => same i y x]]
  by_cases h : D x = 1 <;> simp [h]

/-- Every function into a type without bits has size 0. -/
theorem hasCirc_of_no_bits [IsEmpty (Idx Y)] (A : X → Y) : HasCirc A 0 := ⟨0, le_rfl, _, .start, fun j => isEmptyElim j⟩

/-- A uniform string of `N + 1` bits with the XOR `m`. -/
def shares (N : ℕ) (m : F2) : Law (Str (N + 1)) := law fun (x : Str (N + 1)) i => x i + if i = 0 then m + ∑ j, x j else 0

/-- The XOR of the shares is `m`. -/
theorem sum_of_mem_shares {N : ℕ} {m : F2} {y : Str (N + 1)} (h : y ∈ (shares N m).support) : ∑ i, y i = m := by
  obtain ⟨x, rfl⟩ := mem_support_law.1 h
  simp [Finset.sum_add_distrib, add_left_comm, CharTwo.add_self_eq_zero]

/-- The size of an attacker is counted in gates, and not relative to the length of its input. A circuit that is too small
to read all the shares learns nothing about their XOR. -/
theorem shares_indist {N : ℕ} (small : 2 * S + 1 < N) : shares N 0 ≈[S, 0] shares N 1 := fun D hD => by
  classical
  obtain ⟨T, card, reads⟩ := exists_few_bits hD
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := insert 0 (T.image Sigma.fst))
    (t := (Finset.univ : Finset (Fin (N + 1)))) (by
      have := Finset.card_insert_le (0 : Fin (N + 1)) (T.image Sigma.fst)
      have := Finset.card_image_le (s := T) (f := Sigma.fst)
      rw [Finset.card_univ, Fintype.card_fin]
      omega)
  rw [Finset.mem_insert, not_or] at hk
  rw [shares, shares, pr_law, pr_law, ← pr_unif_comp (law_add_right (Pi.single k 1 : Str (N + 1))), abs_nonpos_iff,
    sub_eq_zero]
  refine Law.pr_congr _ fun x => iff_of_eq (congrArg (· = 1) (reads _ _ fun i hi => ?_))
  have other : i.1 ≠ k := fun e => hk.2 (e ▸ Finset.mem_image_of_mem _ hi)
  change (x + Pi.single k 1 : Str (N + 1)) i.1 + _ = x i.1 + _
  simp [other, Finset.sum_add_distrib, add_comm]

/-- A circuit that reads all the shares finds their XOR. -/
theorem one_le_of_shares_indist {N : ℕ} (h : shares N 0 ≈[N + 1, ε] shares N 1) : 1 ≤ ε := by
  have circ : HasCirc (fun y : Str (N + 1) => ∑ i, y i) (N + 1) := by
    simpa using HasCirc.sum (s := 0) Finset.univ fun (i : Fin (N + 1)) _ =>
      (IsProj.apply (δ := fun _ => F2) i).hasCirc
  have := h _ circ
  rw [Law.pr_eq_zero_iff.2 fun y hy => by simp [sum_of_mem_shares hy],
    Law.pr_eq_one_iff.2 fun y hy => sum_of_mem_shares hy] at this
  simpa using this

/-- Ensembles of superpolynomial length can be indistinguishable only because a circuit of polynomial size cannot read
them. -/
theorem indistinguishable_long_shares : Indistinguishable (fun n => shares (2 ^ n) 0) fun n => shares (2 ^ n) 1 := fun c => by
  filter_upwards [superpolynomial_two_pow.eventually_gt (((PolyBounded.const 2).mul (PolyBounded.id.pow c)).add (.const 1))]
    with n small using (shares_indist small).mono le_rfl (by positivity)

/-- The size 1 and the advantage 1 ask for nothing. -/
theorem indistinguishable_trivial_levels {X : ℕ → Type} [∀ n, Bits (X n)] (μ ν : ∀ n, Law (X n)) :
    Indistinguishable μ ν (AtSize fun _ => 1) ∧ Indistinguishable μ ν (WithAdvantage fun _ => 1) :=
  ⟨.of_forall fun n => ((close_one _ _).mono (by simp)).indist, fun _ => .of_forall fun n => (close_one _ _).indist⟩

/-- The constant bits 0 and 1 are not indistinguishable, even infinitely often. -/
theorem not_indistinguishable_zero_one :
    ¬Indistinguishable (fun _ => Law.pure (0 : F2)) (fun _ => Law.pure 1) InfinitelyOften := fun h => by
  obtain ⟨n, secure, large⟩ := ((h 1).and_eventually (eventually_gt_atTop 1)).exists
  have := secure (fun b => b) IsProj.id.hasCirc
  have large : (1 : ℝ) < n := by exact_mod_cast large
  simp [Law.pr_pure] at this
  linarith [(one_le_inv₀ (by positivity)).1 this]

/-- The textbook form of security infinitely often lets the lengths depend on the attacker. Against circuits this makes no
difference. -/
theorem indistinguishable_infinitelyOften_iff {X : ℕ → Type} [∀ n, Bits (X n)] {μ ν : ∀ n, Law (X n)} :
    Indistinguishable μ ν InfinitelyOften ↔ ∀ D : ∀ n, X n → F2, PolySize D → ∀ c : ℕ, ∃ᶠ n : ℕ in atTop,
      |((μ n).pr fun x => D n x = 1) - (ν n).pr fun x => D n x = 1| ≤ 1 / (n ^ c : ℕ) := by
  constructor
  · rintro h D ⟨s, hs, circ⟩ c
    obtain ⟨d, hd⟩ := polyBounded_iff_eventually.1 hs
    refine ((h (c + d)).and_eventually (hd.and (eventually_gt_atTop 0))).mono fun n ⟨secure, le, pos⟩ => ?_
    exact (secure _ ((circ n).mono (le.trans (Nat.pow_le_pow_right pos (by omega))))).trans
      (one_div_natCast_le (Nat.pow_pos pos) (Nat.pow_le_pow_right pos (by omega)))
  · intro h c
    have best (n : ℕ) : ∃ D : X n → F2, HasCirc D (n ^ c) ∧
        (|((μ n).pr fun x => D x = 1) - (ν n).pr fun x => D x = 1| ≤ 1 / (n ^ c : ℕ) → μ n ≈[n ^ c, 1 / (n ^ c : ℕ)] ν n) := by
      by_contra none
      refine none ⟨fun _ => 0, (IsProj.const 0).hasCirc, fun _ D hD => by_contra fun bad => ?_⟩
      exact none ⟨D, hD, fun le => (bad le).elim⟩
    choose D circ enough using best
    exact (h D ⟨_, PolyBounded.id.pow c, circ⟩ c).mono enough

/-- A fixed guess is a predictor at every size. -/
theorem pr_snd_le_of_unpredictable {μ : Law (X × Y)} (h : Unpredictable μ S ε) (y : Y) : (μ.pr fun p => y = p.2) ≤ ε :=
  h (fun _ => y) (IsProj.const y).hasCirc

/-- A value that is shown is predicted. -/
theorem one_le_of_unpredictable_copy {μ : Law X} (h : Unpredictable (μ.map fun x => (x, x)) S ε) : 1 ≤ ε := by
  simpa using h (fun x => x) IsProj.id.hasCirc

/-- An independent uniform value can only be guessed. -/
theorem unpredictable_prod_unif [Fintype Y] [Nonempty Y] (μ : Law X) :
    Unpredictable (μ.prod (unif Y)) S (1 / Fintype.card Y) := fun A _ => by
  rw [Law.pr_prod]
  exact μ.ex_le_const fun x => (((unif Y).pr_congr fun _ => eq_comm).trans (pr_unif_eq (A x))).le

/-- A predictor has to output an element of `Y` on every input. Compared with a circuit that may output any string, this
costs no more than the size of a circuit that turns every string into an element and leaves elements as they are. -/
theorem unpredictable_bits {μ : Law (X × Y)} {t : ℕ} (h : Unpredictable μ (t + S) ε)
    {read : (Idx Y → F2) → Y} (circ : HasCirc read t)
    (keeps : ∀ y, read (bits y) = y) : Unpredictable (μ.map fun p => (p.1, bits p.2)) S ε := fun A hA =>
  le_trans (μ.pr_mono fun p (e : A p.1 = bits p.2) => show read (A p.1) = p.2 from e ▸ keeps p.2) (h _ (circ.comp hA))

/-- Hardness against circuits with arbitrary outputs gives `Unpredictable` at the same size. -/
theorem unpredictable_of_bits {μ : Law (X × Y)} (h : Unpredictable (μ.map fun p => (p.1, bits p.2)) S ε) :
    Unpredictable μ S ε := fun A hA =>
  le_trans (μ.pr_mono fun p (e : A p.1 = p.2) => show bits (A p.1) = bits p.2 from congrArg bits e)
    (h (fun x => bits (A x)) (hasCirc_bits.2 hA))

/-- An independent uniform value is pseudorandom. -/
theorem pseudorandomGiven_prod_unif [Finite Y] [Nonempty Y] (μ : Law X) : PseudorandomGiven (μ.prod (unif Y)) S 0 :=
  .of_eq (by rw [Law.prod_map_fst])

/-- A uniform bit is not pseudorandom given itself. -/
theorem half_le_of_pseudorandomGiven_copy (h : PseudorandomGiven (law fun b : F2 => (b, b)) 1 ε) : 1 / 2 ≤ ε := by
  have := h (fun p => p.1 + p.2) (IsProj.op (· + ·) IsProj.id.fst IsProj.id.snd)
  have one : ∀ a : F2, a + a ≠ 1 := by decide
  simp only [pr_law, law_map, law_id, Law.pr_eq, Law.ex_prod, ex_law, ex_unif_F2, one] at this
  norm_num at this
  linarith

/-! ## Randomized circuits -/

/-- A randomized circuit whose output is determined amounts to a circuit of the same size. -/
theorem hasRandomCirc_pure_iff {f : X → Y} : HasRandomCirc (fun x => .pure (f x)) S ↔ HasCirc f S := by
  refine ⟨fun ⟨r, _, g, circ, eq⟩ => ?_, fun h => ⟨0, S.zero_le, fun p => f p.1, h.comp_proj IsProj.id.fst, by simp⟩⟩
  refine (circ.comp_proj (f := fun x => (x, (0 : Str r))) (by fun_prop)).congr fun x => ?_
  have : g (x, 0) ∈ (Law.pure (f x)).support := (congrArg Law.support (eq x)).ge (mem_support_law.2 ⟨0, rfl⟩)
  exact (by simpa using this : g (x, 0) = f x).symm

/-- Coins are counted: a fair bit has the size 1, and not 0. -/
theorem hasRandomCirc_fair_bit : HasRandomCirc (fun _ : Unit => unif F2) 1 ∧ ¬HasRandomCirc (fun _ : Unit => unif F2) 0 := by
  refine ⟨⟨1, le_rfl, fun p => p.2 0, IsProj.hasCirc (by fun_prop), fun _ => ?_⟩, fun ⟨r, le, g, _, eq⟩ => ?_⟩
  · exact (law_bijective (Equiv.funUnique (Fin 1) F2).bijective).symm
  · obtain rfl := Nat.le_zero.1 le
    obtain ⟨ρ, zero⟩ := mem_support_law.1 ((congrArg Law.support (eq ())).le (mem_support_unif (0 : F2)))
    obtain ⟨ρ', one⟩ := mem_support_law.1 ((congrArg Law.support (eq ())).le (mem_support_unif (1 : F2)))
    exact zero_ne_one (zero.symm.trans ((congrArg (fun ρ => g ((), ρ)) (Subsingleton.elim ρ ρ')).trans one))

/-- A function of fair coins has dyadic probabilities. -/
theorem dyadic_of_coins {β : Type} {r : ℕ} (g : Str r → β) (E : β → Prop) : ∃ m : ℕ, (law g).pr E = m / 2 ^ r := by
  classical
  exact ⟨(Finset.univ.filter fun ρ => E (g ρ)).card, by rw [pr_law, pr_unif]; simp⟩

private theorem third_ne_dyadic (m r : ℕ) : (1 / 3 : ℝ) ≠ m / 2 ^ r := fun h => by
  rw [div_eq_div_iff (by norm_num) (by positivity), one_mul] at h
  have h : 2 ^ r = m * 3 := by exact_mod_cast h
  exact absurd (Nat.prime_three.dvd_of_dvd_pow (h ▸ Dvd.intro_left m rfl)) (by norm_num)

/-- No randomized circuit makes a uniform choice among three elements. -/
theorem not_hasRandomCirc_unif_three : ¬HasRandomCirc (fun _ : Unit => unif (Fin 3)) S := fun ⟨r, _, g, _, eq⟩ => by
  obtain ⟨m, hm⟩ := dyadic_of_coins (fun ρ => g ((), ρ)) (· = 0)
  exact third_ne_dyadic m r (by simpa [← eq (), pr_unif_eq] using hm)

/-- For a test without coins, `advantage` is the quantity in `Indist`. -/
theorem indist_iff_advantage {μ ν : Law X} :
    μ ≈[S, ε] ν ↔ ∀ D : X → F2, HasCirc D S → advantage (fun x => .pure (D x)) μ ν ≤ ε := Iff.rfl

/-- Coins do not help a distinguisher: `Indist` bounds the advantage of all randomized circuits. -/
theorem indist_iff_randomized {μ ν : Law X} : μ ≈[S, ε] ν ↔ ∀ D, HasRandomCirc D S → advantage D μ ν ≤ ε :=
  ⟨fun h _ hD => h.bind_random (S' := 0) hD (by simp) (fun b => b) IsProj.id.hasCirc,
    fun h _ hD => h _ (hasRandomCirc_pure_iff.2 hD)⟩

/-- Coins do not help a predictor. -/
theorem unpredictable_randomized {μ : Law (X × Y)} (h : Unpredictable μ S ε) {A : X → Law Y} (hA : HasRandomCirc A S) :
    (μ.ex fun p => (A p.1).pr (· = p.2)) ≤ ε := by
  obtain ⟨r, -, g, circ, eq⟩ := hA
  simp only [eq]
  refine le_trans (Law.ex_comm μ (unif (Str r)) _).le (Law.ex_le_const _ fun ρ => ?_)
  exact h (fun x => g (x, ρ)) (circ.comp_proj (by fun_prop))

/-- No test has an advantage above the statistical distance. -/
theorem advantage_le_statDist {X : Type} (D : X → Law F2) (μ ν : Law X) : advantage D μ ν ≤ statDist μ ν :=
  (close_statDist μ ν).bind_left D _

/-! ## Circuits with an oracle -/

/-- A circuit that ignores the oracle is an ordinary circuit of the same size. -/
theorem hasOracleCirc_const_iff [Nonempty R] {f : X → Y} : HasOracleCirc (fun _ : Q → R => f) S ↔ HasCirc f S :=
  ⟨fun h => by simpa using h.hasCirc_fixed ((IsProj.const (Classical.arbitrary R)).hasCirc (s := 0)), HasCirc.hasOracleCirc⟩

/-- A query may depend on earlier answers, and it costs one gate for each bit of the answer. -/
theorem hasOracleCirc_twice : HasOracleCirc (fun (O : X → X) x => O (O x)) (len X + len X) :=
  HasOracleCirc.query.comp HasOracleCirc.query

/-- An oracle gate returns one bit: an answer of two bits costs two gates. -/
theorem oracle_gate_returns_one_bit :
    HasOracleCirc (fun (O : Unit → F2 × F2) q => O q) 2 ∧ ¬HasOracleCirc (fun (O : Unit → F2 × F2) q => O q) 1 := by
  refine ⟨HasOracleCirc.query.mono (by simp), fun ⟨s, le, W, hW, out⟩ => ?_⟩
  have none {W : Set ((Unit → F2 × F2) → Unit → F2)} (h : OracleWires 0 W) : ∀ w ∈ W, ∀ O O', w O = w O' := by
    cases h
    rintro _ ⟨w, -, rfl⟩ _ _
    rfl
  have one : ∃ v, ∀ w ∈ W, w = v ∨ ∀ O O', w O = w O' := by
    cases hW with
    | start => exact ⟨0, fun w hw => .inr (none .start w hw)⟩
    | gate op h _ _ => exact ⟨_, fun w hw => hw.imp_right (none ((Nat.le_zero.1 (Nat.le_of_succ_le_succ le)) ▸ h) w)⟩
    | query q j h _ => exact ⟨_, fun w hw => hw.imp_right (none ((Nat.le_zero.1 (Nat.le_of_succ_le_succ le)) ▸ h) w)⟩
  obtain ⟨v, hv⟩ := one
  have varies (j) : (fun (O : Unit → F2 × F2) q => bit j (O q)) = v :=
    (hv _ (out j)).resolve_right fun same => by
      have := congrFun (same (fun _ => (0, 0)) fun _ => (1, 1)) ()
      rcases j with _ | _ <;> exact zero_ne_one this
  exact zero_ne_one (congrFun (congrFun ((varies (.inl ())).trans (varies (.inr ())).symm) fun _ => (0, 1)) ())

/-- Without a gate nothing is learned about the oracle. -/
theorem oracleIndist_zero (μ ν : Law (Q → R)) : OracleIndist 0 0 μ ν := fun D ⟨s, le, W, hW, out⟩ => by
  obtain rfl := Nat.le_zero.1 le
  cases hW
  obtain ⟨w, -, e⟩ := out ()
  have const : D = fun _ => w () := funext fun O => (congrFun (congrFun e O) ()).symm
  simp [const, Law.pr]

/-- One gate tells two different oracles apart. -/
theorem one_le_of_oracleIndist_pure [Faithful R] {O O' : Q → R} (ne : O ≠ O') (h : OracleIndist 1 ε (.pure O) (.pure O')) :
    1 ≤ ε := by
  obtain ⟨q, hq⟩ := Function.ne_iff.1 ne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (Faithful.inj.ne hq)
  have := h.indist (A := fun O => bit j (O q)) (S' := 0) ((HasOracleCirc.queryBit j).comp_proj (IsProj.const q)) le_rfl
  exact (indist_pure_iff hj).1 this

/-- If queries have no bits, the choice of a query is free work: one gate evaluates the oracle at a
point that depends on its whole table. -/
theorem free_query (same : IsEmpty (Idx Q)) (q : (Q → F2) → Q) : HasOracleCirc (fun O (_ : Unit) => O (q O)) 1 :=
  ⟨1, le_rfl, _, .query (fun O _ => q O) () .start same.elim, fun _ => .inl rfl⟩

/-- A uniform permutation looks like a uniform function to oracle circuits, up to the birthday bound. -/
theorem oracleIndist_switching (n S : ℕ) :
    OracleIndist S (S.choose 2 / Fintype.card (Str n)) (unif (Str n → Str n)) (law fun π : Equiv.Perm (Str n) => ⇑π) :=
  (queryIndist_switching S).oracleIndist

end Cryptography.Sanity.AttackerCircuits
