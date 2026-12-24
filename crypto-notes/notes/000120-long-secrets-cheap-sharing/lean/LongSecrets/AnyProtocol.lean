import LongSecrets.AnyScheme
/-!
# Theorem 6.1 for any protocol (Section 3)

The proof of Theorem 6.1 uses linearity only to conclude that the scheme is multilinear. Here it is for a CDS protocol of any form,
with privacy argued by sampling.
-/
noncomputable section
namespace LongSecrets
open Finset Function
variable {S : Type} {n c j : ℕ} {Γ : AccessStructure n} {P : Finset (Fin n)}

/-- A share of no bits is always the same. -/
theorem Scheme.subsingleton_share {σ : Scheme n S} {p : Fin n} (h : bits (σ.Share p) = 0) : Subsingleton (σ.Share p) :=
  Finite.card_le_one_iff_subsingleton.1
    (Nat.cast_eq_one.1 (Real.eq_one_of_pos_of_logb_eq_zero one_lt_two (Nat.cast_pos.2 Nat.card_pos) h)).le

/-! ## Three ways to make pieces -/

/-- Every piece is a copy of the secret. -/
def Pieces.copies (two : 2 ≤ Nat.card S) (κ : Type) : Pieces S κ S where
  two_secrets := two
  Coins := Unit
  piece s _ _ := s

/-- The piece `true` is a uniform `s'`, and the piece `false` is `s - s'`. -/
def Pieces.mask [AddGroup S] [Finite S] (two : 2 ≤ Nat.card S) : Pieces S Bool S where
  two_secrets := two
  Coins := S
  piece s r b := if b then r else s - r

/-- The pieces `(i, true)` and `(i, false)` are the messages "present" and "absent" of server `i`, written in `T`. -/
def Protocol.messages {T : Type} (π : Protocol (fun _ : Fin n => Bool) S) (write : ∀ i, π.Message i ↪ T) :
    Pieces S (Fin n × Bool) T where
  two_secrets := π.two_secrets
  Coins := π.Coins
  piece s r p := write p.1 (π.encode p.1 p.2 s r)

/-! ## The roll call -/

variable {π : Protocol (fun _ : Fin n => Bool) S}

/-- A message fits in `c` copies of the set of secrets. -/
theorem Protocol.exists_write (ratio : π.ratio ≤ c) (i : Fin n) : Nonempty (π.Message i ↪ (Fin c → S)) := by
  have two := π.two_secrets
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have pos : 0 < bits S := Real.logb_pos one_lt_two (Nat.one_lt_cast.2 two)
  have short : bits (π.Message i) ≤ c * bits S :=
    (div_le_iff₀ pos).1 ((Finite.le_ciSup (fun i => bits (π.Message i) / bits S) i).trans ratio)
  rcases isEmpty_or_nonempty (π.Message i) with _ | _
  · exact ⟨.ofIsEmpty⟩
  rw [bits, bits, ← Real.logb_pow, Real.logb_le_logb one_lt_two (Nat.cast_pos.2 Nat.card_pos) (by positivity)] at short
  have := Fintype.ofFinite (π.Message i)
  have := Fintype.ofFinite (Fin c → S)
  refine Embedding.nonempty_of_card_le ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
  exact_mod_cast short

/-- **The roll call has margin `0`.** -/
theorem exists_rollCall (hc : 1 ≤ c) (size : IsPrimePow (Nat.card S)) (room : n < Nat.card S) (isFor : π.IsFor Γ.predicate)
    (ratio : π.ratio ≤ c) (hj : 1 ≤ j) (P : Finset (Fin n)) : ∃ σ : Scheme n S, σ.HasMargin Γ P j 0 ∧ σ.ratio ≤ n * c + 1 := by
  have : Finite S := Nat.finite_of_card_ne_zero size.ne_zero
  have : NeZero (Nat.card S) := ⟨size.ne_zero⟩
  let _ : AddCommGroup S := (Finite.equivFin S).addCommGroup
  have card : Nat.card (Fin c → S) = Nat.card S ^ c := by rw [Nat.card_fun, Nat.card_fin]
  have long : bits (Fin c → S) = c * bits S := by rw [bits, card, Nat.cast_pow, Real.logb_pow, bits]
  have threshold (Q) {t} (ht : 1 ≤ t) := Scheme.exists_hasThreshold (S := Fin c → S) (card ▸ size.pow (by omega))
    (card ▸ room.trans_le (Nat.le_self_pow (by omega) _)) Q ht
  obtain ⟨write⟩ := Classical.nonempty_pi.2 (Protocol.exists_write ratio)
  obtain ⟨masking, -, hm⟩ := Scheme.exists_hasThreshold size room P hj
  choose keep _ hk using fun i => threshold (P ∩ {i}) le_rfl
  choose spread _ hs using fun i => threshold (P.erase i) hj
  -- Party `i` keeps its "present" message, and its "absent" message goes to any `j` of the others.
  let handOut := (π.messages write).share fun | (i, true) => keep i | (i, false) => spread i
  let σ := (Pieces.mask size.two_le).share fun | true => masking | false => handOut
  have length (p) : bits (σ.Share p) = (if p ∈ P then bits S else 0) +
      ∑ i, ((if p ∈ P ∩ {i} then c * bits S else 0) + if p ∈ P.erase i then c * bits S else 0) := by
    rw [Pieces.bits_share, Fintype.sum_bool]
    refine congrArg₂ (· + ·) (hm.bits_eq p) ((Pieces.bits_share p).trans ?_)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, (hk _).bits_eq, (hs _).bits_eq, long]
  have predicate (A : Finset (Fin n)) : Γ.predicate (· ∈ A) = true ↔ A ∈ Γ.authorized := by simp [AccessStructure.predicate]
  refine ⟨σ, ⟨fun p hp => σ.subsingleton_share (by simp [length, hp]), fun A hAP authorized card => ?_,
    fun B hBP unauthorized card => ?_⟩, Scheme.ratio_le (by positivity) fun p => ?_⟩
  · obtain ⟨recover, correct⟩ := isFor.1 _ ((predicate A).2 authorized)
    have (i : Fin n) : Nonempty (π.Message i) := ⟨π.encode i true 0 π.nonemptyCoins.some⟩
    have disclosed : (π.messages write).Determine fun p => p.2 = decide (p.1 ∈ A) :=
      ⟨fun w => recover fun i => invFun (write i) (w ⟨(i, i ∈ A), rfl⟩),
        fun s r => (congrArg recover (funext fun i => leftInverse_invFun (write i).injective _)).trans (correct s r)⟩
    refine Pieces.Determine.share (I := fun _ => True) ⟨fun w => w ⟨false, trivial⟩ + w ⟨true, trivial⟩, sub_add_cancel⟩ fun
      | true, _ => hm.enough A (by rw [inter_eq_left.2 hAP, card])
      | false, _ => disclosed.share ?_
    rintro ⟨i, _ | _⟩ hi
    · exact (hs i).enough A (by rw [inter_eq_left.2 (subset_erase.2 ⟨hAP, by simpa using hi⟩), card])
    · have present : i ∈ A := by simpa using hi
      exact (hk i).enough A (card_pos.2 ⟨i, by simp [present, hAP present]⟩)
  · have inside : B ∩ P = B := inter_eq_left.2 hBP
    by_cases small : #B < j
    · have uniform (s : S) : (law fun r => s - r) = unif S := law_bijective (Equiv.subLeft s).bijective
      refine Pieces.Hide.share (I := (· = false)) (fun s s' => ?_) fun | true, _ => hm.too_few B (by rwa [inside])
      have masked (s : S) : (law fun r (b : {b // b = false}) => (Pieces.mask size.two_le).piece s r b) =
          law fun r (_ : {b // b = false}) => s - r := law_congr fun r => funext fun ⟨_, rfl⟩ => rfl
      rw [masked, masked]
      exact law_comp_congr ((uniform s).trans (uniform s').symm) fun x (_ : {b // b = false}) => x
    have undisclosed : (π.messages write).Hide fun p => p.2 = decide (p.1 ∈ B) := fun s s' => by
      have seen (s) : (law fun r (p : {p : Fin n × Bool // p.2 = decide (p.1 ∈ B)}) => (π.messages write).piece s r p) =
          law fun r (p : {p : Fin n × Bool // p.2 = decide (p.1 ∈ B)}) => write p.1.1 (π.view (· ∈ B) s r p.1.1) :=
        law_congr fun r => funext fun p => congrArg (fun b => write p.1.1 (π.encode p.1.1 b s r)) p.2
      rw [seen, seen]
      exact law_comp_congr (isFor.2 _ (Bool.eq_false_iff.2 (mt (predicate B).1 unauthorized)) s s')
        fun m (p : {p : Fin n × Bool // p.2 = decide (p.1 ∈ B)}) => write p.1.1 (m p.1.1)
    refine Pieces.Hide.share (I := (· = true)) (fun s s' => law_congr fun r => funext fun ⟨_, rfl⟩ => rfl) fun
      | false, _ => undisclosed.share ?_
    rintro ⟨i, _ | _⟩ hi
    · exact (hs i).too_few B (by rw [inter_erase, inside, card_erase_of_mem (by simpa using hi)]; omega)
    · exact (hk i).too_few B (by rw [← inter_assoc, inside, inter_singleton_of_notMem (by simpa using hi)]; exact Nat.one_pos)
  · have pos := σ.bits_pos
    have : 0 ≤ c * bits S := by positivity
    rw [length, add_mul, one_mul, add_comm, mul_assoc]
    refine add_le_add ((sum_le_card_nsmul _ _ (c * bits S) fun i _ => ?_).trans_eq (by simp)) (by split_ifs <;> linarith)
    simp only [mem_inter, mem_singleton, mem_erase]
    grind

/-! ## The whole scheme -/

theorem multislice_from_any_protocol : MultisliceFromAnyProtocol := by
  intro S n c Γ π hn hc size room isFor ratio a b hΓ
  have := hΓ.range
  have margin (j v) (P : Finset (Fin n)) (hj : 1 ≤ j) (hP : j + v ≤ #P) :
      ∃ σ : Scheme n S, σ.HasMargin Γ P j v ∧ σ.ratio ≤ n ^ v * (n * c + 1) := by
    induction v generalizing P with
    | zero => simpa using exists_rollCall hc size room isFor ratio hj P
    | succ v ih =>
      obtain ⟨σ, margin, short⟩ := margin_step_for_any_scheme S n _ Γ P j v size room (by omega)
        fun i hi => ih _ (by rw [card_erase_of_mem hi]; omega)
      refine ⟨σ, margin, short.trans ?_⟩
      rw [pow_succ', mul_assoc]
      gcongr
      exact (sub_le_self _ zero_le_one).trans (Nat.cast_le.2 (by simpa using card_le_univ P))
  choose σ margin short using fun v : Fin (b - a + 1) => margin (b - v) v univ (by omega) (by simp; omega)
  obtain ⟨τ, -, hτ⟩ := Scheme.exists_hasThreshold size room univ (Nat.le_add_left 1 b)
  have copy (k) : (Pieces.copies size.two_le (Option (Fin (b - a + 1)))).Determine (· = k) := ⟨fun w => w ⟨k, rfl⟩, fun _ _ => rfl⟩
  refine ⟨(Pieces.copies size.two_le _).share fun | some v => σ v | none => τ, ⟨fun A authorized => ?_, fun B unauthorized => ?_⟩,
    Scheme.ratio_le (by positivity) fun p => ?_⟩
  · by_cases large : b < #A
    · exact (copy none).share fun _ h => h ▸ hτ.enough A (by rwa [inter_univ])
    have : a ≤ #A := not_lt.1 fun small => hΓ.small A small authorized
    let v : Fin (b - a + 1) := ⟨b - #A, by omega⟩
    exact (copy (some v)).share fun _ h => h ▸ (margin v).reconstructs A (subset_univ A) authorized (by simp only [v]; omega)
  · have : #B ≤ b := not_lt.1 fun large => unauthorized (hΓ.large B large)
    exact (Pieces.hide_false _).share fun
      | some v, _ => (margin v).privateFor B (subset_univ B) unauthorized (by omega)
      | none, _ => hτ.too_few B (by rw [inter_univ]; omega)
  · have geometric : (∑ v ∈ range (b - a + 1), n ^ v : ℝ) ≤ 2 * n ^ (b - a) := by
      norm_cast
      linarith [sum_range_succ (n ^ ·) (b - a), Nat.geomSum_lt (s := range (b - a)) hn fun _ => mem_range.1]
    have pos := τ.bits_pos
    rw [Pieces.bits_share, Fintype.sum_option, add_mul, one_mul, add_comm]
    refine add_le_add ((sum_le_sum fun v _ => (σ v).bits_le (short v) p).trans ?_) (by simp [hτ.bits_eq])
    rw [← sum_mul, ← sum_mul, ← sum_range ((n : ℝ) ^ ·)]
    gcongr

/-! ## A secret of one bit -/

/-- Run the protocol independently for each of `ℓ` secrets. -/
def Protocol.parallel {ι : Type} {X : ι → Type} (π : Protocol X S) {ℓ : ℕ} (hℓ : ℓ ≠ 0) : Protocol X (Fin ℓ → S) where
  two_secrets := by
    have := π.two_secrets
    have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    rw [Nat.card_fun, Nat.card_fin]
    exact π.two_secrets.trans (Nat.le_self_pow hℓ _)
  Coins := Fin ℓ → π.Coins
  Message i := Fin ℓ → π.Message i
  encode i a s r k := π.encode i a (s k) (r k)

theorem Protocol.IsFor.parallel {ι : Type} {X : ι → Type} {π : Protocol X S} {f : (∀ i, X i) → Bool} (h : π.IsFor f) {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) : (π.parallel hℓ).IsFor f := by
  refine ⟨fun x hx => ?_, fun x hx s s' => ?_⟩
  · obtain ⟨recover, correct⟩ := h.1 x hx
    exact ⟨fun m k => recover fun i => m i k, fun s r => funext fun k => correct (s k) (r k)⟩
  · refine law_comp_congr (X := fun (r : Fin ℓ → π.Coins) k => π.view x (s k) (r k))
      (Y := fun (r : Fin ℓ → π.Coins) k => π.view x (s' k) (r k)) ?_ fun m i k => m k i
    rw [law_pi_eq_pi fun k => π.view x (s k), law_pi_eq_pi fun k => π.view x (s' k)]
    exact congrArg _ (funext fun k => h.2 x hx _ _)

theorem multislice_from_one_bit_protocol : MultisliceFromOneBitProtocol := by
  intro n c Γ π hn hc isFor ratio a b hΓ
  have hℓ : Nat.clog 2 (n + 1) ≠ 0 := (Nat.clog_pos one_lt_two (by omega)).ne'
  have power (H : Type) [Finite H] : bits (Fin (Nat.clog 2 (n + 1)) → H) = Nat.clog 2 (n + 1) * bits H := by
    rw [bits, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.logb_pow, bits]
  have one : bits Bool = 1 := by simp [bits]
  have card : Nat.card (Fin (Nat.clog 2 (n + 1)) → Bool) = 2 ^ Nat.clog 2 (n + 1) := by simp
  have same : (π.parallel hℓ).ratio = π.ratio := iSup_congr fun i =>
    (congrArg₂ (· / ·) (power (π.Message i)) (power Bool)).trans (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hℓ))
  obtain ⟨σ, realizes, short⟩ := multislice_from_any_protocol _ n c Γ (π.parallel hℓ) hn hc
    (card ▸ Nat.prime_two.isPrimePow.pow hℓ) (card ▸ Nat.le_pow_clog one_lt_two (n + 1)) (isFor.parallel hℓ) (same ▸ ratio) a b hΓ
  -- Share the bit repeated in every coordinate.
  refine ⟨{ two_secrets := π.two_secrets, Coins := σ.Coins, Share := σ.Share, share := fun s => σ.share fun _ => s },
    ⟨fun A hA => ?_, fun B hB s s' => realizes.2 B hB _ _⟩, Scheme.ratio_le (by positivity) fun p => ?_⟩
  · obtain ⟨recover, correct⟩ := realizes.1 A hA
    exact ⟨fun w => recover w ⟨0, Nat.pos_of_ne_zero hℓ⟩, fun s r => congrFun (correct _ r) _⟩
  · exact (σ.bits_le short p).trans_eq (by rw [power, ← mul_assoc])

end LongSecrets
