import KeysThatCompose.Reduction.Packing
import KeysThatCompose.Reduction.Ties.Tournaments

/-!
# A tuple defines a tournament on the letters (Sections 4 and 10.4)

Send three letters to the front, and show a distinguisher the tuple under that key. It ignores the rest of the key, so
its response is a *score* for the three letters, and encrypting the tuple only renames the letters in the scores. If the
swap is noticed, then some score tells `(x, y, z)` from `(y, x, z)`. With `z` fixed, this decides a game between `x`
and `y`. The paper leaves `z` out of the tournament. Here it plays too, and its games are decided by its being `z`.

Scores can only be estimated, and the errors differ between a tuple and its encryption. So the comparisons use a
threshold that is far from all true differences. The threshold and the image of `z` are *hints*, which the solver
guesses.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Complexity Finset

section
variable {n : ℕ} {X β : Type} [MulAction (Key n) X] {x y z : Fin n}

/-! ## Sending three letters to the front -/

def Distinct (x y z : Fin n) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem Distinct.symm (h : Distinct x y z) : Distinct y x z := ⟨h.1.symm, h.2.2, h.2.1⟩

@[simp] theorem distinct_apply (g : Key n) : Distinct (g x) (g y) (g z) ↔ Distinct x y z := by simp [Distinct]

/-- The key sends `x`, `y`, `z` to the first three letters, in this order. -/
def SendsToFront (σ : Key n) (x y z : Fin n) : Prop := (σ x).val = 0 ∧ (σ y).val = 1 ∧ (σ z).val = 2

/-- Follow `σ` by the swap that takes the image of `x` to `p`. -/
def sendTo (p x : Fin n) (σ : Key n) : Key n := Equiv.swap p (σ x) * σ

/-- One such key, made of three swaps. -/
def toFront (x y z : Fin n) : Key n :=
  if h : 2 < n then sendTo ⟨2, h⟩ z (sendTo ⟨1, by omega⟩ y (sendTo ⟨0, by omega⟩ x 1)) else 1

theorem sendsToFront_toFront (large : 2 < n) (h : Distinct x y z) : SendsToFront (toFront x y z) x y z := by
  have self (p x : Fin n) (σ) : sendTo p x σ x = p := Equiv.swap_apply_right _ _
  have other {p q u v : Fin n} {σ : Key n} (old : σ u = q) (hp : q ≠ p) (hu : u ≠ v) : sendTo p v σ u = q := by
    rw [sendTo, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (old ▸ hp) (σ.injective.ne hu), old]
  rw [SendsToFront, toFront, dite_eq_left large, self, other (self ..) (by simp) h.2.2,
    other (other (self ..) (by simp) h.1) (by simp) h.2.1]
  exact ⟨rfl, rfl, rfl⟩

/-- A key that fixes the first three letters commutes with marks. -/
theorem commute_cycle (large : 2 < n) {d : Key n} (fixes : ∀ p : Fin n, p.val < 3 → d p = p) : Commute d (cycle n) := by
  refine mul_inv_eq_iff_eq_mul.1 ?_
  rw [cycle, dite_eq_left large, Equiv.Perm.conj_threeCycle, fixes _ (by simp), fixes _ (by simp), fixes _ (by simp)]

/-! ## Scores -/

/-- A test names a tuple near `V`, by three letters to send to the front and a few marks to change. It also names one of
that tuple's distinguishers, and how often to mark its coordinate. -/
abbrev Test (n : ℕ) : Type := (Fin n × Fin n × Fin n) × Few n × Few n × Coordinate n × Fin 3

/-- The score that a test for the tuple `V` gives to the letters `x`, `y`, `z` of the tuple `Y`. -/
def score (D : Distinguishers n X β) (V Y : Tuple n X) (x y z : Fin n) : Test n → β
  | ((p, q, r), J, J', i, f) => D (remark J J' (toFront p q r • V)) i (mark i ^ f.val • toFront x y z • Y)

/-- By how much `x` in front scores higher than `y` in front. -/
def lead [Sub β] (D : Distinguishers n X β) (V Y : Tuple n X) (x y z : Fin n) (ψ : Test n) : β :=
  score D V Y x y z ψ - score D V Y y x z ψ

variable {D : Distinguishers n X ℝ} {D' : Distinguishers n X ℤ} {V : Tuple n X}

/-- It does not matter which key sends the three letters to the front. -/
theorem IgnoresMasks.toFront (h : IgnoresMasks D) (large : 2 < n) (distinct : Distinct x y z) {σ : Key n}
    (sends : SendsToFront σ x y z) (w Y : Tuple n X) (i : Coordinate n) (f : ℕ) :
    D w i (KeysThatCompose.mark i ^ f • σ • Y) = D w i (KeysThatCompose.mark i ^ f • toFront x y z • Y) := by
  have fixes (p : Fin n) (front : p.val < 3) : (Reduction.toFront x y z * σ⁻¹) p = p := by
    obtain ⟨_, _, _⟩ := sends
    obtain ⟨_, _, _⟩ := sendsToFront_toFront large distinct
    obtain rfl | rfl | rfl : p = σ x ∨ p = σ y ∨ p = σ z := by omega
    all_goals simp [Fin.ext_iff, *]
  refine (h.key w i _ _ fixes).symm.trans (congrArg _ (funext fun k => ?_))
  have commute : Commute (Reduction.toFront x y z * σ⁻¹) (KeysThatCompose.mark i k) := by
    rw [mark_apply]
    split_ifs
    exacts [commute_cycle large fixes, .one_right _]
  simp only [Pi.smul_apply, Pi.smul_apply', Pi.pow_apply]
  rw [← mul_smul, (commute.pow_right f).eq, mul_smul, mul_smul, inv_smul_smul]

/-- Encrypting the tuple only renames the letters in the scores. -/
theorem score_smul (large : 2 < n) (h : IgnoresMasks D) (distinct : Distinct x y z) (g : Key n) (ψ : Test n) :
    score D V (g • V) (g x) (g y) (g z) ψ = score D V V x y z ψ := by
  have sends : SendsToFront (toFront (g x) (g y) (g z) * g) x y z :=
    sendsToFront_toFront large ((distinct_apply g).2 distinct)
  simp only [score, ← h.toFront large distinct sends, mul_smul]

/-- If the swap is noticed once `x` and `y` are in front, then one of them has a clear lead in some test. -/
theorem exists_lead (large : 2 < n) (h : IgnoresMasks D) (distinct : Distinct x y z) {δ : ℝ}
    (notices : NoticesSwap D δ (toFront x y z • V)) : ∃ ψ, δ ≤ lead D V V x y z ψ ∨ δ ≤ lead D V V y x z ψ := by
  obtain ⟨J, J', i, f, notices⟩ := notices
  obtain ⟨hx, hy, hz⟩ := sendsToFront_toFront large distinct
  have sends : SendsToFront (firstSwap n * toFront x y z) y x z := by
    simp [SendsToFront, firstSwap_val large, hx, hy, hz]
  rw [← mul_smul (firstSwap n), h.toFront large distinct.symm sends, le_abs, neg_sub] at notices
  exact ⟨((x, y, z), J, J', i, f), notices.symm⟩

/-! ## Comparing estimated scores -/

/-- The number of leads that have to be compared with the threshold. -/
def comparisons (n : ℕ) : ℕ := Fintype.card (Fin n × Fin n × Test n)

/-- Some multiple of 9 is more than 4 away from each of the given numbers. -/
theorem exists_clear_threshold {ι : Type} [Fintype ι] (v : ι → ℝ) :
    ∃ k : Fin (Fintype.card ι + 1), ∀ i, 4 < |v i - 9 * k.val| := by
  by_contra! crowded
  choose i near using crowded
  have injective : Function.Injective i := fun k l same => by
    have hk := abs_le.1 (near k)
    have hl := abs_le.1 (near l)
    rw [same] at hk
    have : k.val < l.val + 1 := by exact_mod_cast (by linarith [hk.1, hl.2] : (k.val : ℝ) < l.val + 1)
    have : l.val < k.val + 1 := by exact_mod_cast (by linarith [hk.2, hl.1] : (l.val : ℝ) < k.val + 1)
    omega
  simpa using Fintype.card_le_of_injective i injective

/-- A threshold, in units of 9, and the letter that stands third. -/
abbrev Hint (n : ℕ) : Type := Fin (comparisons n + 1) × Fin n

open Classical in
/-- What speaks for `x` in its game against `y`: whether it is the special letter, and the tests in which it leads. -/
def merits (D' : Distinguishers n X ℤ) (V Y : Tuple n X) (hint : Hint n) (x y : Fin n) : Bool × Finset (Test n) :=
  (x = hint.2, univ.filter fun ψ => Distinct x y hint.2 ∧ 9 * (hint.1.val : ℤ) < lead D' V Y x y hint.2 ψ)

/-- The games between the letters of `Y`. Any fixed order on merits will do to decide them. -/
def games (D' : Distinguishers n X ℤ) (V Y : Tuple n X) (hint : Hint n) : Games n := fun x y =>
  ¬enc (merits D' V Y hint x y) ≤ enc (merits D' V Y hint y x)

/-- The tuple has a tournament, whose image under any key can be read off the encrypted tuple, given the right hint. -/
def HasTournament (D' : Distinguishers n X ℤ) (V : Tuple n X) : Prop :=
  ∃ Γ, IsTournament Γ ∧ ∀ g : Key n, ∃ hint, games D' V (g • V) hint = relabel g Γ

open Classical in
/-- With a clear threshold, the estimates on any encryption of `V` give the true merits on `V`. -/
theorem merits_smul (large : 2 < n) (h : IgnoresMasks D) (accurate : ∀ w i y, |D' w i y - D w i y| ≤ 2)
    {k : Fin (comparisons n + 1)} (clear : ∀ ψ, 4 < |lead D V V x y z ψ - 9 * k.val|) (g : Key n) :
    merits D' V (g • V) (k, g z) (g x) (g y) =
      (decide (x = z), univ.filter fun ψ => Distinct x y z ∧ 9 * k.val < lead D V V x y z ψ) := by
  refine Prod.ext (by simp [merits]) (filter_congr fun ψ _ => ?_)
  rw [distinct_apply]
  refine and_congr_right fun distinct => ?_
  have close {x y} (distinct : Distinct x y z) :
      |score D' V (g • V) (g x) (g y) (g z) ψ - score D V V x y z ψ| ≤ 2 := by
    rw [← score_smul large h distinct g]
    exact accurate _ _ _
  obtain ⟨_, _⟩ := abs_le.1 (close distinct)
  obtain ⟨_, _⟩ := abs_le.1 (close distinct.symm)
  have clear := lt_abs.1 (clear ψ)
  simp only [lead] at clear ⊢
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  rcases clear with _ | _ <;> constructor <;> intro <;> linarith

/-- **A tuple has a tournament** if, for a fixed third letter, the swap of any two other letters is noticed. -/
theorem hasTournament_of_notices (large : 2 < n) (h : IgnoresMasks D) (accurate : ∀ w i y, |D' w i y - D w i y| ≤ 2)
    (notices : ∀ x y, Distinct x y z → NoticesSwap D (9 * comparisons n + 1) (toFront x y z • V)) :
    HasTournament D' V := by
  obtain ⟨k, clear⟩ : ∃ k : Fin (comparisons n + 1), _ :=
    exists_clear_threshold fun p : Fin n × Fin n × Test n => lead D V V p.1 p.2.1 z p.2.2
  have truth (x y) := merits_smul large h accurate fun ψ => clear (x, y, ψ)
  have differ {x y} (ne : x ≠ y) : merits D' V V (k, z) x y ≠ merits D' V V (k, z) y x := by
    have plain (x y) := truth x y 1
    simp only [one_smul, Equiv.Perm.one_apply] at plain
    simp only [plain, ne_eq, Prod.mk.injEq, decide_eq_decide, Finset.ext_iff, mem_filter, mem_univ, true_and]
    rintro ⟨special, same⟩
    have distinct : Distinct x y z := by grind [Distinct]
    obtain ⟨ψ, leads⟩ := exists_lead large h distinct (notices x y distinct)
    have low : (k.val : ℝ) ≤ comparisons n := Nat.cast_le.2 k.is_le
    have same := same ψ
    simp only [distinct, distinct.symm, true_and, lead] at same leads
    rcases leads with _ | _
    exacts [by linarith [same.1 (by linarith), k.val.cast_nonneg (α := ℝ)],
      by linarith [same.2 (by linarith), k.val.cast_nonneg (α := ℝ)]]
  refine ⟨games D' V V (k, z), ⟨by simp [games], fun x y ne => ?_⟩, fun g => ⟨(k, g z), funext₂ fun x y => ?_⟩⟩
  · rcases (enc_injective.ne (differ ne)).lt_or_gt with lt | lt <;> simp [games, lt.le, lt.not_ge]
  · obtain ⟨x, rfl⟩ := g.surjective x
    obtain ⟨y, rfl⟩ := g.surjective y
    have same (x y) := (truth x y g).trans (truth x y 1).symm
    simp [games, same]

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ} {X : α → Type} [∀ a, Coded (X a)] [∀ a, MulAction (Key (n a)) (X a)]

@[ptime] theorem ptime_toFront {x y z : ∀ a, Fin (n a)} (hn : PTime e n) (hx : PTime e x) (hy : PTime e y)
    (hz : PTime e z) : PTime e fun a => toFront (x a) (y a) (z a) := by
  unfold toFront sendTo
  ptime

theorem listed_test (hn : PTime e n) : Listed e fun a => Test (n a) := by
  have : Listed e fun a => Few (n a) := .card_le_const (by ptime) 3
  ptime

@[ptime] theorem ptime_comparisons (hn : PTime e n) : PTime e fun a => comparisons (n a) :=
  .fintypeCard (.prod (.fin hn) (.prod (.fin hn) (listed_test hn)))

variable {D' : ∀ a, Distinguishers (n a) (X a) ℤ} {V Y : ∀ a, Tuple (n a) (X a)} {x y z : ∀ a, Fin (n a)}
  {hint : ∀ a, Hint (n a)}

theorem ptime_remark {J J' : ∀ a, Few (n a)} (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (hJ : PTime e J)
    (hJ' : PTime e J') (hV : PTime e V) : PTime e fun a => remark (J a) (J' a) (V a) := by
  unfold remark marks
  ptime

theorem ptime_score {ψ : ∀ a, Test (n a)} (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n)
    (h : PDistinguishers e D') (hV : PTime e V) (hY : PTime e Y) (hx : PTime e x) (hy : PTime e y) (hz : PTime e z)
    (hψ : PTime e ψ) : PTime e fun a => score (D' a) (V a) (Y a) (x a) (y a) (z a) (ψ a) := by
  have run := h.run
  have marking : PTime e fun a => mark (ψ a).2.2.2.1 ^ (ψ a).2.2.2.2.val :=
    .lam (by ptime) (.permPow (ptime_mark hn hψ.snd.snd.snd.fst).unlam hψ.snd.snd.snd.snd.finVal.weaken)
  simp only [score]
  ptime [ptime_remark]

theorem ptime_merits (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (h : PDistinguishers e D')
    (hV : PTime e V) (hY : PTime e Y) (hhint : PTime e hint) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => merits (D' a) (V a) (Y a) (hint a) (x a) (y a) := by
  have tests := listed_test hn
  unfold merits lead Distinct
  ptime [ptime_score]

theorem ptime_games (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n) (h : PDistinguishers e D')
    (hV : PTime e V) (hY : PTime e Y) (hhint : PTime e hint) : PTime e fun a => games (D' a) (V a) (Y a) (hint a) := by
  unfold games
  ptime [PDec.enc_le, ptime_merits]

end KeysThatCompose.Reduction
