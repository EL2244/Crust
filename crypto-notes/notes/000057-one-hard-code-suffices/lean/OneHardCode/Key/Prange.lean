import OneHardCode.Key.Span
import OneHardCode.Objects.Code
import OneHardCode.Stretch.Combine
import Shared.Probability.RandomLinear
import Shared.Probability.Triangular

/-!
# Prange's guess as a key

The positions of `w` errors take `w log n` bits, but Prange's algorithm needs only `2 ^ O(w)` guesses of a small set that contains
them. So the name of a good guess is a key of `O(w)` bits. The ciphertext is the syndrome plus a random encoding of the message.
Whoever has the key removes the syndrome by linear algebra.

This is the idea of the paper's Section 3 and Lemma 16.11, with two changes. There the key marks intervals of positions, and here
it selects positions by random linear equations. There the key holder computes further parities of the syndrome, and here tests
each bit of the message by membership in a span.
-/

noncomputable section
namespace OneHardCode.Key
open Complexity Cryptography Fintype Matrix Stretch

variable {n r w c κ ℓ k : ℕ} {ε : ℝ}

/-! ## The guesses -/

/-- The key selects the position `j` if it satisfies `c` public linear equations. So it selects a fraction `2 ^ (-c)` of them. -/
def Selects (P : Matrix (Fin n × Fin c) (Fin κ) F2) (b : Fin n → Str c) (key : Str κ) (j : Fin n) : Prop :=
  b j = fun t => (P *ᵥ key) (j, t)

/-- Almost always some key selects all the errors, if keys have a little more than `c w` bits. -/
theorem pr_no_key (b : Fin n → Str c) {e : Str n} (sparse : hammingNorm e ≤ w) :
    ((unif (Matrix (Fin n × Fin c) (Fin κ) F2)).pr fun P => ¬∃ key, ∀ j, e j ≠ 0 → Selects P b key j) ≤ 2 ^ (w * c) / 2 ^ κ := by
  have dependent := pr_rank_ne_card_height_le (m := {j // e j ≠ 0} × Fin c) (n := Fin κ) (K := F2)
  rw [← law_submatrix (r := Prod.map Subtype.val id) (c := id) (Subtype.val_injective.prodMap Function.injective_id)
    Function.injective_id, pr_law] at dependent
  refine le_trans (le_trans (Law.pr_mono _ ?solvable) dependent) ?few
  case solvable =>
    intro P fails full
    obtain ⟨key, solves⟩ := rank_eq_card_height_iff_surjective.1 full fun q => b q.1 q.2
    exact fails ⟨key, fun j error => funext fun t => (congrFun solves (⟨j, error⟩, t)).symm⟩
  case few =>
    simp only [ZMod.card, Nat.cast_ofNat, card_prod, card_fin, card_subtype]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right c sparse)) (by positivity)

/-- Some key selects columns of `G` that add up to the encoding under `E` of a nonzero message. -/
def Ambiguous (G : Fin n → Str r) (P : Matrix (Fin n × Fin c) (Fin κ) F2) (b : Fin n → Str c) (E : Fin ℓ → Str r) : Prop :=
  ∃ (key : Str κ) (message : Str ℓ) (y : Str n),
    (∀ j, y j ≠ 0 → Selects P b key j) ∧ message ≠ 0 ∧ codeword E message = codeword G y

/-- That is unlikely if the rows outnumber the selected columns. This is where the linear number of rows is used. -/
theorem pr_ambiguous (G : Fin n → Str r) (P : Matrix (Fin n × Fin c) (Fin κ) F2) :
    (((unif (Fin n → Str c)).prod (unif (Fin ℓ → Str r))).pr fun q => Ambiguous G P q.1 q.2) ≤
      2 ^ κ * (2 ^ ℓ * ((1 + 1 / 2 ^ c) ^ n * (1 / 2 ^ r))) := by
  refine (Law.pr_exists_le_card_mul_const _ fun key => Law.pr_exists_le_card_mul_const _
    (p := (1 + 1 / 2 ^ c) ^ n * (1 / 2 ^ r)) fun message => (Law.pr_exists_le _ _).trans ?_).trans_eq (by simp)
  have total := Fintype.prod_sum fun (_ : Fin n) (a : F2) => if a = 0 then (1 : ℝ) else 1 / 2 ^ c
  rw [F2.sum_univ, ite_eq_left rfl, ite_eq_right one_ne_zero, Finset.prod_const, Finset.card_univ, card_fin] at total
  rw [total, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => (Law.pr_prod_and _ _ (fun b => ∀ j, y j ≠ 0 → Selects P b key j)
    fun E => message ≠ 0 ∧ codeword E message = codeword G y).trans_le
    (mul_le_mul (le_of_eq ?_) ?_ (Law.pr_nonneg _ _) (Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity))
  · rw [unif_pi]
    refine (Law.pr_pi_forall _ fun j (v : Str c) => y j ≠ 0 → v = fun t => (P *ᵥ key) (j, t)).trans
      (Finset.prod_congr rfl fun j _ => ?_)
    split_ifs with zero
    · exact Law.pr_eq_one _ fun _ ne => (ne zero).elim
    · exact (Law.pr_congr _ fun _ => imp_iff_right zero).trans ((pr_unif_eq _).trans (by simp))
  · by_cases zero : message = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
    · exact (Law.pr_mono _ fun _ h => h.2).trans_eq ((pr_eq_of_unif (law_sum_smul (V := Str r) zero) _).trans (by simp))

/-! ## Decryption is Prange's algorithm -/

/-- The public coins: the two sides of the equations that select positions, and the encodings of the message bits. -/
abbrev Coins (n r c κ ℓ : ℕ) : Type := Matrix (Fin n × Fin c) (Fin κ) F2 × (Fin n → Str c) × (Fin ℓ → Str r)

/-- The coins, the columns of the code, and the sum of a syndrome and the encoded message. -/
abbrev Ciphertext (n r c κ ℓ : ℕ) : Type := Coins n r c κ ℓ × (Fin n → Str r) × Str r

open Classical in
/-- The selected columns of the code, and the encodings of all message bits except bit `i`. -/
def others (G : Fin n → Str r) (P : Matrix (Fin n × Fin c) (Fin κ) F2) (b : Fin n → Str c) (E : Fin ℓ → Str r) (key : Str κ)
    (i : Fin ℓ) : Fin n ⊕ Fin ℓ → Str r :=
  Sum.elim (fun j => (if Selects P b key j then 1 else 0 : F2) • G j) fun i' => (if i' = i then 0 else 1 : F2) • E i'

open Classical in
/-- Bit `i` of the message is zero if the others explain the sum. -/
def decrypt (i : Fin ℓ) : Ciphertext n r c κ ℓ × Str κ → F2
  | (((P, b, E), G, sum), key) => if sum ∈ code (others G P b E key i) then 0 else 1

/-- With a key that selects all the errors, the test reads bit `i`, unless the coins are ambiguous. -/
theorem mem_others {G : Fin n → Str r} {P : Matrix (Fin n × Fin c) (Fin κ) F2} {b E key} {e : Str n}
    (unique : ¬Ambiguous (ℓ := ℓ) G P b E) (good : ∀ j, e j ≠ 0 → Selects P b key j) (message : Str ℓ) (i : Fin ℓ) :
    codeword G e + codeword E message ∈ code (others G P b E key i) ↔ message i = 0 := by
  classical
  have value (s) : codeword (others G P b E key i) s = (codeword G fun j => if Selects P b key j then s (.inl j) else 0) +
      codeword E fun i' => if i' = i then 0 else s (.inr i') := by
    rw [others, codeword_sumElim]
    simp only [codeword_def, smul_smul, mul_ite, mul_one, mul_zero]
  rw [mem_code]
  constructor
  · rintro ⟨s, eq⟩
    by_contra one
    refine unique ⟨key, message + fun i' => if i' = i then 0 else s (.inr i'),
      e + fun j => if Selects P b key j then s (.inl j) else 0,
      fun j ne => by_contra fun no => no (good j (by simpa [no] using ne)), fun zero => one (by simpa using congrFun zero i), ?_⟩
    rw [value] at eq
    rw [codeword_add, codeword_add, eq_sub_of_add_eq eq]
    cancel_pairs
  · refine fun zero => ⟨Sum.elim e message,
      (value _).trans (congrArg₂ (codeword G · + codeword E ·) (funext fun j => ?_) (funext fun i' => ?_))⟩
    · split_ifs with selected
      exacts [rfl, (not_not.1 (mt (good j) selected)).symm]
    · split_ifs with same
      exacts [same ▸ zero.symm, rfl]

/-- Decryption has quasi-polynomial formulas. -/
theorem shallow_decrypt {d : ℕ} (size : r + n + ℓ + c + 1 < 2 ^ d) (short : κ ≤ r) (i : Fin ℓ) :
    Shallow (decrypt (n := n) (r := r) (c := c) (κ := κ) i) (16 * (d + 1) ^ 2) := by
  classical
  let X := Ciphertext n r c κ ℓ × Str κ
  have selects (j : Fin n) : Shallow (fun x : X => if Selects x.1.1.1 x.1.1.2.1 x.2 j then 1 else 0) (0 + 1 + d + 1 + d) := by
    have equation (u : Fin c) := (Shallow.sum (s := Finset.univ) (k := d)
      (fun (v : Fin κ) _ => (Shallow.leaf (fun x : X => x.1.1.1 (j, u) v) 0).mul (.leaf (fun x : X => x.2 v) 0))
      (by rw [Finset.card_univ, card_fin]; omega)).add (.leaf (fun x : X => x.1.1.2.1 j u + 1) _)
    exact (Shallow.prod equation (by rw [card_fin]; omega)).congr fun x => F2.prod_eq_ite _ _ <| funext_iff.trans <|
      forall_congr' fun u => ((by decide : ∀ p q : F2, p = q ↔ q + (p + 1) = 1) _ _).trans (imp_iff_right (Finset.mem_univ u)).symm
  have columns (j t) :
      Shallow (fun x : X => others x.1.2.1 x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 i j t) (0 + 1 + d + 1 + d + 1) := by
    rcases j with j | i'
    · exact (selects j).mul (.leaf (fun x : X => x.1.2.1 j t) _)
    · exact .leaf (fun x : X => (if i' = i then 0 else 1 : F2) * x.1.1.2.2 i' t) _
  have test := Shallow.outside (k := d) columns (fun t => .leaf (fun x : X => x.1.2.2 t) _) (by rw [card_fin]; omega)
    (by rw [card_sum, card_fin, card_fin]; omega)
  exact (test.congr fun _ => rfl).mono (by linarith only [d.zero_le, (d ^ 2).zero_le])

/-- For any code and any sparse error, almost all coins leave a key that decrypts. A guess selects about `a` positions. -/
theorem pr_not_decrypted {a : ℕ} (selected : n ≤ 2 ^ c * a) (long : w * c + (k + 1) ≤ κ) (room : κ + ℓ + 2 * a + (k + 1) ≤ r)
    (G : Fin n → Str r) {e : Str n} (sparse : hammingNorm e ≤ w) (message : Str ℓ) :
    ((unif (Coins n r c κ ℓ)).pr fun ω =>
      ¬∃ key, ∀ i, decrypt i ((ω, G, codeword G e + codeword ω.2.2 message), key) = message i) ≤ 1 / 2 ^ k := by
  have no_key : ((unif (Coins n r c κ ℓ)).pr fun ω => ¬∃ key, ∀ j, e j ≠ 0 → Selects ω.1 ω.2.1 key j) ≤ 1 / 2 ^ k / 2 := by
    rw [← unif_prod_unif, Law.pr_prod']
    refine Law.ex_le_const _ fun q => (pr_no_key q.1 sparse).trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ one_le_two long
  have subsets : (1 + 1 / 2 ^ c : ℝ) ^ n ≤ 2 ^ (2 * a) := by
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) selected).trans ?_
    rw [pow_mul, pow_mul]
    refine pow_le_pow_left₀ (by positivity) (le_trans (by simp) ((Real.one_add_inv_pow_le_exp (n := 2 ^ c)).trans ?_)) a
    linarith [Real.exp_one_lt_three]
  have ambiguous : ((unif (Coins n r c κ ℓ)).pr fun ω => Ambiguous G ω.1 ω.2.1 ω.2.2) ≤ 1 / 2 ^ k / 2 := by
    rw [← unif_prod_unif, ← unif_prod_unif, Law.pr_prod]
    refine Law.ex_le_const _ fun P => (pr_ambiguous G P).trans ?_
    calc _ ≤ (2 : ℝ) ^ κ * (2 ^ ℓ * (2 ^ (2 * a) * (1 / 2 ^ (κ + ℓ + 2 * a + (k + 1))))) := by
          gcongr _ * (_ * ?_)
          exact mul_le_mul subsets (one_div_pow_le_one_div_pow_of_le one_le_two room) (by positivity) (by positivity)
      _ = _ := by simp only [pow_add, pow_one]; field_simp
  refine le_trans (Law.pr_le_add _ fun ω fails => ?_) ((add_le_add no_key ambiguous).trans_eq (add_halves _))
  refine imp_iff_not_or.1 fun ⟨key, good⟩ => by_contra fun unique => fails ⟨key, fun i => ?_⟩
  simp only [decrypt, mem_others unique good]
  rcases F2.eq_zero_or_one (message i) with bit | bit <;> simp [bit]

/-- **The cipher with a short key.** Its key has `O(w)` bits, and it is as secure as the code. -/
theorem prange {a d : ℕ} (hard : HardCode n r w ε) (pos : 0 < k) (selected : n ≤ 2 ^ c * a) (long : w * c + (k + 1) ≤ κ)
    (room : κ + ℓ + 2 * a + (k + 1) ≤ r) (size : r + n + ℓ + c + 1 < 2 ^ d) :
    FormulaCipher κ ℓ (2 ^ (16 * (d + 1) ^ 2)) (1 / 2 ^ k + ε) := by
  obtain ⟨μ, sparse, hidden⟩ := hard.single
  let coins := unif (Coins n r c κ ℓ)
  refine ⟨.of F2 (Ciphertext n r c κ ℓ), decrypt, shallow_decrypt size (by omega), hides_of_mostly (P := Ciphertext n r c κ ℓ)
    (coins.bind fun ω => μ.bind fun p => law fun U : Str r => (ω, p.1, U))
    ((one_div_pow_lt_one_div_pow_of_lt one_lt_two pos).trans_eq (by simp)) fun message => ?_⟩
  refine ⟨coins.bind fun ω => μ.map fun p => (ω, p.1, codeword p.1 p.2 + codeword ω.2.2 message),
    Near.bind _ fun ω _ => ?_, ?_⟩
  · -- The syndrome is a one-time pad.
    exact (hidden.add (σ' := fun p => p.1) (fun _ => codeword ω.2.2 message) fun _ => rfl).replace fun p U => (ω, p.1, U)
  · rw [Law.pr_bind]
    exact (Law.ex_comm coins μ _).trans_le <| Law.ex_le_const_support _ fun p mem =>
      pr_not_decrypted selected long room p.1 (sparse p mem) message

end OneHardCode.Key
