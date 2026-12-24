import NearLinearGoldreich.Hint.Samples

/-! # Encrypting labels under the bits that select them (Section 11.1)

A noisy parity encrypts a bit. If one of its positions is reported as a neighboring position, then the message changes by
the sum of two neighboring secret bits. These sums are the hidden bits. So anyone who has samples can encrypt the labels
that the hidden bits select, and anyone who has the hidden bits can decrypt.

In the paper, neighbors are consecutive positions on a cycle. Ours differ in one bit. Moving to a neighbor is then an
involution, so that every sample can be used as it comes and none have to be sorted. -/
noncomputable section
namespace NearLinearGoldreich.Labels
open Finset Function Pke Recovery
open Pke.F2 (sign)

variable {m v K G : ℕ} {J Coin : Type} {e : Coin → F2}

/-! ## The hidden bits -/

/-- A secret, a direction and a position. -/
abbrev Edge (v K : ℕ) : Type := Fin K × Fin v × V v
/-- The sum of the secret bits at the two ends of an edge. -/
def hiddenBits (σ : Secrets v K) (i : Edge v K) : F2 := σ i.1 (update i.2.2 i.2.1 0) + σ i.1 (update i.2.2 i.2.1 1)

theorem apply_flip (σ : Secrets v K) (a j x) (Δ : F2) : σ a (update x j (x j + Δ)) = σ a x + Δ * hiddenBits σ (a, j, x) := by
  have affine (f : F2 → F2) (c : F2) : f c = f 0 + c * (f 0 + f 1) := by
    rcases F2.eq_zero_or_one c with rfl | rfl <;> generalize f 0 = p <;> generalize f 1 = q <;> revert p q <;> decide
  have here := affine (fun c => σ a (update x j c)) (x j)
  rw [update_eq_self] at here
  rw [affine (fun c => σ a (update x j c)) (x j + Δ), here, add_mul, ← add_assoc]
  rfl

/-- The first j bits of x, followed by zeros. -/
def firstBits (j : ℕ) (x : V v) : V v := fun i => if i.1 < j then x i else 0
/-- The sum of the hidden bits along a path from 0 to x. -/
def integrate (c : Edge v K → F2) : Secrets v K := fun a x => ∑ j, x j * c (a, j, firstBits j x)

/-- The hidden bits determine every secret up to a constant. -/
theorem integrate_hiddenBits (σ : Secrets v K) : integrate (hiddenBits σ) = fun a x => σ a x + σ a 0 := by
  funext a x
  have telescope (f : ℕ → F2) : ∑ j : Fin v, (f (j + 1) - f j) = f v - f 0 := by rw [← sum_range_sub, sum_range]
  have step (j : Fin v) : firstBits (j + 1) x = update (firstBits j x) j (firstBits j x j + x j) := funext fun i => by
    by_cases h : i = j
    · simp [firstBits, h]
    · have := Fin.val_ne_of_ne h
      rw [update_of_ne h]
      exact if_congr (by omega) rfl rfl
  refine (sum_congr rfl fun j _ => ?_).trans ((telescope fun j => σ a (firstBits j x)).trans ?_)
  · rw [step, apply_flip σ a]
    ring
  · rw [show firstBits v x = x from funext fun i => ite_eq_left i.2, show firstBits 0 x = 0 from funext fun i => ite_eq_right (Nat.not_lt_zero _),
      CharTwo.sub_eq_add]

theorem small_integrate (large : 0 < m) (hv : v ≤ m) (hK : K ≤ 2 ^ m) : Recovery.Small m 8 (integrate (v := v) (K := K)) :=
  .pi (a := 7) (by simpa using hK) fun a => .pi (a := 6) (by simpa using Nat.pow_le_pow_right two_pos hv) fun x =>
    small_xor (a := 4) (by simpa using hv.trans m.lt_two_pow_self.le) fun j =>
      (Small.proj (f := fun c : Edge v K → F2 => c (a, j, firstBits j x)) (by fun_prop)).table (x j * ·)
        (by rwa [len_F2]) (by rwa [len_F2])

/-! ## Encryption and decryption -/

/-- The samples come in groups of G. A group has a secret, a direction, a side and one of the bits J of a label. -/
abbrev Team (v K : ℕ) (J : Type) : Type := Fin K × Fin v × F2 × J
/-- The edge that a sample serves, if its position in the secret of its group is x. -/
def served (g : Team v K J) (x : V v) : Edge v K := (g.1, g.2.1, update x g.2.1 g.2.2.1)
/-- The secrets, and the positions and the noise of all samples. -/
abbrev Coins (v K G : ℕ) (J Coin : Type) : Type := Secrets v K × (Team v K J × Fin G → Positions v K × Coin)
abbrev Ciphertext (v K G : ℕ) (J : Type) : Type := (Team v K J × Fin G → Positions v K × F2) × F2

/-- Each sample masks a bit of the label of its edge. The last bit is the paper's γ. -/
def encrypt (e : Coin → F2) (ω : Coins v K G J Coin) (M : Edge v K → J → F2) : Ciphertext v K G J :=
  (fun i => ((ω.2 i).1, (noisySample e ω.1 (ω.2 i)).2 + M (served i.1 ((ω.2 i).1 i.1.1)) i.1.2.2.2), sumAt ω.1 0)

/-- The group that holds bit l of the label of the edge i. -/
def teamOf (i : Edge v K) (l : J) : Team v K J := (i.1, i.2.1, i.2.2 i.2.1, l)

/-- Every sample of the group casts two votes. Those of a sample at another position cancel. -/
def vote (x : Ciphertext v K G J × Secrets v K) (i : Edge v K) (l : J) : F2 := most fun t : Fin G × F2 =>
  if (x.1.1 (teamOf i l, t.1)).1 i.1 = i.2.2 then (x.1.1 (teamOf i l, t.1)).2 + x.1.2 + sumAt x.2 (x.1.1 (teamOf i l, t.1)).1 else t.2

def decrypt (x : Ciphertext v K G J × (Edge v K → F2)) : Edge v K → J → F2 := vote (x.1, integrate x.2)

theorem small_decrypt [Fintype J] (hv : v + 3 ≤ m) (hK : K ≤ 2 ^ m) (hG : G * 2 ≤ 2 ^ m) (hJ : Fintype.card J ≤ 2 ^ m)
    (edges : Fintype.card (Edge v K) ≤ 2 ^ m) : Recovery.Small m 12 (decrypt (v := v) (K := K) (G := G) (J := J)) := by
  have votes : Recovery.Small m 11 (vote (v := v) (K := K) (G := G) (J := J)) :=
    .pi (a := 10) edges fun i => .pi (a := 9) hJ fun l => Small.most (a := 7) (by simpa using hG) fun t =>
      ((Small.proj (f := fun x : Ciphertext v K G J × Secrets v K =>
          ((x.1.1 (teamOf i l, t.1)).1 i.1, (x.1.1 (teamOf i l, t.1)).2, x.1.2)) (by fun_prop)).pair
        (small_parity (σ := fun x => x.2) (π := fun x => (x.1.1 (teamOf i l, t.1)).1) (by omega) hK (by fun_prop) (by fun_prop))).table
        (fun p : (V v × F2 × F2) × F2 => if p.1.1 = i.2.2 then p.1.2.1 + p.1.2.2 + p.2 else t.2)
        (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; omega) (by rw [len_F2]; omega)
  exact votes.comp (b := 9) ((Small.proj (f := Prod.fst) (by fun_prop)).pair (b := 8) fun large =>
    (small_integrate (by omega) (by omega) hK large).comp_proj (f := Prod.snd) (by fun_prop))

/-- What a sample adds to the margin of the right answer. -/
def margin (e : Coin → F2) (i : Edge v K) (s : Positions v K × Coin) : ℝ := (if s.1 i.1 = i.2.2 then 1 else 0) * sign (e s.2)

theorem decrypt_encrypt (ω : Coins v K G J Coin) (M : Edge v K → J → F2) {i l} (h : 0 < ∑ t, margin e i (ω.2 (teamOf i l, t))) :
    decrypt (encrypt e ω M, hiddenBits ω.1) i l = M i l := by
  refine most_eq (lt_of_lt_of_eq (mul_pos two_pos h) ?_)
  rw [Fintype.sum_prod_type, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [encrypt, margin, noisySample, integrate_hiddenBits, F2.sum_univ]
  generalize ω.2 (teamOf i l, t) = s
  by_cases here : s.1 i.1 = i.2.2
  · have edge : served (teamOf i l) (s.1 (teamOf i l).1) = i := by simp [served, teamOf, here]
    have sums : sumAt (fun a x => ω.1 a x + ω.1 a 0) s.1 = sumAt ω.1 s.1 + sumAt ω.1 0 := sum_add_distrib
    simp only [here, ite_true, edge, sums, (by decide : ∀ p n x γ : F2, p + n + x + γ + (p + γ) = x + n)]
    rw [F2.sign_add, show (teamOf i l).2.2.2 = l from rfl]
    rcases F2.eq_zero_or_one (M i l) with h | h <;> simp only [h, F2.sign_zero, F2.sign_one] <;> ring
  · simp [here]

/-- With G ≥ 8 k 2^v/b² samples in a group, each bit of a label is lost with probability at most 2^-k. -/
theorem decryption_error [Fintype J] [Finite Coin] [Nonempty Coin] {k : ℕ} (pos : 0 ≤ bias e)
    (many : (k : ℝ) ≤ G * (bias e ^ 2 * (1 / 2 ^ v) / 8)) :
    ((unif (Coins v K G J Coin)).pr fun ω => ∃ M, decrypt (encrypt e ω M, hiddenBits ω.1) ≠ M) ≤
      Fintype.card (Edge v K × J) * (1 / 2) ^ k := by
  have lost (ω : Coins v K G J Coin) (M) (wrong : decrypt (encrypt e ω M, hiddenBits ω.1) ≠ M) :
      ∃ p : Edge v K × J, ∑ t, margin e p.1 (ω.2 (teamOf p.1 p.2, t)) ≤ 0 := by
    by_contra good
    exact wrong (funext₂ fun i l => decrypt_encrypt ω M (not_le.1 fun h => good ⟨(i, l), h⟩))
  refine le_trans (Law.pr_mono _ fun ω h => Exists.elim h (lost ω)) (Law.pr_exists_le_card_mul_const _ fun ⟨i, l⟩ => ?_)
  have hit : ((unif (Positions v K)).ex fun π => if π i.1 = i.2.2 then 1 else 0) = 1 / 2 ^ v := by
    rw [← Law.pr_eq, pr_eq_of_unif (law_apply i.1)]
    simp
  have square (s) : margin e i s ^ 2 = if s.1 i.1 = i.2.2 then 1 else 0 := by
    unfold margin
    rcases F2.eq_zero_or_one (e s.2) with h | h <;> split_ifs <;> simp only [h, F2.sign_zero, F2.sign_one] <;> ring
  have tail := pr_sum_nonpos (I := Fin G) (X := margin e i) (p := 1 / 2 ^ v) (k := k)
    (fun s => (sq_le_one_iff_abs_le_one _).1 (by rw [square]; split_ifs <;> norm_num)) pos (abs_le.1 (abs_bias_le e)).2
    ((ex_congr _ square).trans ((ex_of_law (e := Prod.fst) (law_fst (Ξ := Coin) fun π : Positions v K => π)
      fun π => if π i.1 = i.2.2 then 1 else 0).trans hit)).le
    (by rw [unif_prod, mul_comm, ← hit]; exact (Law.ex_prod_mul ..).ge) (by simpa using many)
  rw [← pr_of_law (law_restrict (e := fun t : Fin G => (teamOf i l, t)) fun _ _ h => (Prod.ext_iff.1 h).2),
    ← pr_unif_snd (Ξ := Secrets v K)] at tail
  exact tail

/-! ## Encrypting the selected labels from samples -/

variable (Y : Edge v K → F2 → J → F2)

/-- A sample moves to the other end of its edge if the two labels of the edge differ in its bit. -/
def move (g : Team v K J) (a : Fin K) (x : V v) : V v :=
  update x g.2.1 (x g.2.1 + if a = g.1 then Y (served g x) 0 g.2.2.2 + Y (served g x) 1 g.2.2.2 else 0)

theorem served_move (g a x) : served g (move Y g a x) = served g x := by simp [served, move]

theorem move_move (g a x) : move Y g a (move Y g a x) = x := by
  rw [move, served_move]
  simp only [move, update_idem, update_self, CharTwo.add_cancel_right, update_eq_self]

def simulate (γ : F2) (u : Team v K J × Fin G → Positions v K × F2) : Ciphertext v K G J :=
  (fun i => (fun a => move Y i.1 a ((u i).1 a), (u i).2 + Y (served i.1 ((u i).1 i.1.1)) 0 i.1.2.2.2), γ)

/-- The coins with all positions moved. -/
def moved (ω : Coins v K G J Coin) : Coins v K G J Coin := (ω.1, fun i => (fun a => move Y i.1 a ((ω.2 i).1 a), (ω.2 i).2))

theorem moved_moved (ω : Coins v K G J Coin) : moved Y (moved Y ω) = ω := by simp only [moved, move_move]

/-- Samples and the one bit γ suffice to encrypt the labels that the hidden bits select. -/
theorem encrypt_selected (ω : Coins v K G J Coin) :
    encrypt e (moved Y ω) (fun i => Y i (hiddenBits ω.1 i)) = simulate Y (sumAt ω.1 0) fun i => noisySample e ω.1 (ω.2 i) := by
  refine Prod.ext (funext fun ⟨g, t⟩ => Prod.ext rfl ?_) rfl
  simp only [encrypt, simulate, moved, noisySample, served_move]
  generalize ω.2 (g, t) = s
  have shift : sumAt ω.1 (fun a => move Y g a (s.1 a)) = sumAt ω.1 s.1 +
      (Y (served g (s.1 g.1)) 0 g.2.2.2 + Y (served g (s.1 g.1)) 1 g.2.2.2) * hiddenBits ω.1 (served g (s.1 g.1)) := by
    simp only [sumAt, move, apply_flip, sum_add_distrib]
    simp [hiddenBits, served]
  rw [shift]
  generalize served g (s.1 g.1) = i
  rcases F2.eq_zero_or_one (hiddenBits ω.1 i) with h | h <;> rw [h]
  · exact (by decide : ∀ p n y y' : F2, p + (y + y') * 0 + n + y = p + n + y) _ _ _ _
  · exact (by decide : ∀ p n y y' : F2, p + (y + y') * 1 + n + y' = p + n + y) _ _ _ _

theorem small_simulate [Fintype J] (γ : F2) (hv : v + 1 ≤ m) (hK : K ≤ 2 ^ m) (few : Fintype.card (Team v K J × Fin G) ≤ 2 ^ m) :
    Recovery.Small m 8 (simulate (G := G) Y γ) :=
  Small.pair (a := 7) (b := 0) (.pi (a := 6) few fun i => Small.pair (a := 5) (b := 4)
    (.pi (a := 4) (by simpa using hK) fun a =>
      (Small.proj (f := fun u : Team v K J × Fin G → Positions v K × F2 => (u i).1 a) (by fun_prop)).table (move Y i.1 a)
        (by simpa using Nat.le_of_succ_le hv) (by simpa using Nat.le_of_succ_le hv))
    ((Small.proj (f := fun u : Team v K J × Fin G → Positions v K × F2 => ((u i).1 i.1.1, (u i).2)) (by fun_prop)).table
      (fun p : V v × F2 => p.2 + Y (served i.1 p.1) 0 i.1.2.2.2) (by simpa using hv) (by rw [len_F2]; omega))) (.proj (IsProj.const γ))

end NearLinearGoldreich.Labels
