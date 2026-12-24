import NoAdvice.Parities.BalancedChange

/-! # A word from noisy bits

A walk reads h bits and ends in a distribution on words of h' bits. Uniform bits give a uniform word, and noisy bits
give a word that is almost determined by the bits without noise. All probabilities have the denominator 2^h' (b + 1)^h,
which is polynomial, so the walk can be followed exactly. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Finset NoisyParity

/-- `draw t v` samples the distribution after t steps, and `big t v s` the one after a full step in the direction s. -/
structure IsWalk {Θ : Type} [Finite Θ] [Nonempty Θ] {h h' : ℕ} (r b z : ℕ) (draw : ℕ → V h → Θ → V h')
    (big : ℕ → V h → F2 → Θ → V h') (D : V h → V h') : Prop where
  start : ∀ v, law (draw 0 v) = unif (V h')
  reads : ∀ t v v', (∀ i : Fin h, i.1 < t → v i = v' i) → big t v = big t v'
  fair : ∀ (t : Fin h) v, (law fun q : F2 × Θ => big t v q.1 q.2) = law (draw t v)
  noisy : ∀ (t : Fin h) v, (law fun q : Fin (b + 1) × Θ => big t v (v t + nz r q.1) q.2) = law (draw (t + 1) v)
  rare : ((unif (V h × Θ)).pr fun q => draw h q.1 q.2 ≠ D q.1) ≤ 1 / 2 ^ z

namespace Walk
variable {h h' b : ℕ}

abbrev denom (b h h' : ℕ) : ℕ := 2 ^ h' * (b + 1) ^ h
instance : NeZero (denom b h h') := ⟨by positivity⟩
abbrev State (b h h' : ℕ) : Type := V h' → Fin (denom b h h' + 1)

/-- The numerators after t steps. -/
def state (r : ℕ) (top : State b h h' → V h') (A : State b h h' → Finset (V h')) (v : V h) : ℕ → State b h h'
  | 0 => fun _ => ⟨(b + 1) ^ h, Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))⟩
  | t + 1 => let n := state r top A v t
    moved (b + 1) (b + 1 - 2 * r) n (top n) (A n) (if q : t < h then v ⟨t, q⟩ else 0)

/-- Balanced divisions and exact samplers make a walk. -/
theorem isWalk {r z : ℕ} (noise : 2 * r ≤ b) (long : 16 * (b + 1) ^ 2 * (h' + z) ≤ h) {top : State b h h' → V h'}
    {A : State b h h' → Finset (V h')} (balanced : ∀ n, Balanced n (top n) (A n))
    {sample : State b h h' → Fin (denom b h h') → V h'}
    (samples : ∀ n, wkIn (denom b h h') (share n) → ∀ c, ((unif _).pr fun θ => sample n θ = c) = share n c) :
    IsWalk r b z (fun t v => sample (state r top A v t))
      (fun t v s => sample (moved 1 1 (state r top A v t) (top (state r top A v t)) (A (state r top A v t)) s))
      fun v => top (state r top A v h) := by
  obtain ⟨top', de, mv, agree⟩ := exists_move top A balanced
  have words : Fintype.card (V h') = 2 ^ h' := by simp
  have b0 : (0 : ℝ) < (b + 1 : ℕ) := by positivity
  have w0 : (0 : ℝ) < (2 ^ h' : ℕ) := by positivity
  -- The size g of a step is the bias of the noise.
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 2 * (r / (b + 1 : ℕ)) := ⟨_, rfl⟩
  have noise' : 2 * (r : ℝ) ≤ b := by exact_mod_cast noise
  have gB : g * (b + 1 : ℕ) = (b + 1 : ℕ) - 2 * r := by rw [hg]; field_simp
  have whole : g * (b + 1 : ℕ) = ((b + 1 - 2 * r : ℤ) : ℝ) := by rw [gB]; push_cast; rfl
  have large : 1 ≤ g * (b + 1 : ℕ) := by rw [gB]; push_cast; linarith
  have g0 : 0 ≤ g := not_lt.1 fun neg => by linarith [mul_neg_of_neg_of_pos neg b0]
  have g1 : g ≤ 1 := by linarith [show (0 : ℝ) ≤ r / (b + 1 : ℕ) by positivity]
  let p (_ : V h') : ℝ := 1 / ((2 ^ h' : ℕ) : ℝ)
  have first : wkIn (2 ^ h') p :=
    ⟨fun _ => by positivity, by rw [sum_const, card_univ, words, nsmul_eq_mul, mul_one_div_cancel w0.ne'],
      fun _ => ⟨1, by rw [one_div_mul_cancel w0.ne']; simp⟩⟩
  have legal (v : V h) (t : ℕ) (le : t ≤ h) : wkIn (denom b h h') (wkSt de g p v t) := by
    have := (mv.st_in first g0 g1 _ whole v t).mul ((b + 1) ^ (h - t))
    rwa [mul_assoc, ← pow_add, Nat.add_sub_cancel' le] at this
  have follows (v : V h) (t : ℕ) (le : t ≤ h) : share (state r top A v t) = wkSt de g p v t := by
    induction t with
    | zero =>
      funext c
      have : (0 : ℝ) < ((b : ℝ) + 1) ^ h := by positivity
      simp only [share, state, wkSt, p, denom]
      push_cast
      field_simp
    | succ t ih =>
      refine share_moved b.succ_pos whole (legal v _ le) fun c => ?_
      rw [wkSt, ← ih (by omega), (agree _).2]
  have small (v : V h) (t : ℕ) (le : t ≤ h) (c) :
      ((unif _).pr fun θ => sample (state r top A v t) θ = c) = wkSt de g p v t c := by
    rw [samples _ (follows v t le ▸ legal v t le), follows v t le]
  have big (v : V h) (t : Fin h) (s : F2) (c) : ((unif _).pr fun θ =>
      sample (moved 1 1 (state r top A v t) (top (state r top A v t)) (A (state r top A v t)) s) θ = c) =
        wkSt de g p v t c + wkSg s * 1 * de (wkSt de g p v t) c := by
    have ok := mv.sstep (k := 1) (legal v t t.2.le) zero_le_one le_rfl 1 (by simp) s
    rw [Nat.mul_one] at ok
    have eq := share_moved (k := 1) (γ := 1) (g := 1) (n := state r top A v t) (t := top (state r top A v t))
      (A := A (state r top A v t)) (s := s) one_pos (by simp) ok fun c => by rw [← follows v t t.2.le, (agree _).2]
    rw [samples _ (eq ▸ ok), eq]
  refine ⟨fun v => Law.ext_pr fun c => ?_, fun t v v' same => ?_, fun t v => Law.ext_pr fun c => ?_,
    fun t v => Law.ext_pr fun c => ?_, ?_⟩
  · rw [pr_law, small v 0 h.zero_le, pr_unif_eq, words]
    rfl
  · suffices state r top A v t = state r top A v' t by simp only [this]
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [state, ih fun i lt => same i (by omega)]
      congr 1
      exact dite_congr rfl (fun q => same _ t.lt_succ_self) fun _ => rfl
  · rw [pr_law, pr_law, small v t t.2.le, pr_unif_prod]
    simp only [big]
    rw [ex_unif_F2, wkSg0, wkSg1]
    ring
  · rw [pr_law, pr_law, small v (t + 1) t.2, pr_unif_prod]
    simp only [big]
    rw [wkNoise (by omega) fun x => wkSt de g p v t c + wkSg (v t + x) * 1 * de (wkSt de g p v t) c, wkSt_succ,
      wkSg_flip, add_zero, show (r : ℝ) / (b + 1 : ℕ) = (1 - g) / 2 by linarith]
    ring
  · rw [pr_unif_prod]
    refine le_trans (Law.ex_mono _ fun v => ?_)
      ((mv.pot first g0 g1 _ whole h le_rfl).trans (by rw [words]; exact wkRate b.succ_pos g1 large long))
    dsimp only
    rw [Law.pr_not, small v h le_rfl]
    rw [← (agree _).1, follows v h le_rfl]
    exact (legal v h le_rfl).err

end Walk

open Walk in
/-- **Lemma 11.1(a).** The samplers of the walk, and its most likely word D, are computed. -/
theorem exists_walk {α : Type} {e : α → Unif.Tree} {r b : ℕ} {h h' z : α → ℕ} (noise : 2 * r ≤ b) (hh : LogSize e h)
    (hh' : LogSize e h') (long : ∀ a, 16 * (b + 1) ^ 2 * (h' a + z a) ≤ h a) :
    ∃ (Θ : CoinSpace α) (draw : ∀ a, ℕ → V (h a) → Θ.T a → V (h' a)) (big : ∀ a, ℕ → V (h a) → F2 → Θ.T a → V (h' a))
      (D : ∀ a, V (h a) → V (h' a)), Listed e Θ.T ∧ PTime (ext e fun _ => ℕ) (fun p => draw p.1 p.2) ∧
      PTime (ext e fun _ => ℕ) (fun p => big p.1 p.2) ∧ PTime e D ∧ ∀ a, IsWalk r b (z a) (draw a) (big a) (D a) := by
  have ⟨_, _, _, _⟩ := hh
  have ⟨_, _, _, _⟩ := hh'
  have power : PTime e fun a => (b + 1) ^ h a :=
    .powNat (.const _) hh.ptime ((hh.const_mul (b + 1)).pbound.of_le fun a => by
      rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hN : PTime e fun a => denom b (h a) (h' a) := hh'.two_pow.mulNat power
  have hn := PTime.var (e := e) (ι := fun a => State b (h a) (h' a))
  obtain ⟨top, A, htop, hA, balanced⟩ := exists_balanced hn
  obtain ⟨sample, hsample, samples⟩ := exists_sampler hN.weaken hn htop
  let σ (a) := state r (fun n => top ⟨a, n⟩) fun n => A ⟨a, n⟩
  have hσ : PTime (ext (ext e fun a => V (h a)) fun _ => ℕ) fun q => σ q.1.1 q.1.2 q.2 :=
    PTime.recurrence (σ := fun q : Σ _ : Σ a, V (h a), ℕ => σ q.1.1 q.1.2) (f := fun q t n =>
      moved (b + 1) (b + 1 - 2 * r) n (top ⟨q.1.1, n⟩) (A ⟨q.1.1, n⟩) (if lt : t < h q.1.1 then q.1.2 ⟨t, lt⟩ else 0))
      (by ptime) (fun _ _ _ => rfl) .var (by simp only [σ, state]; ptime) (by ptime)
  refine ⟨⟨fun a => Fin (denom b (h a) (h' a))⟩, fun a t v => sample ⟨a, σ a v t⟩,
    fun a t v s => sample ⟨a, moved 1 1 (σ a v t) (top ⟨a, σ a v t⟩) (A ⟨a, σ a v t⟩) s⟩,
    fun a v => top ⟨a, σ a v (h a)⟩, .fin hN, ?_, ?_, ?_,
    fun a => isWalk noise (long a) (fun n => balanced ⟨a, n⟩) fun n => samples ⟨a, n⟩⟩
  all_goals
    clear_value σ
    ptime

end NoAdvice
