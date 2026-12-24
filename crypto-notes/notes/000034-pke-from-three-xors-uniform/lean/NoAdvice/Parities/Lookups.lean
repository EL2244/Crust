import NoAdvice.Parities.Words
import NoAdvice.Method.XorLemma

/-! # A strongly pseudorandom table of lookups

We keep one bit of each word, replace the dice by fair coins, and add up 2^q independent copies. By the XOR lemma for
algorithms, the sum is secure. An entry of a copy is a function of K words of its seed, and hence a sum of products of K
bits that are looked up in tables. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif NoisyParity Finset
open Pke.LocalGenerators (lenAt lenAt_le lenAt_double)

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {K K' : ℕ} {n lo h h' z q ρ : α → ℕ}

/-- A table T of 2^n bits has advantage ε, given its public index. Except with probability 2^-z, an entry is a sum, over
the copies ι and 2^ρ terms, of products of K lookups in tables S of 2^lo bits. The tables depend only on the secret, and
the pointers into them only on the index and the address. -/
def Lookups (e : α → Unif.Tree) (K : ℕ) (ι : α → Type) [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] (n lo ρ z : α → ℕ)
    (ε : α → ℝ) : Prop :=
  ∃ (W Y : CoinSpace α) (R : IndexSets α) (ptr : ∀ a, W.T a → ι a → V (n a) → Fin K → V (lo a))
    (T : ∀ a, W.T a → Y.T a → V (n a) → F2) (S : ∀ a, Y.T a → ι a → R.T a → Fin K → V (lo a) → F2), Fair e W.T ∧
    Fair e Y.T ∧ Listed e R.T ∧ (∀ a, Fintype.card (R.T a) ≤ 2 ^ ρ a) ∧ PTime (ext e W.T) (fun p => ptr p.1 p.2) ∧
    PTime (ext (ext e W.T) fun p => Y.T p.1) (fun q => T q.1.1 q.1.2 q.2) ∧ PTime (ext e Y.T) (fun p => S p.1 p.2) ∧
    Advantage e ε (fun a => law fun ω : W.T a × Y.T a => (ω.1, T a ω.1 ω.2)) (fun _ => unif _) ∧
    ∀ a w x, ((unif (Y.T a)).pr fun y => T a w y x ≠ ∑ i, ∑ t, ∏ l, S a y i t l (ptr a w i x l)) ≤ 1 / 2 ^ z a

/-- One copy. A function of K words is a sum, over their values, of products of K tests. -/
theorem LocalWords.lookups (H : LocalWords e K n lo h h' (fun a => 1 / 2 ^ (z a + 1)) fun _ => 1 / 8) (hn : LogSize e n)
    (hlo : LogSize e lo) (hh : LogSize e h) (hz : LogSize e z) (pos : ∀ a, 0 < h' a) (le : K ≤ K')
    (terms : ∀ a, h a * K ≤ ρ a) : Lookups e K' (fun _ => Unit) n lo ρ z fun _ => 1 / 4 := by
  classical
  obtain ⟨Sl, _, _, _, W, S, ptr, G, Φ, few, hW, hS, hptr, hG, hΦ, weak, rare⟩ := H
  obtain ⟨j⟩ : Nonempty (Sl ↪ Fin K') := Function.Embedding.nonempty_of_card_le (by simpa using few.trans le)
  obtain ⟨π, onto⟩ : ∃ π : Fin K' → Sl, Function.Surjective π :=
    ⟨_, (Function.leftInverse_invFun j.injective).surjective⟩
  have := hn.cube
  have := hlo.cube
  have := hh.ptime
  have hR := hh.cube.piConst Sl
  obtain ⟨len, dice, hlen, hdice, close⟩ :=
    Coins.exists_close (e := e) (Ω := fun a => (V (lo a) → V (h a)) × S.T a) (by ptime) (hz.add (.const 3)).two_pow
  refine ⟨W, ⟨fun a => V (len a)⟩, ⟨fun a => Sl → V (h a)⟩, fun a w _ x l => ptr a w x (π l),
    fun a w y x => G a w (dice a y).1 (dice a y).2 x ⟨0, pos a⟩,
    fun a y _ t l v => if Φ a (dice a y).2 t ⟨0, pos a⟩ = 1 ∧ (dice a y).1 v = t (π l) then 1 else 0, hW,
    by dsimp only; ptime, hR, fun a => ?_, by ptime, by dsimp only; ptime, by dsimp only; ptime, ?_, fun a w x => ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ few).trans (terms a))
  · have fair : Advantage e (fun _ => 1 / 8)
        (fun a => law fun ω : W.T a × V (len a) => (ω.1, G a ω.1 (dice a ω.2).1 (dice a ω.2).2))
        fun a => law fun ω : W.T a × (V (lo a) → V (h a)) × S.T a => (ω.1, G a ω.1 ω.2.1 ω.2.2) :=
      .of_close fun a E => by
      rw [pr_law, pr_law, pr_unif_prod, pr_unif_prod]
      refine Law.abs_ex_sub_le_const _ fun w => (close a fun y => E (w, G a w y.1 y.2)).trans ?_
      exact one_div_le_one_div_of_le (by norm_num) (by
        have : 8 ≤ 2 ^ (z a + 3) + 1 := Nat.le_succ_of_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left 3 _))
        exact_mod_cast this)
    refine (((fair.trans weak).mono fun _ => by norm_num).map fun a y => (y.1, fun x => y.2 x ⟨0, pos a⟩)).congr
      (fun _ => rfl) fun a => Eq.symm ?_
    exact law_pair_unif (X := fun w : W.T a => w) (Y := fun _ (y : V (n a) → V (h' a)) x => y x ⟨0, pos a⟩) law_id
      fun _ => law_pi_unif (X := fun (_ : V (n a)) (v : V (h' a)) => v ⟨0, pos a⟩) fun _ => law_apply _
  · have near := (abs_le.1 (close a fun ω => G a w ω.1 ω.2 x ≠ Φ a ω.2 fun q => ω.1 (ptr a w x q))).2
    have tiny : 1 / (((2 ^ (z a + 3) : ℕ) : ℝ) + 1) ≤ 1 / 2 ^ (z a + 1) := one_div_le_one_div_of_le (by positivity) (by
      have : 2 ^ (z a + 1) ≤ 2 ^ (z a + 3) + 1 := Nat.le_succ_of_le (Nat.pow_le_pow_right two_pos (by omega))
      exact_mod_cast this)
    have halves : (1 : ℝ) / 2 ^ z a = 1 / 2 ^ (z a + 1) + 1 / 2 ^ (z a + 1) := by rw [pow_succ]; field_simp; norm_num
    rw [pr_law] at near
    refine le_trans (Law.pr_mono _ ?_)
      ((sub_le_iff_le_add.1 near).trans ((add_le_add tiny (rare a w x)).trans halves.ge))
    refine fun y ne eq => ne ?_
    dsimp only at eq ⊢
    rw [eq, Fintype.sum_unique,
      sum_eq_single_of_mem (fun q => (dice a y).1 (ptr a w x q)) (mem_univ _) fun t _ ne => ?_]
    · rcases F2.eq_zero_or_one (Φ a (dice a y).2 (fun q => (dice a y).1 (ptr a w x q)) ⟨0, pos a⟩) with h | h
      · exact h.trans (prod_eq_zero (mem_univ (j (Classical.arbitrary Sl))) (by simp [h])).symm
      · simp [h]
    · obtain ⟨s, ne⟩ := Function.ne_iff.1 ne
      obtain ⟨l, rfl⟩ := onto s
      exact prod_eq_zero (mem_univ l) (ite_eq_right fun h => ne h.2.symm)

/-- The sum of 2^q copies is secure, by the XOR lemma. -/
theorem Lookups.sum (H : Lookups e K (fun _ => Unit) n lo ρ (fun a => z a + q a) fun _ => 1 / 4) (hn : LogSize e n)
    (hq : LogSize e q) (small : Negligible e fun a => 1 / 2 ^ 2 ^ q a) :
    Lookups e K (fun a => Fin (2 ^ q a)) n lo ρ z fun _ => 0 := by
  obtain ⟨W, Y, R, ptr, T, S, hW, hY, hR, few, hptr, hT, hS, weak, rare⟩ := H
  have listed := hn.cube
  have := hq.two_pow
  obtain ⟨σ, hσ, hτ⟩ := listed.exists_equivFin
  have := hσ.unlam
  have := hτ.unlam
  refine ⟨⟨fun a => Fin (2 ^ q a) → W.T a⟩, ⟨fun a => Fin (2 ^ q a) → Y.T a⟩, R, fun a w i => ptr a (w i) (),
    fun a w y x => ∑ i, T a (w i) (y i) x, fun a y i => S a (y i) (), by dsimp only; ptime, by dsimp only; ptime,
    hR, few, by dsimp only; ptime, by dsimp only; ptime, by dsimp only; ptime, ?_, fun a w x => ?_⟩
  · have strong := Advantage.sum_of_copies (X := fun a (ω : W.T a × Y.T a) => ω.1)
      (Y := fun a ω j => T a ω.1 ω.2 ((σ a).symm j)) ((weak.map fun a y => (y.1, fun j => y.2 ((σ a).symm j))).congr
        (fun _ => rfl) fun a => (law_pair_unif law_id fun _ => law_restrict (σ a).symm.injective).symm)
      (fun a => law_fst fun w : W.T a => w) (.fintypeCard listed) hq.two_pow (hW.prod hY).coins
    refine ((strong.secure ((small.mul (PTime.fintypeCard listed).pbound).mono fun a => by rw [one_div_pow])).map
      fun a y => (y.1, fun x => y.2 (σ a x))).congr (fun a => ?_)
      fun a => (law_pair_unif law_id fun _ => law_restrict (σ a).injective).symm
    rw [law_map, ← law_equiv (⟨fun p l => (p.1 l, p.2 l), fun p => (fun l => (p l).1, fun l => (p l).2), fun _ => rfl,
      fun _ => rfl⟩ : (Fin (2 ^ q a) → W.T a) × (Fin (2 ^ q a) → Y.T a) ≃ (Fin (2 ^ q a) → W.T a × Y.T a))]
    exact law_congr fun ω => Prod.ext rfl (funext fun x => by simp [Finset.sum_apply])
  · have one (i : Fin (2 ^ q a)) := rare a (w i) x
    simp only [Fintype.sum_unique] at one
    refine (Law.pr_mono _ fun y ne => ?_).trans ((Law.pr_exists_le_card_mul_const (unif (Fin (2 ^ q a) → Y.T a))
      (E := fun i y => T a (w i) (y i) x ≠ ∑ t, ∏ l, S a (y i) () t l (ptr a (w i) () x l)) fun i =>
        (congrArg (·.pr fun y => T a (w i) y x ≠ ∑ t, ∏ l, S a y () t l (ptr a (w i) () x l))
          (law_apply (K := fun _ : Fin (2 ^ q a) => Y.T a) i)).trans_le (one i)).trans (le_of_eq ?_))
    · exact not_forall.1 fun all => ne (sum_congr rfl fun i _ => all i)
    · rw [Fintype.card_fin, pow_add]
      push_cast
      field_simp

/-- To stretch the addresses by the factor 2^l, it takes K = 2^(x (l + 1)) lookups. -/
def GivesLookups (k d b x : ℕ) : Prop :=
  ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {P : V k → F2} {r l K : ℕ} {n lo z q : α → ℕ}, 2 * r ≤ b →
    K = 2 ^ (x * (l + 1)) → LogSize e n → LogSize e lo → LogSize e z → LogSize e q →
    (∀ a, x ≤ lo a ∧ lo a ≤ n a ∧ n a ≤ lo a * 2 ^ l) → Negligible e (fun a => 1 / 2 ^ 2 ^ q a) →
    NoisyGenerator e P r b d lo (fun a => 1 / (2 * (K * (z a + q a + 1)) : ℕ)) →
    Lookups e K (fun a => Fin (2 ^ q a)) n lo (fun a => K * (z a + q a + 1)) z fun _ => 0

/-- **Lemma 11.3.** A noisy local generator gives a secure table of lookups. -/
theorem exists_givesLookups (k b : ℕ) {d : ℕ} (hd : 0 < d) : ∃ x, 0 < x ∧ GivesLookups k d b x := by
  obtain ⟨C, hC⟩ : ∃ C, C = 32 * (b + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = C + k := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * d * (2 * g + 2) + 2 * g + 20 := ⟨_, rfl⟩
  refine ⟨x, by omega, fun {α _ e P r l K n lo z q} noise hK hn hlo hz hq range small gen => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * d * l := ⟨_, rfl⟩
  have full (a) : lenAt d (n a) (lo a) t = n a := by
    obtain ⟨large, le, ge⟩ := range a
    have : 2 * d ≤ 2 * d * (2 * g + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have grown := lenAt_double hd le (by omega) l
    have := lenAt_le (d := d) le (2 * d * l)
    rw [mul_comm (2 ^ l)] at grown
    rw [ht]
    omega
  have exponent : 2 * (g * t) + 2 * t + 2 * g + 6 ≤ x * (l + 1) := by
    have : 2 * (g * t) + 2 * t = 2 * d * (2 * g + 2) * l := by rw [ht]; ring
    have : 2 * d * (2 * g + 2) * l ≤ x * l := Nat.mul_le_mul_right _ (by omega)
    rw [mul_add x, mul_one]
    omega
  have : g < 2 ^ g := Nat.lt_two_pow_self
  have numbers (Z) (pos : 1 ≤ Z) := ch_num (g := g) (t := t) (k := k) (C := C) (Z := Z) (G := K) (by omega)
    (by omega) pos (hK ▸ Nat.pow_le_pow_right two_pos exponent)
  have hZ : LogSize e fun a => z a + q a + 1 + t * (k + 1) := ((hz.add hq).add (.const _)).add (.const _)
  have words := gen.localWords noise (fun _ => by positivity) hn hlo hZ (fun a => (range a).2.1) hC t 0 rfl
  simp only [full, Nat.add_zero] at words
  refine ((words.mono le_rfl (fun a => ?_) fun a => ?_).lookups hn hlo (hZ.const_mul _) (hz.add hq)
    (fun _ => by rw [pow_zero]; omega) (let ⟨_, _, le, _, le', _⟩ := numbers 1 le_rfl; le.trans le')
    fun a => ?_).sum hn hq small
  · have : (k + 1) ^ t ≤ 2 ^ (t * (k + 1)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add _ (z a + q a + 1), mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)
  · obtain ⟨M, levels, -, -, -, le⟩ := numbers (z a + q a + 1) (by omega)
    have le := (Nat.mul_le_mul_right _ levels).trans le
    have : 0 < K := hK ▸ Nat.two_pow_pos _
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    rw [mul_assoc] at le
    have : t * (C ^ t * (z a + q a + 1 + t * (k + 1))) * 8 ≤ 2 * (K * (z a + q a + 1)) := by omega
    exact_mod_cast this
  · obtain ⟨M, -, lookups, -, -, le⟩ := numbers (z a + q a + 1) (by omega)
    exact (mul_comm ..).trans_le ((Nat.mul_le_mul_right _ lookups).trans le)

end NoAdvice
