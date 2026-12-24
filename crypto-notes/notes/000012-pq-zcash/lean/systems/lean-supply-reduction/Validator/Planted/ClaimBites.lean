import Validator.Planted.WeakSupplyValidators
import Validator.ValidatorProofs.Base
/-! The claim bites. With no call to G (T = 0), ANY validator on sound bases, whatever it reports, whatever its pass and keep,
that accepts a broken list of blocks fails Supply, unless the public strings hold a pair. -/
open Finset Polynomial Classical
namespace ByteValidator.PlantedCases
/-- The points of seals differ, their words are a basis. -/
structure Sound (V : Validator) : Prop where
  om : ∀ p < 2 ^ 26, ∀ q < 2 ^ 26, sp V.om p = sp V.om q → p = q
  tf : ∀ n, sp V.tf n = 0 → ∀ i < 128, n.testBit i = false
def Nil (a : St) : Prop := ∀ n < 1600, a.bit n = false
theorem it_monic : ∀ i, ((fun p => p ^ 2 + p)^[i] (X : F[X])).Monic ∧ ((fun p => p ^ 2 + p)^[i] (X : F[X])).natDegree = 2 ^ i
  | 0 => ⟨monic_X, by simp⟩
  | i + 1 => by
    obtain ⟨m, d⟩ := it_monic i
    rw [Function.iterate_succ_apply']
    have l : ((fun p => p ^ 2 + p)^[i] (X : F[X])).natDegree < (((fun p => p ^ 2 + p)^[i] (X : F[X])) ^ 2).natDegree := by
      rw [natDegree_pow, d]; have := Nat.two_pow_pos i; omega
    exact ⟨(m.pow 2).add_of_left (degree_lt_degree l), by rw [natDegree_add_eq_left_of_natDegree_lt l, natDegree_pow, d, pow_succ']⟩
theorem nov_monic {I} (h : I < 2 ^ 32) : (nov I).Monic ∧ (nov I).natDegree = I := by
  have m : ∀ i ∈ range 32, (if I.testBit i then (fun p => p ^ 2 + p)^[i] (X : F[X]) else 1).Monic := fun i _ => by
    split; exacts [(it_monic i).1, monic_one]
  refine ⟨monic_prod_of_monic _ _ m, ?_⟩
  refine (natDegree_prod_of_monic _ _ m).trans (Eq.trans (sum_congr rfl fun i _ => ?_) ((sum_bits I 32).trans (Nat.mod_eq_of_lt h)))
  split; exacts [(it_monic i).2, natDegree_one]
theorem poly_deg (β φ) {k} (h : k ≤ 2 ^ 32) : (poly β k φ).degree < k :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun I m => by
    have l := mem_range.mp m
    refine (degree_le_natDegree.trans ?_).trans_lt (show (I : WithBot ℕ) < k by exact_mod_cast l)
    exact_mod_cast (natDegree_C_mul_le _ _).trans (nov_monic (by omega)).2.le)
theorem poly_zero (β φ) : ∀ {k}, k ≤ 2 ^ 32 → poly β k φ = 0 → ∀ I < k, sp β (φ I) = 0
  | 0, _, _, _, l => by omega
  | k + 1, h, e, I, l => by
    have s : poly β (k + 1) φ = poly β k φ + C (sp β (φ k)) * nov k := sum_range_succ _ _
    have n := nov_monic (I := k) (by omega)
    have c := congrArg (coeff · k) (s ▸ e)
    have one : (nov k).coeff k = 1 := by have := n.1.coeff_natDegree; rwa [n.2] at this
    simp only [coeff_add, coeff_C_mul, coeff_zero, coeff_eq_zero_of_degree_lt (poly_deg β φ (by omega : k ≤ 2 ^ 32)), one, mul_one, zero_add] at c
    rw [s, c, C_0, zero_mul, add_zero] at e
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | rfl
    exacts [poly_zero β φ (by omega) e I l, c]
theorem vanish {V} (b : Sound V) {S : Finset ℕ} {n} (hn : n ≤ 2 ^ 26) (s : S ⊆ range n) {P : F[X]} (d : P.degree < #S)
    (e : ∀ q ∈ S, P.eval (sp V.om q) = 0) : P = 0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero S (fun p x q y => b.om p ((mem_range.mp (s x)).trans_le hn) q ((mem_range.mp (s y)).trans_le hn)) d e
theorem word_nil (V) (z : Seal) (r) : z.word V [] r = 0 := by
  have : ∀ f : ℕ → ℕ, val ((List.range 16).map fun t => ([] : Str).getD (f t) 0) = 0 := fun _ => by
    simp only [List.getD_nil]; decide
  simp only [Seal.word, this, sp]; simp
/-- Empty columns name the zero state alone. -/
theorem holds_nil {V} (b : Sound V) {z : Seal} {U a} (u : 0 < z.w → ∀ q, U q = []) (h : z.Holds V U a) : Nil a := by
  obtain ⟨hn, -, φ, t, h, -, v, lv, e⟩ := h
  intro n l
  obtain ⟨r, i, e⟩ := e n l
  have u := u (Nat.zero_lt_of_lt r)
  rw [e]
  refine b.tf _ ?_ _ (by omega)
  generalize 2 ^ z.lm * z.H = k at *
  rcases t with t | t
  · set S := {q ∈ range z.n | ∀ r < z.w, (poly V.tf k (φ r)).eval (sp V.om q) = z.word V (U q) r}
    have c : #S ≤ z.n := (card_filter_le _ _).trans (card_range _).le
    have k1 : k < #S := by by_contra g; nlinarith [Nat.mul_le_mul c (not_lt.mp g)]
    have k2 : k ≤ 2 ^ 32 := by omega
    refine poly_zero _ _ k2 (vanish b hn (filter_subset _ _) ((poly_deg _ _ k2).trans (show (k : WithBot ℕ) < #S by exact_mod_cast k1)) fun q m => ?_) _ i
    rw [(mem_filter.mp m).2 _ r, u, word_nil]
  · obtain ⟨c, D, P, -, -, d, s, ev, w⟩ := t _ r
    have c1 := (card_filter_le (range z.n) fun q => V.pass z q (U q)).trans (card_range _).le
    have : P = 0 := vanish b hn (filter_subset _ _) (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (lt_of_le_of_lt (d.trans (by omega)) s))) fun q m => by
      rw [← ev q m]; simp only [u, word_nil, mul_zero]
    exact poly_zero _ _ (by omega) (by rw [w, this, EuclideanDomain.zero_div, EuclideanDomain.zero_mod]) _ i
theorem no_path {w} : ∀ {os d s}, ¬ Path (Gave fun _ => none) w os d s
  | [], _, _, ⟨_, m, _⟩ => by cases m
  | _ :: _, _, _, ⟨_, ⟨_, m, _⟩, _⟩ => by cases m
theorem read_nil {V} (b : Sound V) {z : Seal} {a} (h : z.Read V (fun _ => none) a) : Nil a := by
  obtain ⟨-, U, f, h⟩ := h
  refine holds_nil b (fun w q => (f q).elim (fun ⟨p, x, _⟩ => (no_path (x 0 (by omega))).elim) (·.1)) h
theorem sponge_ne (s : Str) : ∃ a, a ∈ (sponge s).1 := ⟨_, .head _⟩
theorem nmf_cut {x y : Str} (h : x.take 60 = y.take 60) : nmf x = nmf y := by
  have := congrArg (List.take 32) h
  simp only [List.take_take] at this
  unfold nmf; rw [show x.take 32 = y.take 32 from this]
theorem chance_one (V c files A T N) {E : Game V → Tape T → (Fin N → Tape T) → Prop} (h : ∀ r ω τ, E ⟨c, files, r, A r⟩ ω τ) :
    chance V c files A T N E = 1 := by
  rw [chance, Pr, mean, sum_congr rfl fun x _ => if_pos (h _ _ _), sum_const, card_univ, nsmul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
theorem chance_zero (V c files A T N) {E : Game V → Tape T → (Fin N → Tape T) → Prop} (h : ∀ r ω τ, ¬ E ⟨c, files, r, A r⟩ ω τ) :
    chance V c files A T N E = 0 := by
  rw [chance, Pr, mean, sum_eq_zero fun x _ => if_neg (h _ _ _), zero_div]
/-- The last clause of Supply. -/
def Last (V : Validator) : Prop := ∀ c files A (T N : ℕ), 0 < N → broken V c files A T N ≤
  T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * N) + short V c files A T N + wide V c files A T N
theorem last {V} (h : Supply V) : Last V := fun c f A T N n => (h.2.2.2.2 c f A T N n).2
/-- What the finder can know: public strings, and strings spelled on the states Z that the reported seals name. If V accepts a broken list and these hold no pair, Last fails. -/
theorem bite0 (V : Validator) (c fl bs cl) (Z : St → Prop) (acc : ∀ r, V.run c fl r (fun _ => none) bs ≠ none)
    (z : ∀ r, ∀ R ∈ V.run c fl r (fun _ => none) bs, ∀ z ∈ R.seals, ∀ a, z.Read V (fun _ => none) a → Z a)
    (bad : ∀ ch ∈ parse c bs, (∀ o ∈ cl, o.Fits) ∧ (ch.Sup c cl ∨ ch.Dbl c cl))
    (np : ¬ Pair nmf fun s => (∃ ch ∈ parse c bs, ch.Pub c cl s) ∨ Spelled 3 Z s) : ¬ Last V := fun h => by
  let A : Coin → Adv := fun _ => ⟨fun _ => [], fun _ => bs, fun _ => cl⟩
  have k : ∀ r (ω : Tape 0) s, Game.Known ⟨c, fl, r, A r⟩ ω s → (∃ ch ∈ parse c bs, ch.Pub c cl s) ∨ Spelled 3 Z s :=
    fun r ω s ⟨R, m, x⟩ => x.imp_right fun x a i => let ⟨y, n, e⟩ := x a i; z r R m y n _ e
  have w : ∀ r (ω : Tape 0) (τ : Fin 1 → Tape 0) s, (∃ ω', Game.Seen ⟨c, fl, r, A r⟩ ω τ ω' ∧ Game.Known ⟨c, fl, r, A r⟩ ω' s) ∨
      Spelled 0 (Game.Row ⟨c, fl, r, A r⟩ ω τ) s → _ := fun r ω τ s x =>
    x.elim (fun ⟨ω', _, x⟩ => k r ω' s x) fun x => let ⟨a, i⟩ := sponge_ne s; let ⟨_, j, _⟩ := x a i; j.elim0
  have := h c fl A 0 1 one_pos
  rw [broken, short, wide, chance_one _ _ _ _ _ _ fun r ω _ => ⟨acc r, bad⟩,
    chance_zero _ _ _ _ _ _ fun r ω _ ⟨s, t, a, b, n, e⟩ => np ⟨s, t, k r ω s a, k r ω t b, n, e⟩,
    chance_zero _ _ _ _ _ _ fun r ω τ ⟨s, t, a, b, n, e⟩ => np ⟨s, t, w r ω τ s a, w r ω τ t b, n, nmf_cut e⟩] at this
  norm_num at this
/-- A made-up seal has empty columns, which decode only to the zero state (read_nil). NoNil says that this state alone spells
no string (noNil in Facts). Round 3 (from 0) is where a seal's table records each call. Only the theorems on faulty validators use it. -/
def NoNil : Prop := ∀ s, ¬ Spelled 3 Nil s
/-- Any report: made-up seals and octets buy nothing. -/
theorem bite (V : Validator) (b : Sound V) (nn : NoNil) (c fl bs cl) (acc : ∀ r, V.run c fl r (fun _ => none) bs ≠ none)
    (bad : ∀ ch ∈ parse c bs, (∀ o ∈ cl, o.Fits) ∧ (ch.Sup c cl ∨ ch.Dbl c cl))
    (np : ∀ ch ∈ parse c bs, ¬ Pair nmf (ch.Pub c cl)) : ¬ Last V :=
  bite0 V c fl bs cl Nil acc (fun _ _ _ _ _ _ => read_nil b) bad fun ⟨s, t, x, y, n, e⟩ => by
    obtain ⟨ch, m, x⟩ := x.resolve_right (nn s)
    obtain ⟨ch', m', y⟩ := y.resolve_right (nn t)
    exact np ch m ⟨s, t, x, Option.mem_unique m' m ▸ y, n, e⟩
/-- No seal reported (any octets): no premise on bases or on the zero state. -/
theorem bare (V : Validator) (c fl bs cl) (acc : ∀ r, ∃ os, V.run c fl r (fun _ => none) bs = some ⟨[], os⟩)
    (bad : ∀ ch ∈ parse c bs, (∀ o ∈ cl, o.Fits) ∧ (ch.Sup c cl ∨ ch.Dbl c cl))
    (np : ∀ ch ∈ parse c bs, ¬ Pair nmf (ch.Pub c cl)) : ¬ Last V :=
  have nn : ∀ s, ¬ Spelled 3 (fun _ => False) s := fun s x => let ⟨a, i⟩ := sponge_ne s; x a i
  bite0 V c fl bs cl (fun _ => False) (fun r => let ⟨_, e⟩ := acc r; e ▸ nofun)
    (fun r R m z i => by obtain ⟨_, e⟩ := acc r; rw [e] at m; cases m; cases i) bad fun ⟨s, t, x, y, n, e⟩ => by
    obtain ⟨ch, m, x⟩ := x.resolve_right (nn s)
    obtain ⟨ch', m', y⟩ := y.resolve_right (nn t)
    exact np ch m ⟨s, t, x, Option.mem_unique m' m ▸ y, n, e⟩
end ByteValidator.PlantedCases
