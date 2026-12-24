import PerfectCorrectness.Background.Growth
import PerfectCorrectness.Generator
import PerfectCorrectness.MaskedTable
import PerfectCorrectness.SafeCoins

/-!
# One key for all the copies (Sections 3.1 and 8.3)

A party with the key `k` runs copy `i` on the coins `F_k(i) ⊕ G(i)`, where `G` is a public generator made from the hard
function. If some keys made half of the copies fail, then the test

    (i, r) ↦ "does the scheme fail with the coins F_k(i) ⊕ r ?"

with those keys wired in, would tell `(i, G(i))` from random. The test runs one copy, so its size is a fixed polynomial in
the key length however many copies there are, and `G` can be made to fool it.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Finset Shared

open Classical in
/-- **A wrong majority would make a small circuit** (Lemma 8.5). Suppose that at most a quarter of all coins are bad, and
that a circuit of size `t` can tell from `(i, r)` whether `Φ(i) ⊕ r` is bad. Then `Φ(i) ⊕ G(i)` is bad for at most 3/8 of
all `i`. The map `cut` reads coins from a longer string. -/
theorem SeedExtending.few_bad {d t : ℕ} {G : Str d → Str t} (hG : SeedExtending G) {R : Type} [AddCommGroup R] [Finite R]
    {Bad : R → Prop} (rare : (unif R).pr Bad ≤ 1 / 4) {cut : Str t → R} (uniform : law cut = unif R) (Φ : Str d → R)
    (small : HasCirc (fun q : Str d × Str t => if Bad (Φ q.1 + cut q.2) then (1 : F2) else 0) t) :
    ((unif (Str d)).pr fun i => Bad (Φ i + cut (G i))) ≤ 3 / 8 := by
  have random : ((unif (Str d × Str t)).pr fun q => Bad (Φ q.1 + cut q.2)) ≤ 1 / 4 := by
    refine (ex_unif_pair _).trans_le (Law.ex_le_const _ fun i => ?_)
    change ((unif (Str t)).pr fun r => Bad (Φ i + cut r)) ≤ _
    rwa [pr_unif_comp uniform fun r => Bad (Φ i + r), pr_unif_comp (law_add_left (Φ i)) Bad]
  have fooled := (abs_le.1 (hG _ small)).2
  simp only [law, Law.pr_map, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at fooled
  linarith

variable {L : Level}

/-- The honest parties write out the truth table of `h`, and compute the generator from it. -/
theorem Parameters.efficient_generator {b : ℕ} (p : Parameters L b) {t : ℕ → ℕ} (ht : PTime enc t) :
    Efficient fun n => generator (p.h n) (t n) :=
  have table : PTime enc p.h :=
    .lam (.cube p.ptime_inputLength (pbound_of_polyBounded p.polyBounded_table)) (efficient_iff.1 p.efficient)
  efficient_iff.2 (ptime_generator p.ptime_inputLength.weaken ht.weaken table.weaken .var)

/-- Once `b` is large, the hard function gives a generator that fools circuits of any given polynomial size `t λ`. Its
seeds are few enough to run a copy for each, and short enough to be inputs of the pseudorandom function. -/
theorem Parameters.eventually_generator {t : ℕ → ℕ} (computed : PTime enc t) (large : ∀ l, l ≤ t l) :
    ∀ᶠ b in atTop, ∀ p : Parameters L b, ∃ (d : ℕ → ℕ) (G : ∀ n, Str (d n) → Str (t (p.keyLength n))),
      PTime enc d ∧ Efficient G ∧ (∀ n, SeedExtending (G n)) ∧
      (PolyBounded fun n => 2 ^ d n) ∧ ∀ n, d n ≤ p.keyLength n := by
  have ht := polyBounded_of_pbound computed.pbound
  obtain ⟨a, fools⟩ := seedExtending_generator
  obtain ⟨c, seed⟩ := seedLength_le
  have room : ∀ᶠ l in atTop, c * (l / Nat.log 2 l + Nat.log 2 (t l)) ≤ l := by
    filter_upwards [eventually_le_two_pow_div ht (2 * c).succ_pos, eventually_ge_atTop (2 ^ (2 * c + 1))] with l small long
    have first : l / Nat.log 2 l ≤ l / (2 * c + 1) := Nat.div_le_div_left (Nat.le_log_of_pow_le one_lt_two long) (by omega)
    have second : Nat.log 2 (t l) ≤ l / (2 * c + 1) := (Nat.log_mono_right small).trans (Nat.log_pow one_lt_two _).le
    linarith [Nat.mul_le_mul_left c (Nat.add_le_add first second), Nat.mul_div_le l (2 * c + 1), (l / (2 * c + 1)).zero_le]
  filter_upwards [eventually_hard (L := L) (ht.pow a), eventually_keyLength (L := L) (room.and (eventually_ge_atTop 2))]
    with b hard room p
  have two (n) := (room p n).2.trans (large _)
  have short (n) := ((Nat.le_self_pow two_ne_zero _).trans (p.inputLength_le n)).trans (large _)
  replace seed (n) : seedLength (p.inputLength n) (t (p.keyLength n)) ≤
      c * (p.inputLength n ^ 2 / Nat.log 2 (p.keyLength n) + Nat.log 2 (t (p.keyLength n))) :=
    (seed _ _ (two n) (short n)).trans <| Nat.mul_le_mul_left c <| Nat.add_le_add_right
      (Nat.div_le_div_left (Nat.log_mono_right (large _)) (Nat.log_pos one_lt_two (room p n).2)) _
  have htκ := computed.pull _ p.ptime_keyLength
  refine ⟨_, _, ptime_seedLength p.ptime_inputLength htκ, p.efficient_generator htκ,
    fun n => fools _ _ _ (two n) (short n) (hard p n), ?_, fun n => (seed n).trans ((room p n).1.trans' ?_)⟩
  · refine ((p.affordable.mul (ht.comp p.polyBounded_keyLength)).pow c).mono fun n =>
      (Nat.pow_le_pow_right two_pos (seed n)).trans ?_
    rw [pow_mul', pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by have := two n; omega))) c
  · exact Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.div_le_div_right (p.inputLength_le n)) _)

/-- The coins `F_k(i) ⊕ G(i)` are as good as fresh ones, whatever the public table `G` is. -/
def Parameters.tiedCoins {b : ℕ} (p : Parameters L b) {m d : ℕ → ℕ} {F : ∀ l, Str l → Str l → Str (m l)}
    (hF : Efficient fun l => Function.uncurry (F l)) (secure : L fun l => PRF (F l)) (hm : PTime enc m) (hd : PTime enc d)
    (few : PolyBounded fun n => 2 ^ d n) (short : ∀ n, d n ≤ p.keyLength n) (G : ∀ n, Str (d n) → Str (m (p.keyLength n)))
    (hG : Efficient G) : TiedCoins p.keyLength (fun n => 2 ^ d n) m where
  coins n := maskedTable (F _) (G n)
  pseudorandom := p.pseudorandom_maskedTable secure (by simpa using polyBounded_of_pbound hm.pbound) few short G
  efficient := by
    have hκ := p.ptime_keyLength
    have hmκ := hm.pull _ hκ
    have table := PTime.powNat (.const 2) hd (pbound_of_polyBounded few)
    unfold maskedTable
    efficient [hF.call₂, hG.call, ptime_resize]

variable [L.IsStandard] {X : ℕ → Type} [∀ l, Coded (X l)] {m m' : ℕ → ℕ}

/-- **Proposition 8.6,** for any scheme whose failures are rare and can be recognized in polynomial time. -/
theorem exists_safeCoins (owf : OneWayFunctionExists L) (Fails : ∀ l, X l → Str (m l) → Str (m' l) → Prop)
    (hm : PTime enc m) (hm' : PTime enc m') (short : Bounded enc X)
    (test : PDec (ext enc fun l => X l × Str (m l) × Str (m' l)) fun p => Fails p.1 p.2.1 p.2.2.1 p.2.2.2)
    (rare : ∀ᶠ l in atTop, ∀ x, ((unif (Str (m l) × Str (m' l))).pr fun r => Fails l x r.1 r.2) ≤ 1 / 4) :
    ∀ᶠ b in atTop, ∀ p : Parameters L b, Nonempty (SafeCoins p.keyLength Fails) := by
  classical
  obtain ⟨F, hF, secure⟩ := owf.generatorExists.prf (l := fun l => l) (by efficient) hm.polyTime
  obtain ⟨F', hF', secure'⟩ := owf.generatorExists.prf (l := fun l => l) (by efficient) hm'.polyTime
  -- With the input and the two keys wired in, the test has a size that depends only on the key length (8.2).
  have fails : Efficient fun l (q : X l × Str (m l) × Str (m' l)) => if Fails l q.1 q.2.1 q.2.2 then (1 : F2) else 0 :=
    efficient_iff.2 (.ite test (.const _) (.const _))
  obtain ⟨size, hsize, circuit⟩ := exists_size_hardwired
    (fun l (wired : X l × Str l × Str l) (q : Str l × Str (m l) × Str (m' l)) =>
      if Fails l wired.1 (F l wired.2.1 q.1 + q.2.1) (F' l wired.2.2 q.1 + q.2.2) then (1 : F2) else 0)
    (efficient_iff.2 (fails.call (x := fun _ => (_, _, _)) (by ptime) (by ptime [hF.call₂, hF'.call₂])))
  -- Take a generator `G` that fools circuits of that size.
  have ht : PTime enc fun l => m l + m' l + (size l + l) := by ptime
  filter_upwards [Parameters.eventually_generator (L := L) ht fun l => by omega,
    Parameters.eventually_keyLength (L := L) rare] with b good rare p
  obtain ⟨d, G, hd, hG, fools, few, fits⟩ := good p
  have hmκ := hm.pull _ p.ptime_keyLength
  have hmκ' := hm'.pull _ p.ptime_keyLength
  refine ⟨{
    copies := fun n => 2 ^ d n
    ptime_copies := PTime.powNat (.const 2) hd (pbound_of_polyBounded few)
    sender := p.tiedCoins hF secure hm hd few fits (fun n i => left (left (G n i))) (by efficient [hG.call])
    receiver := p.tiedCoins hF' secure' hm' hd few fits (fun n i => right (left (G n i))) (by efficient [hG.call])
    minority := fun n x k k' => ?_ }⟩
  -- Whatever the input and the keys are, at most 3/8 of the copies fail.
  exact minority_of_pr_le <| (fools n).few_bad (rare p n x) (law_two_parts ..)
    (fun i => (F _ k (resize _ _ i), F' _ k' (resize _ _ i)))
    (((circuit _ (x, k, k')).comp_proj (f := fun q : Str _ × Str _ => (resize _ _ q.1, left (left q.2), right (left q.2)))
      (by fun_prop)).mono (by omega))

end PerfectCorrectness
