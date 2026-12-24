import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators
import Foundations.Bits.Blocks
import Foundations.Circuit.MajoritySize
import Foundations.Prob.ShiftedCopies
import Foundations.Prob.Stream

/-! # Removing the error

A form of Lemma 14.7. An obfuscator with error 1/4 can be made perfectly correct at the cost of a polynomial factor in
size (`exists_perfect`). We take the majority of many copies, and draw their coins from one short seed, shifted by a
common random string. There are then so few possible coins that, for most shifts, none of them causes a wrong answer. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

namespace Obf
variable {l s r b n z K g M R S S' t : ℕ} {ε δ : ℝ} {O : Obf l s r b} {H : V n → Fin K → V r} {a : Fin K → V r}

/-- The majority of `K` copies of `O`. The coins are one seed `σ`, and copy `j` runs on `H σ j + a j`, where `H` is a
generator and `a` is the shift. -/
def copies (O : Obf l s r b) (H : V n → Fin K → V r) (a : Fin K → V r) : Obf l s n (K * b) where
  obf p := (blocks K b).symm fun j => O.obf (p.1, H p.2 j + a j)
  eval p i := majority fun j => O.eval (blocks K b p.1 j, p.2) i

/-- Lemma 14.7(b): all shifts but a fraction 2^-z give a perfectly correct obfuscator. This is a union bound over the
descriptions, seeds, inputs and output bits. -/
theorem Errs.pr_not_copies_le (h : O.Errs (1 / 4)) (H : V n → Fin K → V r)
    (many : 16 * (4 * (l + s + s) ^ 2 + n + l + s + z) ≤ K) :
    ((unif (Fin K → V r)).pr fun a => ¬(O.copies H a).Errs 0) ≤ 1 / 2 ^ z := by
  -- For a fixed seed and a uniform shift, the copies have independent uniform coins.
  have bound := pr_not_shifts_le (enc := fun c ρ => O.obf (c, ρ))
    (dec := fun y (p : V l × Fin s) => O.eval (y, p.1) p.2)
    (f := fun c p => Notions.Description.run (n := l) (s := s) (m := s) c p.1 p.2) (η := 1 / 4) (by norm_num)
    (fun c p => by linarith [((unif _).pr_not _).ge.trans (h c p.1 p.2)]) H
  refine ((Law.pr_mono _ fun a => mt fun right c x i => ?_).trans bound).trans ?_
  · simp [copies, Law.pr, right c _ (x, i)]
  -- There are at most 2^e cases, and in each the majority is wrong with probability at most 2^-(e+z).
  set e := 4 * (l + s + s) ^ 2 + n + l + s
  have count : Fintype.card (V (4 * (l + s + s) ^ 2) × V n × V l × Fin s) ≤ 2 ^ e := by
    simp only [e, pow_add, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_assoc]
    gcongr
    exact Nat.lt_two_pow_self.le
  have rare : (1 - (1 / 4 : ℝ) ^ 2) ^ Fintype.card (Fin K) ≤ (1 / 2) ^ (e + z) := by
    rw [Fintype.card_fin]
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) many).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc _ ≤ (2 : ℝ) ^ e * (1 / 2) ^ (e + z) := by gcongr; exact_mod_cast count
    _ = 1 / 2 ^ z := by rw [pow_add (1 / 2), ← mul_assoc, ← mul_pow]; simp

/-- In particular some shift gives a perfectly correct obfuscator. -/
private theorem Errs.exists_good_shift (h : O.Errs (1 / 4)) (H : V n → Fin K → V r)
    (many : 16 * (4 * (l + s + s) ^ 2 + n + l + s + 1) ≤ K) : ∃ a, (O.copies H a).Errs 0 := by
  by_contra! none
  have := h.pr_not_copies_le H many
  norm_num [Law.pr, none] at this

/-- Lemma 14.7(c): for every shift, the copies hide what a single copy hides. -/
theorem Hides.copies (h : O.Hides S δ) (hg : HasCirc O.obf g) (hH : Pseudorandom (S' + K * g) ε H)
    (le : S' + K * g ≤ S) : (O.copies H a).Hides S' (2 * ε + K * δ) := fun c c' same => by
  have circ (c) : HasCirc (fun ρ => O.obf (c, ρ)) g := hg.comp_proj (by fun_prop)
  have := indist_shifted (s' := S') ((h c c' same).mono le le_rfl) (circ c) (circ c') hH a (by simp)
  rw [Fintype.card_fin] at this
  exact this.map_proj isProj_blocks_symm

/-- The circuit for the copies consists of the generator, the addition of the shift and `K` circuits for `O`. -/
private theorem hasCirc_copies_obf (hg : HasCirc O.obf g) (hH : HasCirc H t) :
    HasCirc (O.copies H a).obf (K * g + (t + K * r)) := by
  have coins : HasCirc (fun p : V (4 * (l + s + s) ^ 2) × V n => (p.1, H p.2 + a)) (t + K * r) :=
    ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      ((hH.comp_proj IsProj.id.snd).add ((IsProj.const a).hasCirc (s := 0)))).mono (by simp)
  have texts := HasCirc.pi_const fun j : Fin K =>
    hg.comp_proj (f := fun p : V (4 * (l + s + s) ^ 2) × (Fin K → V r) => (p.1, p.2 j)) (by fun_prop)
  rw [Fintype.card_fin] at texts
  exact isProj_blocks_symm.comp_circ (texts.comp coins)

/-- The evaluator consists of `K` evaluators of `O` and one majority for each output bit. -/
private theorem hasCirc_copies_eval (hR : HasCirc O.eval R) (hK : HasCirc (majority (ι := Fin K)) t) :
    HasCirc (O.copies H a).eval (s * t + K * R) := by
  have values := HasCirc.pi_const fun j : Fin K =>
    hR.comp_proj (f := fun p : V (K * b) × V l => (blocks K b p.1 j, p.2)) (by fun_prop)
  have votes := HasCirc.pi_const fun i : Fin s =>
    hK.comp_proj (f := fun (y : Fin K → V s) j => y j i) (by fun_prop)
  rw [Fintype.card_fin] at values votes
  exact votes.comp values

end Obf

/-- One polynomial factor `X` covers four quantities: the gates that the reduction adds, its loss in advantage, the size
of the new obfuscator and the size of its evaluator. -/
private theorem sizes {l s r b n c g M R X K e : ℕ} (pos : 0 < s) (sum : 4 * (l + s + s) ^ 2 + r + g + b ≤ M)
    (hX : X = (l + s + n + c + 2) ^ 50) (he : e = 16 * (4 * (l + s + s) ^ 2 + n + l + s + 1)) (hK : K ≤ 2 * e) :
    K * g + K * r * c ≤ X * M ∧ 2 * (K * r) + K ≤ X * M ∧
      4 * (l + s + s) ^ 2 + n + (K * g + (K * r * c + K * r)) + K * b ≤ X * M ∧
      s * (2 * e * (2 * e + 2) ^ 2) + K * R ≤ X * (R + 1) := by
  generalize hN : l + s + n + c + 2 = N at hX
  subst hX
  have hM : 0 < M := lt_of_lt_of_le (by positivity) sum
  have two : 2 ≤ N := by omega
  obtain ⟨hl, hs, hn, hc⟩ : l ≤ N ∧ s ≤ N ∧ n ≤ N ∧ c ≤ N := by omega
  replace he : e ≤ N ^ 12 := he.trans_le (by monomial_bound two)
  replace hK : K ≤ N ^ 13 := hK.trans (by monomial_bound two)
  generalize 4 * (l + s + s) ^ 2 = D at sum
  obtain ⟨hD, hr, hg, hb⟩ : D ≤ M ∧ r ≤ M ∧ g ≤ M ∧ b ≤ M := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> monomial_bound two

/-- **Perfect correctness** (a form of Lemma 14.7, with a good shift fixed). The size of the obfuscator grows by a
factor `X` that is polynomial in the small parameters, so a compressing obfuscator stays compressing if it saves more
than that. -/
theorem exists_perfect : ∃ k, ∀ {l s r b n c M R S S' X : ℕ} {ε : ℝ} (O : Obf l s r b) {G : V n → V n × F2},
    Step n c S ε G → 0 < s → O.Errs (1 / 4) → O.Hides S ε → O.Sized M R → X = (l + s + n + c + 2) ^ k →
    S' + X * M ≤ S →
    ∃ (b' : ℕ) (O' : Obf l s n b'), O'.Errs 0 ∧ O'.Hides S' (X * M * ε) ∧ O'.Sized (X * M) (X * (R + 1)) := by
  refine ⟨50, ?_⟩
  rintro l s r b n c M R S S' X ε O G step pos errs hides ⟨⟨g, maker, sum⟩, reader⟩ hX le
  obtain ⟨K, many, few, vote⟩ := exists_hasCirc_majority (x := 16 * (4 * (l + s + s) ^ 2 + n + l + s + 1)) (by omega)
  obtain ⟨work, loss, makerSize, readerSize⟩ := sizes (R := R) pos sum hX rfl few
  -- Stretch the seed with `G`, cut the result into `K` strings of coins, and fix a good shift.
  obtain ⟨a, perfect⟩ := errs.exists_good_shift (fun σ => blocks K r (stream G (K * r) σ)) many
  have coins := (step.secure.stream (j := K * r) (s' := S' + K * g) step.circ (by omega)).map_proj isProj_blocks
    (law_bijective (blocks K r).bijective)
  refine ⟨_, _, perfect, fun x x' same => (hides.copies maker coins (by omega) x x' same).mono le_rfl ?_,
    ⟨_, Obf.hasCirc_copies_obf maker (isProj_blocks.comp_circ (hasCirc_stream step.circ)), makerSize⟩,
    (Obf.hasCirc_copies_eval reader vote).mono readerSize⟩
  calc _ = (2 * (K * r) + K : ℕ) * ε := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast loss) step.secure.nonneg

end Pke.Keys
