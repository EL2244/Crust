import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import ThreeXors.PublicKeys.CompressingObfuscator.RemovingErrorByMajority
import Foundations.PolyTime.Circuit.Stream

/-! # Removing the error in polynomial time

Lemma 14.7 for families of parameters (`UObf.exists_perfect`). The construction is that of `RemovingErrorByMajority`,
but no good shift is fixed: the shift is a random string, which becomes a part of the index of the family. The result is
secure for every shift, and perfectly correct for all but a fraction 2^-z. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e small : α → Unif.Tree} {l s r b n z M : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}
  {O : ∀ a, Obf (l a) (s a) (r a) (b a)}

section Copies
variable {K g t : α → ℕ} {H : ∀ a, V (n a) → Fin (K a) → V (r a)} {y : ∀ a, Fin (K a) → V (r a)}

/-- The circuit for the copies is written in polynomial time from the shift `y`. -/
private theorem uCirc_copies_obf (hK : PTime e K) (hr : PTime e r) (hb : PTime e b) (hy : PTime e y)
    (hg : UCirc e (fun a => (O a).obf) g) (hH : UCirc e H t) :
    UCirc e (fun a => ((O a).copies (H a) (y a)).obf) fun a => K a * g a + (t a + K a * r a) := by
  have shifted : UCirc e (fun a (p : V (4 * (l a + s a + s a) ^ 2) × V (n a)) => H a p.2 + y a)
      fun a => t a + K a * r a :=
    (UCirc.add (t := fun _ => 0) (by ptime) (hH.comp_proj (by ptime)) (UProj.uCirc (by ptime))).mono (by simp)
  have coins := (UProj.uCirc (s := fun _ => 0) UProj.id.fst).prodMk shifted
  have texts := UCirc.pi_const (Listed.fin hK) (s := g)
    (f := fun a (p : V (4 * (l a + s a + s a) ^ 2) × (Fin (K a) → V (r a))) j => (O a).obf (p.1, p.2 j))
    ((hg.pull Sigma.fst ptree_ext).comp_proj (by ptime))
  have join : UProj e fun a (x : Fin (K a) → V (b a)) => (blocks (K a) (b a)).symm x :=
    show UProj e fun a (x : Fin (K a) → V (b a)) (q : Fin (K a * b a)) =>
      x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 by ptime
  exact (join.comp_circ (texts.comp coins)).mono (by simp)

/-- The majority of the copies is evaluated in polynomial time. -/
private theorem ptime_copies_eval (hK : PTime e K) (hs : PTime e s) (hb : PTime e b)
    (eval : PTime (ext e fun a => V (b a) × V (l a)) fun p => (O p.1).eval p.2) :
    PTime (ext e fun a => V (K a * b a) × V (l a)) fun p => ((O p.1).copies (H p.1) (y p.1)).eval p.2 := by
  have values : PTime (ext e fun a => V (K a * b a) × V (l a)) fun p (j : Fin (K p.1)) =>
      (O p.1).eval (fun i => p.2.1 (finProdFinEquiv (j, i)), p.2.2) := by ptime
  show PTime (ext e fun a => V (K a * b a) × V (l a)) fun p i =>
    majority fun j => (O p.1).eval (fun i => p.2.1 (finProdFinEquiv (j, i)), p.2.2) i
  unfold majority
  ptime

end Copies

/-- The factor K (c + 4) + n + 1 covers the gates that the reduction adds, its loss in advantage and the size of the new
obfuscator. -/
private theorem sizes {D r b n c g M K : ℕ} (pos : 0 < M) (sum : D + r + g + b ≤ M) :
    K * g + K * r * c ≤ (K * (c + 4) + n + 1) * M ∧ 2 * (K * r) + K ≤ (K * (c + 4) + n + 1) * M ∧
      D + n + (K * g + (K * r * c + K * r)) + K * b ≤ (K * (c + 4) + n + 1) * M := by
  obtain ⟨hD, hr, hg, hb⟩ : D ≤ M ∧ r ≤ M ∧ g ≤ M ∧ b ≤ M := by omega
  have := Nat.mul_le_mul_left K hr
  have := Nat.mul_le_mul_left K hg
  have := Nat.mul_le_mul_left K hb
  have := Nat.mul_le_mul_left K pos
  have := Nat.mul_le_mul_left n pos
  have := Nat.mul_le_mul_right c (Nat.mul_le_mul_left K hr)
  have : (K * (c + 4) + n + 1) * M = K * M * c + 4 * (K * M) + n * M + M := by ring
  omega

/-- **Perfect correctness** (a form of Lemma 14.7). The obfuscators `O'` are indexed by a shift of `L` bits, and are
larger than `O` by a factor `Y` that is polynomial in the small parameters. All of them are secure, and all but a
fraction 2^-z have no error. -/
theorem UObf.exists_perfect (h : UObf e O M) (le : PTree e small) (hl : PTime small l) (hs : PTime small s)
    (hn : PTime small n) (hz : PTime small z) (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2)
    (pos : ∀ a, 0 < s a) :
    ∃ (L b' Y : α → ℕ) (O' : ∀ p : Σ a, V (L a), Obf (l p.1) (s p.1) (n p.1) (b' p.1)), PTime e L ∧ PBound small Y ∧
      (UObf (ext e fun a => V (L a)) O' fun p => Y p.1 * M p.1) ∧ ∀ a,
        ((O a).Errs (1 / 4) → ((unif (V (L a))).pr fun y => ¬(O' ⟨a, y⟩).Errs 0) ≤ 1 / 2 ^ z a) ∧
        ∀ S S' ε, Pseudorandom S ε (G a) → (O a).Hides S ε → S' + Y a * M a ≤ S →
          ∀ y, (O' ⟨a, y⟩).Hides S' (Y a * M a * ε) := by
  obtain ⟨hl', hs', hr, hb, ⟨g, maker, sum⟩, eval⟩ := h
  obtain ⟨c, hc, step⟩ := time.uCirc (f := G) (.cube hn) (by ptime)
  -- The number `K` of copies is polynomial in the small parameters.
  have count : PTime small fun a => 16 * (4 * (l a + s a + s a) ^ 2 + n a + l a + s a + z a) := by ptime
  obtain ⟨K, few, many⟩ := count.pbound.exists_ptime
  have hK : PTime e K := few.pull id le
  have hn' : PTime e n := hn.pull id le
  have size (a) := sizes (n := n a) (c := c a) (K := K a)
    (lt_of_lt_of_le (by have := pos a; positivity) (sum a)) (sum a)
  -- Stretch the seed with `G`, and cut the result into `K` strings of coins.
  let H (a) (σ : V (n a)) := blocks (K a) (r a) (stream (G a) (K a * r a) σ)
  have cut : UProj e fun a (x : V (K a * r a)) => blocks (K a) (r a) x :=
    show UProj e fun a (x : V (K a * r a)) j i => x (finProdFinEquiv (j, i)) by ptime
  have coins : UCirc e H fun a => K a * r a * c a :=
    cut.comp_circ (UCirc.stream (step.pull id le) (by ptime) (by ptime))
  -- Given the shift, the circuit of the copies is written and their majority is evaluated in polynomial time.
  have shifts : PTime (ext e fun a => V (K a * r a)) fun p => blocks (K p.1) (r p.1) p.2 :=
    show PTime (ext e fun a => V (K a * r a)) fun p j i => p.2 (finProdFinEquiv (j, i)) by ptime
  have maker' := uCirc_copies_obf hK.weaken hr.weaken hb.weaken shifts (maker.pull Sigma.fst ptree_ext)
    (coins.pull Sigma.fst ptree_ext)
  have eval' := ptime_copies_eval (O := fun p : Σ a, V (K a * r a) => O p.1) (H := fun p => H p.1)
    (y := fun p => blocks _ _ p.2) hK.weaken hs'.weaken hb.weaken (eval.pull _ (ptree_ext.ext_map _))
  refine ⟨fun a => K a * r a, fun a => K a * b a, fun a => K a * (c a + 4) + n a + 1,
    fun p => (O p.1).copies (H p.1) (blocks _ _ p.2), by ptime,
    ((few.pbound.mul (hc.add (.const 4))).add hn.pbound).add (.const 1),
    ⟨hl'.weaken, hs'.weaken, hn'.weaken, by ptime,
      ⟨_, maker', fun p => (size p.1).2.2⟩, eval'⟩,
    fun a => ⟨fun errs => ?_, fun S S' ε secure hides le y => ?_⟩⟩
  -- Few shifts leave an error.
  · have := errs.pr_not_copies_le (H a) (many a)
    rwa [← law_bijective (blocks (K a) (r a)).bijective, pr_law] at this
  -- The stretched seed is pseudorandom, so every shift gives a secure obfuscator.
  · obtain ⟨work, loss, -⟩ := size a
    dsimp only at le
    have random := (secure.stream (j := K a * r a) (s' := S' + K a * g a) (step.hasCirc a) (by omega)).map_proj
      isProj_blocks (law_bijective (blocks (K a) (r a)).bijective)
    refine fun x x' same => (hides.copies (maker.hasCirc a) random (by omega) x x' same).mono le_rfl ?_
    calc _ = (2 * (K a * r a) + K a : ℕ) * ε := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast loss) secure.nonneg

end Pke.IndependentFactors
