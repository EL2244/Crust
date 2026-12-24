import CipherToDecoding.Seeds.HardCore
import CipherToDecoding.Seeds.Stretch
import CipherToDecoding.Programs.Cipher
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# A generator from few pairs

The second half of Lemma 9.4. On the hard core, `2 ℓ` random parities of the key look uniform even given the ciphertexts
(Goldreich and Levin), and about `n - ℓ` random parities of the ciphertexts are nearly uniform (the leftover hash
lemma). Together they are longer than the key.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Matrix Shared Search

/-- A distribution of instances and plaintexts on which the key has `2 ℓ` hard-core bits and the ciphertexts are hard to
guess. -/
structure Cipher.HardCore (E : Cipher) (ℓ C : ℕ) where
  samples : Law (Sample E)
  parities : PseudorandomGiven (samples.bind fun x => law fun A : Matrix (Fin (2 * ℓ)) (ZMod E.n) F2 =>
    ((view x.1 x.2, A), A *ᵥ x.1.1)) (2 ^ ℓ) (1 / 2 ^ ℓ)
  entropy : ∀ g : Inputs E → Outputs E, (samples.pr fun x => g x.inputs = x.outputs) ≤ 2 * C / 2 ^ E.n

namespace Cipher
variable (E : Cipher) (ℓ : ℕ)

/-- The matrix that hashes the ciphertexts. -/
abbrev Hash : Type := Matrix (Fin (E.n - ℓ + 1)) (Fin (E.n / 4) × ZMod E.n) F2

/-- The public parameter of the generator: this hash, the matrices and plaintexts, and the parities of the key. -/
abbrev Parameter : Type := (E.Hash ℓ × Inputs E) × Matrix (Fin (2 * ℓ)) (ZMod E.n) F2

/-- The parities of the key and of the ciphertexts. -/
def generate (z : Block E.n × E.Parameter ℓ) : Str (2 * ℓ) × Str (E.n - ℓ + 1) :=
  (z.2.2 *ᵥ z.1, z.2.1.1 *ᵥ fun p => E.encryptOn z.1 z.2.1.2.1 (z.2.1.2.2 p.1) p.2)

theorem generate_eq (x : Sample E) (H : E.Hash ℓ) (A : Matrix (Fin (2 * ℓ)) (ZMod E.n) F2) :
    E.generate ℓ (x.1.1, (H, x.inputs), A) = (A *ᵥ x.1.1, H *ᵥ x.outputs) := by
  simp only [generate, Sample.inputs, encryptOn_entries]
  rfl

theorem programSize_mulVec {I J : Type} [Fintype I] [Fintype J] {m : ℕ} (hI : Fintype.card I ≤ m)
    (hJ : Fintype.card J ≤ m) :
    ProgramSize (fun z : (J → F2) × Matrix I J F2 => z.2 *ᵥ z.1) (1 + (m + 1) * (1 + (m + 1) * (1 + 1))) :=
  .pi hI fun i => .sum hJ (f := fun j (z : (J → F2) × Matrix I J F2) => z.2 i j * z.1 j) fun j =>
    .mul (.bit ((IsAffine.apply (δ := fun _ => F2) j).comp
        ((IsAffine.apply (δ := fun _ => J → F2) i).comp IsAffine.id.snd)))
      (.bit ((IsAffine.apply j).comp IsAffine.id.fst))

/-- A program for the generator is only polynomially larger than one for the cipher. -/
theorem exists_programSize_generate : ∃ size, PolyBounded size ∧ ∀ (E : Cipher) (c ℓ m : ℕ), E.Bounded c → ℓ ≤ E.n →
    E.n * E.n ≤ m → cipherProgramSize c E.n ≤ m → ProgramSize (E.generate ℓ) (size m) := by
  refine ⟨fun m => 1 + 3 * (1 + (m + 1) * (1 + (m + 1) * (1 + 1)) +
    (1 + (m + 1) * (1 + (m + 1) * (1 + 1)) + 1) * (1 + (m + 1) * m + 1)), by fun_prop,
    fun E c ℓ m bounded le square size => ?_⟩
  have := E.three_le
  have := (Nat.mul_le_mul_right E.n this).trans square
  have texts : ProgramSize (fun (z : Block E.n × E.Parameter ℓ) i => E.encryptOn z.1 z.2.1.2.1 (z.2.1.2.2 i))
      (1 + (m + 1) * m) :=
    .pi (by simp; omega) fun i => (bounded.programSize_encryptOn.mono size).comp_affine
      (f := fun z : Block E.n × E.Parameter ℓ => (z.1, z.2.1.2.1, z.2.1.2.2 i)) (IsProj.isAffine (by fun_prop))
  have key := (programSize_mulVec (I := Fin (2 * ℓ)) (J := ZMod E.n) (m := m) (by simp; omega)
    (by simp; omega)).comp_affine
    (f := fun z : Block E.n × E.Parameter ℓ => (z.1, z.2.2)) (IsProj.isAffine (by fun_prop))
  have hash := (programSize_mulVec (I := Fin (E.n - ℓ + 1)) (J := Fin (E.n / 4) × ZMod E.n) (m := m) (by simp; omega)
    (by simpa using (Nat.mul_le_mul_right E.n (Nat.div_le_self E.n 4)).trans square)).comp_affine
    (f := fun z : (Fin (E.n / 4) → Block E.n) × Block E.n × E.Parameter ℓ => (fun p => z.1 p.1 p.2, z.2.2.1.1))
    (IsProj.isAffine (by fun_prop))
  exact key.prodMk (hash.subst texts)

end Cipher

/-- Let `y` be pseudorandom given `x`, and let a hash of `x` be pseudorandom given a part of `x`. Then the two are
jointly pseudorandom given that part. Their coins `a` and `b` are public. -/
theorem Hidden.append {Ω A B X X' Y Y' : ℕ → Type} [∀ s, Bits (A s)] [∀ s, Bits (B s)] [∀ s, Bits (X s)]
    [∀ s, Bits (X' s)] [∀ s, Bits (Y s)] [∀ s, Bits (Y' s)] [∀ s, Finite (Y s)] [∀ s, Nonempty (Y s)]
    [∀ s, Finite (Y' s)] [∀ s, Nonempty (Y' s)]
    (μ : ∀ s, Law (Ω s)) (α : ∀ s, Law (A s)) (β : ∀ s, Law (B s)) (x : ∀ s, Ω s → X s) (y : ∀ s, Ω s → A s → Y s)
    (part : ∀ s, X s → X' s) (hash : ∀ s, B s → X s → Y' s) (easy_part : Easy part)
    (easy_hash : ∀ b : ∀ s, B s, Easy fun s => hash s (b s))
    (first : Hidden fun s => (μ s).bind fun ω => (α s).map fun a => ((x s ω, a), y s ω a))
    (second : (fun s => (β s).bind fun b => (μ s).map fun ω => (b, part s (x s ω), hash s b (x s ω))) ≋
      fun s => (β s).prod (((μ s).map fun ω => part s (x s ω)).prod (unif (Y' s)))) :
    Hidden fun s => (β s).bind fun b => (μ s).bind fun ω => (α s).map fun a =>
      (((b, part s (x s ω)), a), y s ω a, hash s b (x s ω)) := by
  -- replace `y` by a uniform string
  have one := Alike.bind β
    (f := fun s b => (μ s).bind fun ω => (α s).map fun a => (((b, part s (x s ω)), a), y s ω a, hash s b (x s ω)))
    (g := fun s b => (μ s).bind fun ω => ((α s).prod (unif (Y s))).map fun r =>
      (((b, part s (x s ω)), r.1), r.2, hash s b (x s ω)))
    fun b _ => (Alike.map first (f := fun s z => (((b s, part s z.1.1), z.1.2), z.2, hash s (b s) z.1.1)) <|
      (((Easy.const b).prodMk (easy_part.comp Easy.id.fst.fst)).prodMk Easy.id.fst.snd).prodMk
        (Easy.id.snd.prodMk ((easy_hash b).comp Easy.id.fst.fst))).congr (fun _ => rfl) fun _ => rfl
  -- then replace the hash
  have two := Alike.bind (fun s => (α s).prod (unif (Y s)))
    (f := fun s r => (β s).bind fun b => (μ s).map fun ω => (((b, part s (x s ω)), r.1), r.2, hash s b (x s ω)))
    (g := fun s r => (β s).bind fun b => (μ s).bind fun ω => (unif (Y' s)).map fun u =>
      (((b, part s (x s ω)), r.1), r.2, u))
    fun r _ => (second.map (f := fun s z => (((z.1, z.2.1), (r s).1), (r s).2, z.2.2))
      (.proj fun _ => by fun_prop)).congr (fun _ => rfl) fun _ => rfl
  refine .of_alike_prod
    (π := fun s => (α s).bind fun a => (β s).bind fun b => (μ s).map fun ω => ((b, part s (x s ω)), a))
    (one.trans (two.congr (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_))
  · simp only [Law.ex_bind, Law.ex_map]
    exact (Law.ex_congr _ fun b => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_unif_pair]
    exact Law.ex_congr _ fun a => (Law.ex_congr _ fun b => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)

/-- Two strings of `m + 1` bits in all can be rewired as a string of `m` bits and a spare bit. -/
theorem Stretch.exists_regrouping (a b m : ℕ) (total : a + b = m + 1) :
    ∃ regroup : Str a × Str b → Str m × F2, IsProj regroup ∧ law regroup = unif _ := by
  have e : Fin m ⊕ Unit ≃ Fin a ⊕ Fin b := Fintype.equivOfCardEq (by simp; omega)
  have bit (i) := (IsProj.apply (e i)).comp (IsProj.sumElim (β := F2) IsProj.id.fst IsProj.id.snd)
  refine ⟨fun z => (fun i => Sum.elim z.1 z.2 (e (.inl i)), Sum.elim z.1 z.2 (e (.inr ()))),
    (IsProj.pi fun i => bit (.inl i)).prodMk (bit (.inr ())), ?_⟩
  exact law_bijective ((Equiv.sumArrowEquivProdArrow _ _ F2).symm.trans <| (e.symm.arrowCongr (.refl F2)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ F2).trans <| (Equiv.refl _).prodCongr (Equiv.funUnique Unit F2)).bijective

variable {E : ℕ → Cipher} {ℓ : ℕ → ℕ} {C c : ℕ} (core : ∀ s, (E s).HardCore (ℓ s) C) (le : ∀ s, ℓ s ≤ (E s).n)
  (long : ∀ c : ℕ, ∀ᶠ s in atTop, c * s ≤ ℓ s)
include le long

/-- On the hard core, the output of the generator is pseudorandom given its public parameter. -/
theorem hidden_generate [Few fun s => Fin ((E s).n - ℓ s + 1)] [Few fun s => Fin ((E s).n / 4) × ZMod (E s).n] :
    Hidden fun s => (unif ((E s).Hash (ℓ s))).bind fun H => (core s).samples.bind fun x =>
      (unif (Matrix (Fin (2 * ℓ s)) (ZMod (E s).n) F2)).map fun A =>
        (((H, x.inputs), A), A *ᵥ x.1.1, H *ᵥ x.outputs) := by
  have tiny : Negl fun s => 1 / 2 ^ ℓ s := by
    simpa using Negl.two_pow_div (f := fun _ => 0) (g := ℓ) (by simpa only [zero_add] using long)
  refine Hidden.append (fun s => (core s).samples) (fun s => unif (Matrix (Fin (2 * ℓ s)) (ZMod (E s).n) F2))
    (fun s => unif ((E s).Hash (ℓ s))) (fun _ x => view x.1 x.2) (fun _ x A => A *ᵥ x.1.1)
    (fun _ v => (v.1, fun i => (v.2 i).1)) (fun _ H v => H *ᵥ fun p => (v.2 p.1).2 p.2) (.proj fun _ => by fun_prop)
    (fun H => (Easy.const H).mulVec (.proj fun _ => by fun_prop)) ?_ ?_
  -- the parities of the key are hard-core bits
  · rintro D ⟨S, ⟨c, hS⟩, circ⟩
    refine tiny.of_le ?_
    filter_upwards [hS, circ, long c] with s hS circ long
    exact (core s).parities _ (circ.mono (hS.trans (Nat.pow_le_pow_right two_pos long)))
  -- the hash of the ciphertexts is statistically close to uniform
  refine .of_close (ε := fun s => √(Fintype.card (Str ((E s).n - ℓ s + 1)) * (2 * C / 2 ^ (E s).n)) / 2)
    (.of_sq <| (tiny.feasible_mul (.const C)).mono fun s => le_of_eq ?_)
    (.of_forall fun s => leftover_hash_given (κ := unif ((E s).Hash (ℓ s))) (h := fun H v => H *ᵥ v)
      isUniversalHash_mulVec (core s).samples Sample.outputs Sample.inputs (core s).entropy)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le s)
  rw [div_pow, Real.sq_sqrt (by positivity), Fintype.card_fun, Fintype.card_fin, ZMod.card, hd, Nat.add_sub_cancel_left,
    Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_add]
  field_simp

include core in
/-- **Lemma 9.4.** A hard core with `2 ℓ` hard-core bits, where `ℓ = ω(s)`, gives a generator with the stretch `ℓ`. -/
theorem generator_of_hardCore (bounded : ∀ s, (E s).Bounded c) (poly : PolyBounded fun s => (E s).n)
    (pos : ∀ s, 0 < ℓ s) (four : ∀ s, 4 ≤ (E s).n) : Nonempty (Generator (fun s => (E s).n) ℓ) := by
  have feasible := (Small.of_poly poly).feasible
  have : Few fun s => ZMod (E s).n := .of_card (by simpa only [ZMod.card] using feasible)
  have : Few fun s => Fin ((E s).n - ℓ s + 1) := .fin (feasible.succ.mono fun _ => by omega) fun _ => Nat.succ_pos _
  have : Few fun s => Fin ((E s).n / 4) := .fin (feasible.mono fun _ => by omega) fun s => by have := four s; omega
  have : Few fun s => Fin (2 * ℓ s) := .fin ((Feasible.const 2).mul (feasible.mono le)) fun s => by have := pos s; omega
  have : Few fun s => Fin (E s).rounds := .fin (((Feasible.const c).mul feasible).mono fun s =>
    (bounded s).rounds.trans (Nat.mul_le_mul_left c (Nat.log_le_self 2 _))) fun s => (E s).rounds_pos
  -- the key is written as a string, and the `n + ℓ + 1` output bits as a string and a spare bit
  let position (s) : ZMod (E s).n ≃ Fin (E s).n := Fintype.equivFinOfCardEq (ZMod.card _)
  choose regroup wires uniform using fun s =>
    Stretch.exists_regrouping (2 * ℓ s) ((E s).n - ℓ s + 1) ((E s).n + ℓ s) (by have := le s; omega)
  obtain ⟨size, polySize, program⟩ := Cipher.exists_programSize_generate
  refine ⟨{
    Public := fun s => (E s).Parameter (ℓ s)
    joint := fun s => (unif ((E s).Hash (ℓ s))).bind fun H => (core s).samples.bind fun x =>
      (unif (Matrix (Fin (2 * ℓ s)) (ZMod (E s).n) F2)).map fun A =>
        (fun i => x.1.1 ((position s).symm i), (H, x.inputs), A)
    run := fun s z => regroup s ((E s).generate (ℓ s) (fun a => z.1 (position s a), z.2))
    program := ⟨_, ?_, fun s => (ProgramSize.affine (wires s).isAffine).comp <|
      (program (E s) c (ℓ s) _ (bounded s) (le s) (le_max_left _ _) (le_max_right _ _)).comp_affine
        (IsProj.isAffine (by fun_prop))⟩
    hidden := ((hidden_generate core le long).map .id ((Easy.proj wires).comp Easy.id.snd)
      (.of_forall fun s _ => uniform s)).congr fun s => ?_ }⟩
  · simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
    exact (poly.add (poly.mono le)).succ.succ.quasiPolyBounded.mul
      (polySize.comp_quasiPoly ((poly.mul poly).quasiPolyBounded.max (quasiPoly_cipherProgramSize c poly))).succ
  · simp only [Law.bind_map, Law.map_map, Equiv.symm_apply_apply, ← Cipher.generate_eq]

end CipherToDecoding
