import Vrf.Vole.Proof.Quantum.CipherDigest
import Vrf.Vole.QuantumHide.Cipher
import Vrf.Vole.Endings.Witness.One
/-! # Trees from an ideal cipher, with digests and for each ending: the claims hold, instances at full size, and pins -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom Vrf.Math
namespace CipherTree
variable (F : CipherTree) {ζ : Ending F.X} (ok : ζ.Ok (S := F.S) F.R)
@[reducible] def runWay (e : Script (S := F.S) F.R F.z.Salt ↪ F.z.D) : F.Way :=
  ⟨ζ, ζ.running (S := F.S) F.R e, e, rfl, runsI (S := F.S) (X := F.X), runsJ (S := F.S) (X := F.X) e,
    running_ok (S := F.S) (X := F.X) ζ e, running_plain (S := F.S) (X := F.X) ζ e, ζ.wide ok⟩
@[reducible] def digestWay : F.Way :=
  ⟨ζ, ζ.chain (S := F.S) F.R, id, rfl, fun _ _ => True, digestJ (S := F.S) (X := F.X), digests_ok (S := F.S) (X := F.X) ζ, ζ.plain_chain, ζ.wide ok⟩
include ok in
theorem both (fine : F.Fine) {keep j μ crowd} (h : ∀ [w : F.Way] more, F.First more → F.HidesAt w.ζ F.kit.F keep j μ crowd more) :
    F.HidesBoth ζ keep j μ crowd := by
  refine ⟨fun e => ?_, ?_⟩
  · letI := F.runWay ok e
    rw [show F.runFakerAt ζ e = F.kit.F by cases ζ <;> rfl]
    exact h _ (first_runs fine (runKitAt_runs (S := F.S) (X := F.X) e ok (.refl _) F.sa F.co F.paths _ _))
  · letI := F.digestWay ok
    rw [show F.fakerAt ζ = F.kit.F by cases ζ <;> rfl]
    exact h _ (first_digests fine (digestKitAt_digests (S := F.S) (X := F.X) ok (.refl _) F.sa F.co F.paths _ _))
end CipherTree
theorem cipherPlain : CipherPlain := Ciphered.plain
theorem cipherEndHides : CipherEndHides := fun F _ μ fine ok big hk hs =>
  F.both ok fine fun _ one => CipherTree.hashed_at fine big one μ (by revert hk; cases F.co <;> exact id) hs
theorem sentEndHides : SentEndHides := fun F _ j μ fine ok big hk hs => F.both ok fine fun _ one => CipherTree.sent_at fine big one j μ hk hs

namespace CipherWitness
open Vrf.Vole.Real
open Witness (G₁ exact₁)
/-- The tree of QuantumHide/Cipher.lean with a hash of 137 bits, as in ref.py. -/
def cutTree (D : Type) [Fintype D] [Nonempty D] : CipherTree :=
  { grown (Bits (Fin 128)) (Bits (Fin 96)) Unit D ((card_bits _).trans_le (by norm_num)) (.keyed () 0) none with
    z := ⟨Gf 128 × Unit, Unit, D, Long, 2 ^ 32, 2 ^ 128, 2 ^ (128 + 9), true, true⟩, co := .keyed () 0, sa := .direct (.refl _)
    name := .refl _, direct := rfl, sent := none }
abbrev cutEnd (D : Type) [Fintype D] [Nonempty D] : Ending (cutTree D).X := .one (2 ^ 7) Witness.cut
/-- CipherEndHides with one hash for the ground bits and Δ, at a salt of 128 + 96 bits and μ = 2. No counter serves with chance 2^-173. -/
theorem one_hides : ∀ (D : Type) [Fintype D] [Nonempty D],
    (cutTree D).HidesBoth (cutEnd D) false 1 2 (fun q d h n => Core.work q d (h + n + 1) ^ 3 / (2 ^ 224) ^ 2) ∧
    ((cutTree D).fakerAt (cutEnd D)).stuck ≤ 1 / 2 ^ 173 := by
  intro D _ _
  obtain ⟨a, b, c, -⟩ := premises (Bits (Fin 128)) (Bits (Fin 96)) Unit D ((card_bits 96).trans_le (by norm_num)) (.keyed () 0) trivial none
  have s : card ((cutTree D).A × (cutTree D).B) = 2 ^ 224 := by
    rw [card_prod, show card (cutTree D).A = _ from card_bits 128, show card (cutTree D).B = _ from card_bits 96, ← pow_add]
  have := cipherEndHides (cutTree D) (cutEnd D) 2 ⟨a.1, a.2.1, @Normal.Trees.Witness.finite_pt _ _ _ (inferInstanceAs (Finite (Gf 128)))
    (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Node)) (inferInstanceAs (Finite (Option _))),
    trivial, rfl⟩ Witness.ref_ok (show _ < _ from (b.trans_lt (by norm_num)).trans_eq c.symm) rfl rfl
  rw [s, Nat.cast_pow, Nat.cast_ofNat] at this
  have e : Fits G₁ (Ring.Code.heap 2, Ring.Code.heap 3) 106 = Fits G₁ tree 106 := by
    funext c; simp only [Fits, tree, (rename_same ..).2.2]
  refine ⟨this, (Witness.of_many (cutTree D).toWhole (cutEnd D) (Outer.leak _) (s := 173) (show 2 ^ 128 ≤ 2 ^ (128 + 9) by decide) (Witness.many_fit.trans_eq (by rw [e]; rfl))
    (fun _ _ => trivial) ?_).1⟩
  generalize h : @card (cutTree D).G.Chal (_) = n
  rw [h.symm.trans Witness.ref_bits]; norm_num [cutTree]
/-- That tree has a running transcript where the points are long, and 256-bit digests. -/
theorem one_chains : Nonempty (Script (S := (cutTree (All Unit)).S) (cutTree (All Unit)).R (cutTree (All Unit)).z.Salt ↪ (cutTree (All Unit)).z.D) ∧
    card (cutTree Long).z.D = 2 ^ 256 ∧ (cutTree Long).R.more = 0 := ⟨⟨.refl _⟩, card_bits _, rfl⟩
/-- With the plain ending and 256-bit digests, for a hashed salt of 128 + 96 bits and for a sent salt of 108 bits. -/
theorem digest_hides : let F := grown (Bits (Fin 128)) (Bits (Fin 96)) Unit Long ((card_bits _).trans_le (by norm_num)) (.keyed () 0) none
    let F' := grown Unit (Bits (Fin 108)) (Unit × Bits (Fin 108)) Long (card_bits _).le .fresh (some (.refl _))
    F.HidesAt .plain (F.fakerAt .plain) false 1 2 (fun q d h n => Core.work q d (h + n + 1) ^ 3 / (2 ^ 224) ^ 2) (chained 3 (2 ^ 256)) ∧
    ∀ j, F'.HidesAt .plain (F'.fakerAt .plain) true j 3 (fun _ _ _ n => n.choose 4 / (2 ^ 108) ^ 3) (chained 3 (2 ^ 256)) := by
  intro F F'
  have d : (card Long : ℝ) = 2 ^ 256 := by exact_mod_cast card_bits 256
  obtain ⟨a, b, c, -⟩ : F.Fine ∧ F.blocks = 270336 ∧ card F.Seed = 2 ^ 128 ∧ _ :=
    premises _ _ _ _ ((card_bits 96).trans_le (by norm_num)) (.keyed () 0) trivial _
  obtain ⟨a', b', c', -⟩ : F'.Fine ∧ F'.blocks = 270336 ∧ card F'.Seed = 2 ^ 128 ∧ _ := premises _ _ _ _ (card_bits 108).le .fresh trivial _
  have s : card (F.A × F.B) = 2 ^ 224 := by
    rw [card_prod, show card F.A = _ from card_bits 128, show card F.B = _ from card_bits 96, ← pow_add]
  have s' : card (F'.A × F'.B) = 2 ^ 108 := by
    rw [card_prod, show card F'.A = _ from card_unit, show card F'.B = _ from card_bits 108, one_mul]
  have x := (cipherEndHides F .plain 2 a trivial (by rw [b, c]; norm_num) rfl rfl).2
  have y (j) := (sentEndHides F' .plain j 3 a' trivial (by rw [b', c']; norm_num) rfl rfl).2
  rw [s, Nat.cast_pow, Nat.cast_ofNat, show (card F.z.D : ℝ) = _ from d, show F.R.more + 3 = 3 from rfl] at x
  rw [s', Nat.cast_pow, Nat.cast_ofNat, show (card F'.z.D : ℝ) = _ from d, show F'.R.more + 3 = 3 from rfl] at y
  exact ⟨x, y⟩
/-- At the work 2^120 and 2^64 proofs, three digests of 256 bits add less than 2^-32. -/
theorem digest_figure {W n : ℝ} (hW : W ≤ 2 ^ 120) (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 64) : chained 3 (2 ^ 256) W n ≤ 1 / 2 ^ 32 := by
  have a : √(W * n / 2 ^ 256) ≤ 1 / 2 ^ 36 := Real.sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr) (show (2 : ℝ) ^ 120 * 2 ^ 64 / 2 ^ 256 ≤ _ by norm_num)⟩
  have b : 4 * n ^ 2 / 2 ^ 256 ≤ 4 * (2 ^ 64) ^ 2 / 2 ^ 256 := by gcongr
  rw [chained]; norm_num at a b ⊢; linarith
/-- Pin: the bound is that of CipherHides at the simulator's chance to give up, which is the chance that all counters fail. Digests of
four values or fewer void the bound from the first proof on. -/
theorem bound_pin : (∀ (F : Ciphered) μ n W crowd, F.boundAt F.faker.stuck μ n W crowd = F.bound μ n W crowd) ∧
    (∀ (F : CipherTree) ζ e, (F.runFakerAt ζ e).stuck = (1 - portion (ζ.Valid (Fits F.G F.tree F.cap))) ^ F.z.counters ∧
      (F.fakerAt ζ).stuck = (1 - portion (ζ.Valid (Fits F.G F.tree F.cap))) ^ F.z.counters) ∧
    ∀ (J : ℕ) (M W n : ℝ), 0 < M → M ≤ 4 → 1 ≤ n → 1 ≤ chained (J + 3) M W n :=
  ⟨fun _ _ _ _ _ => rfl, fun F ζ e => ⟨(show _ = (F.fakerAt ζ).stuck by cases ζ <;> rfl).trans (endStuck.2 _ ζ), endStuck.2 _ ζ⟩,
    fun J M W n m l h => by
      have : 1 ≤ 4 * n ^ 2 / M := by rw [le_div_iff₀ m]; nlinarith
      have := Real.sqrt_nonneg (W * n / M)
      have : (0 : ℝ) ≤ J := J.cast_nonneg
      rw [chained]; push_cast; nlinarith⟩
instance : Nonempty CipherTree := ⟨cutTree Unit⟩
end CipherWitness
end Vrf.Vole
