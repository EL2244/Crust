import BlockCiphers.Definitions.SchemeSecurity
import OwnKey.Background.KDM
import OwnKey.Scheme.Levels

/-! # From affine functions of the key to projections

The companion paper (note 000023) needs less than affine-KDM security. It asks for a secret-key scheme with keys of m bits that is
safe for a single message of (m + 1) m bits, each of which depends on one bit of the key. We get such a scheme by
encrypting bit by bit under a prefix of the key. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter Bridges
open ThreeXors (Blocks)

namespace SecretKeyScheme
variable {T m Z Z' : ℕ}

/-- The scheme for messages of (m + 1) m bits and keys of m bits. -/
def bitByBit (S : SecretKeyScheme T) (m : ℕ) : ThreeXors.Cipher m where
  coins := len (Blocks m → Str S.coins)
  ctLen := len (Blocks m → Str S.ciphertextLength)
  enc x w r := asString (Blocks m → Str S.ciphertextLength) fun j =>
    S.enc (resize m _ x, w j, (asString (Blocks m → Str S.coins)).symm r j)
  dec y j := S.dec (resize m _ fun i => y (.inr i),
    (asString (Blocks m → Str S.ciphertextLength)).symm (fun i => y (.inl i)) j)
  correct x _ _ := funext fun j =>
    (congrArg (fun c : Blocks m → _ => S.dec (resize m _ x, c j)) (Equiv.symm_apply_apply ..)).trans (S.correct ..)

theorem bitByBit_short (S : SecretKeyScheme T) (m : ℕ) : (S.bitByBit m).ctLen ≤ (m + 1) * m * T := by
  simpa [bitByBit] using Nat.mul_le_mul_left ((m + 1) * m) S.short.2.2

theorem bitByBit_small (S : SecretKeyScheme T) {size : ℕ} (le : (m + 1) * m * T ≤ size) :
    ThreeXors.HasCircuit (S.bitByBit m).dec size := by
  let Ciphertexts := Blocks m → Str S.ciphertextLength
  have read (j : Blocks m) : IsProj fun y : Fin (len Ciphertexts) ⊕ Fin m → F2 =>
      (resize m S.keyLength fun i => y (.inr i), (asString Ciphertexts).symm (fun i => y (.inl i)) j) :=
    (isProj_resize.comp (by fun_prop)).prodMk
      ((IsProj.apply j).comp ((isRenaming_asString _).proj_symm.comp (by fun_prop)))
  exact (hasCircuit_iff _).2 ((HasCirc.pi_const fun j => S.small.2.comp_proj (read j)).mono (by simpa using le))

/-- Once the unused bits of the key are fixed, each bit of the message is an affine function of the rest of the key. -/
theorem AffineKDMSecure.bitByBit {S : SecretKeyScheme T} (secure : S.AffineKDMSecure Z) (short : T ≤ m) (pos : 0 < Z')
    (room : Z' + (m + 1) * m ≤ Z) : (S.bitByBit m).KDM Z' := by
  intro i f
  let message (x : Str m) (j : Blocks m) : F2 := f j (x (i j))
  let Coins := Blocks m → Str S.coins
  let write := asString (Blocks m → Str S.ciphertextLength)
  let ciphertext (w : Str m → Blocks m → F2) (p : Str m × Str (len Coins)) :=
    write fun j => S.enc (resize m _ p.1, w p.1 j, (asString Coins).symm p.2 j)
  have coins := (describes_bits m).pairs_unif (describes_bits (len Coins))
  suffices law (ciphertext message) ≈[Z', 1 / Z'] law (ciphertext fun _ _ => 0) from
    (indistinguishable_iff coins coins _ _).2 this
  have used : IsPart (fun x : Str m => resize m S.keyLength x) fun rest X => overwrite X rest :=
    ⟨fun _ _ => resize_overwrite (S.short.1.trans short) .., overwrite_resize,
      fun _ _ _ => funext fun j => by unfold overwrite; split_ifs <;> rfl⟩
  have fix_rest (w : Str m → Blocks m → F2) : law (ciphertext w) =
      (unif (Str m)).bind fun rest => (S.encryptions fun j X => w (overwrite X rest) j).map write := by
    refine (used.law_prod_eq _).trans (Law.bind_congr _ fun rest => ?_)
    rw [SecretKeyScheme.encryptions, law_map]
    refine Eq.trans ?_ (law_comp_snd (fun _ => law_bijective (asString Coins).symm.bijective) _)
    simp only [ciphertext, used.get_set]
  rw [fix_rest message, fix_rest fun _ _ => 0]
  refine Indist.bind _ fun rest => ?_
  have affine (j : Blocks m) : IsAffine fun X : Str S.keyLength => message (overwrite X rest) j :=
    (IsAffine.of_F2 (β := F2) (f j)).comp
      ((IsProj.apply (i j)).comp (isProj_overwrite.comp (IsProj.id.prodMk (.const rest)))).isAffine
  exact ((secure.encryptions (Z' := Z') affine (by simpa using room)).map_proj (isRenaming_asString _).proj).mono le_rfl
    (one_div_natCast_le pos (by omega))

end SecretKeyScheme

/-- Affine-KDM security against size 2^((log m)^γ) gives the hypothesis of the companion paper at every fraction between
1 and γ. -/
theorem projectionKDM_of_affineKDM {γ : ℝ} {g h : ℕ} (pos : 0 < h) (h_lt : h < g) (lt : (g / h : ℝ) < γ)
    (secure : ∀ᶠ m in atTop, ∃ T ≤ m, ∃ S : SecretKeyScheme T, S.AffineKDMSecure (quasiPolynomial γ m)) :
    ThreeXors.ProjectionKDM g h := by
  have room : ∀ᶠ m : ℕ in atTop, 2 ^ ⌊(m.log2 : ℝ) ^ (g / h : ℝ)⌋₊ + (m + 1) * m ≤ quasiPolynomial γ m := by
    have one_lt : (1 : ℝ) < g / h := (one_lt_div (Nat.cast_pos.2 pos)).2 (Nat.cast_lt.2 h_lt)
    generalize (g / h : ℝ) = α at one_lt lt
    growth
  obtain ⟨N, large⟩ := eventually_atTop.1 (secure.and room)
  -- Below N, where no security is required, use the scheme for N.
  choose T short S secure using fun m => (large (max m N) (le_max_right m N)).1
  obtain ⟨c, polynomial⟩ : Shared.PolyBounded fun m => (m + 1) * m * T m :=
    .mono (g := fun m => (m + 1) * m * max m N) (by fun_prop) fun m => Nat.mul_le_mul_left _ (short m)
  refine ⟨fun m => (S m).bitByBit m, c, N,
    fun m => ⟨((S m).bitByBit_short m).trans (polynomial m), (S m).bitByBit_small (polynomial m)⟩,
    fun m ge k small => ?_⟩
  refine (secure m).bitByBit ((short m).trans_eq (max_eq_left ge)) k.two_pow_pos ?_
  rw [max_eq_left ge]
  linarith [(large m ge).2, Nat.pow_le_pow_right two_pos ((le_floor_rpow_fraction_iff pos).2 small)]

end OwnKey
