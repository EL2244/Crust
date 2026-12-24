import OwnKey.Background.Lengths
import Shared.Complexity.Bits.Renaming
import Shared.Complexity.Bits.Strings
import Shared.Cryptography.Pseudorandom.Basic

/-! # Simple facts about affine-KDM security -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter

/-- A tuple or a table of bits, written as one string, as a `SecretKeyScheme` needs. -/
def asString (α : Type) [AddCommGroup α] [Bits α] [LinearBits α] : α ≃ Str (len α) := numberBits (Finite.equivFin _)

theorem isRenaming_asString (α : Type) [AddCommGroup α] [Bits α] [LinearBits α] : IsRenaming (asString α) :=
  isRenaming_numberBits _

/-- Every affine function can be asked for. -/
theorem Affine.exists_eval_eq {κ : ℕ} {f : Str κ → F2} (h : IsAffine f) : ∃ g : Affine κ, g.eval = f := by
  obtain ⟨b, a, sum⟩ := isAffine_iff.1 h
  let position : Fin κ ≃ Idx (Str κ) := ⟨fun j => ⟨j, ()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩
  refine ⟨(fun j => a (position j), b), funext fun X => ?_⟩
  rw [sum, add_comm]
  exact congrArg (· + b) (Fintype.sum_equiv position _ _ fun _ => rfl)

namespace SecretKeyScheme
variable {ι : Type} [Fintype ι] {T Z Z' : ℕ} {S : SecretKeyScheme T}

/-- A ciphertext has at least one bit, since it determines the message. -/
theorem size_pos (S : SecretKeyScheme T) : 0 < T := by
  have differ : S.enc (0, 0, 0) ≠ S.enc (0, 1, 0) := fun same =>
    zero_ne_one ((S.correct 0 0 0).symm.trans (by rw [same, S.correct]))
  obtain ⟨i, -⟩ := Function.ne_iff.1 differ
  exact i.pos.trans_le S.short.2.2

/-- Security against one size implies security against smaller ones. Their shorter tags are padded with zeros. -/
theorem AffineKDMSecure.mono (secure : S.AffineKDMSecure Z) (pos : 0 < Z') (le : Z' ≤ Z) : S.AffineKDMSecure Z' := by
  let pad (query : Affine S.keyLength × Str Z') := (query.1, resize Z' Z query.2)
  have free : IsProj pad := IsProj.id.fst.prodMk (isProj_resize.comp IsProj.id.snd)
  have distinct : Function.Injective pad := Function.injective_id.prodMap (resize_injective le)
  have padded (message) : (S.oracle Z message).map (fun O query => O (pad query)) = S.oracle Z' message := by
    simp only [oracle, Law.bind_eq, Law.bind_map, Law.pi_map_comp _ distinct, pad]
  intro D size
  have padding := size.subst_local (sim := fun O (_ : Unit) query => O (pad query))
    (fun j => (HasOracleCirc.queryBit j).comp_proj (free.comp IsProj.id.snd)) one_pos
  rw [← padded, ← padded]
  exact (secure _ ((padding.comp_proj (.const ((), ()))).mono (by rw [mul_one]; gcongr))).trans (by gcongr)

/-! ## Queries that are fixed in advance -/

/-- Fresh encryptions of the bits `f i X` under one uniform key X. -/
def encryptions (S : SecretKeyScheme T) (f : ι → Str S.keyLength → F2) : Law (ι → Str S.ciphertextLength) :=
  law fun (p : Str S.keyLength × (ι → Str S.coins)) i => S.enc (p.1, f i p.1, p.2 i)

/-- Encryptions of any list of affine functions of the key, with repetitions, look like encryptions of zeros. -/
theorem AffineKDMSecure.encryptions (secure : S.AffineKDMSecure Z) {f : ι → Str S.keyLength → F2}
    (affine : ∀ i, IsAffine (f i)) (room : Z' + Fintype.card ι ≤ Z) :
    S.encryptions f ≈[Z', 1 / Z] S.encryptions fun _ _ => 0 := by
  choose g eval using fun i => Affine.exists_eval_eq (affine i)
  obtain ⟨tag, distinct⟩ := exists_code ι (k := Z) <| by
    rw [Nat.card_eq_fintype_card]
    exact le_trans (by omega) Z.lt_two_pow_self.le
  have answers (message : Affine S.keyLength → Str S.keyLength → F2) :
      ((S.oracle Z message).map fun O i => O (g i, tag i)) = S.encryptions fun i => message (g i) := by
    rw [SecretKeyScheme.encryptions, law_prod, oracle, Law.bind_eq, Law.bind_map]
    refine Law.bind_congr _ fun X => Eq.trans ?_ (law_pi_eq_pi fun i r => S.enc (X, message (g i) X, r)).symm
    exact Law.pi_map_comp _ (e := fun i => (g i, tag i)) fun i j same => distinct (congrArg Prod.snd same)
  have size : Z' + Fintype.card ι * len (Str S.ciphertextLength) ≤ Z * T := calc
    _ ≤ Z' * T + Fintype.card ι * T :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ S.size_pos) (Nat.mul_le_mul_left _ (by simpa using S.short.2.2))
    _ ≤ Z * T := by rw [← add_mul]; exact Nat.mul_le_mul_right T room
  simpa only [answers, eval] using OracleIndist.values secure (fun i => (g i, tag i)) size

/-- In particular, the scheme can safely encrypt the individual bits of its own key. -/
theorem AffineKDMSecure.encrypts_key_bits (secure : S.AffineKDMSecure Z) (room : Z' + T ≤ Z) :
    (S.encryptions fun j X => X j) ≈[Z', 1 / Z] S.encryptions fun _ _ => 0 :=
  secure.encryptions (fun j => .apply j) (by rw [Fintype.card_fin]; linarith [S.short.1])

end SecretKeyScheme

/-! ## From block lengths to all sizes -/

/-- Quasi-polynomial security survives a polynomial loss and a polynomial change of the length, at the price of a
slightly smaller exponent. For a given size m we take the scheme of a block length m^Ω(1). -/
theorem kdm_at_every_size {N : BlockLengths} {d : ℕ} {γ γ' δ : ℝ} (γ'_pos : 0 < γ') (lt : γ' < γ) (δ_pos : 0 < δ)
    (secure : ∀ᶠ n in N.large, ∃ S : SecretKeyScheme (n ^ d), S.AffineKDMSecure ⌊(quasiPolynomial γ n : ℝ) ^ δ⌋₊) :
    ∀ᶠ m in atTop, ∃ T ≤ m, ∃ S : SecretKeyScheme T, S.AffineKDMSecure (quasiPolynomial γ' m) := by
  have γ_pos := γ'_pos.trans lt
  have room : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      (2 : ℝ) ^ ((d + 2 : ℕ) ^ γ' * Real.logb 2 n ^ γ') ≤ (quasiPolynomial γ n : ℝ) ^ δ := by growth
  have pos : ∀ᶠ m in atTop, 0 < quasiPolynomial γ' m := by growth
  filter_upwards [N.exists_root (secure.and (N.eventually room)) d.succ_pos, pos]
    with m ⟨n, lower, upper, ⟨S, secure⟩, n_pos, room⟩ pos
  have m_pos : 0 < m := lt_of_lt_of_le (by positivity) lower
  have log_nonneg {x : ℕ} (pos : 0 < x) : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 pos)
  refine ⟨_, (Nat.pow_le_pow_right n_pos d.le_succ).trans lower, S,
    secure.mono pos (Nat.floor_le_floor (le_trans ?_ room))⟩
  rw [← Real.mul_rpow (by positivity) (log_nonneg n_pos), ← Real.logb_pow]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two <| Real.rpow_le_rpow (log_nonneg m_pos)
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast upper)) γ'_pos.le

end OwnKey
