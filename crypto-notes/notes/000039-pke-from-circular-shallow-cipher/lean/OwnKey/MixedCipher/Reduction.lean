import OwnKey.Background.Distinguishers
import OwnKey.Background.WeakPRF
import OwnKey.MixedCipher.Construction

/-! # An attack on the scheme recovers the key of the mixed cipher (Proposition 9.4)

By Lemma 9.1 it is enough to show that the key X is hard to find from encryptions of zero. We imitate these encryptions
with known plaintexts of the mixed cipher, for an X whose first block is the unknown k.

Choose a seed z, and declare some uniform blocks to be the labels of its bits. Their masks, which we do not know, make
up X. As the coins `a` of an encryption, use values of the pseudorandom function f_z. Running its circuit on the labels
gives a label for each product of a coin and a bit of the seed, and that is all we need: k cancels between the noise and
⟨a, X⟩. -/

set_option synthInstance.maxSize 512

noncomputable section
namespace OwnKey.Construction
open Complexity Cryptography Function

variable {n l d N T Z : ℕ} {P : Equiv.Perm (Str n)} {f : Str l → Str d → F2} (C : Construction P f T)

/-! ## Imitating encryptions of zero -/

section
variable (z : Str l) (L : Fin l → Str n)

/-- The key in which K₀ = k, and in which the bits of z have the labels L. The label of z₀ = 1 is then zero. -/
def keyOf (k : Str n) : Position l n → F2 := uncurry fun i => i.elim 0 L + seedBit z i • k

theorem keyOf_first (k : Str n) : curry (keyOf z L k) none = k := by simp [keyOf, seedBit]

/-- **A few labels are free.** With uniform labels the key is uniform, whatever the seed is. -/
theorem keyOf_uniform : (law fun p : (Fin l → Str n) × Str n => keyOf z p.1 p.2) = unif _ := by
  refine law_bijective (bijective_iff_has_inverse.2
    ⟨fun X => (fun h => curry X (some h) + z h • curry X none, curry X none), fun p => ?_, fun X => ?_⟩)
  · simp [keyOf, seedBit, LinearBits.add_add_cancel_right]
  · funext ⟨i, j⟩
    cases i <;> simp [keyOf, seedBit, LinearBits.add_add_cancel_right]

/-- We get a label of f_z(u) zᵢ by running gᵢ on the labels of its inputs. The public inputs have the label zero. -/
theorem canSample_label (i : Option (Fin l)) (u : Str d) :
    CanSample P (fun k (_ : Unit) => law fun ρ => (ρ, C.mask (keyOf z L k) i u ρ + (f z u * seedBit z i) • k))
      ((T + 1) * (167 * T)) := by
  refine (((C.g i).canSample_label C.size (inputBits z u)).comp_proj (.const (Sum.elim L 0))).congr fun k _ => ?_
  have masks : inputMasks (curry (keyOf z L k)) u = fun j => Sum.elim L 0 j + inputBits z u j • k := by
    funext j
    cases j <;> simp [inputMasks, inputBits, keyOf, seedBit]
  simp only [mask, masks, keyOf_first, C.computes]

/-- **The unknown key cancels** (equation 9.3). The last bit of an encryption of zero is a function of labels alone:
those of the seed, and those of the products of a coin and a bit of the seed, whose masks are M. -/
theorem unknown_key_cancels (k : Str n) (M : Position l n → Str n) (a : Position l n → F2) :
    ∑ q, M q q.2 + a ⬝ᵥ keyOf z L k = ∑ q, ((M q + (a q * seedBit z q.1) • k) + a q • q.1.elim 0 L) q.2 := by
  rw [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [keyOf, uncurry, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- So from known plaintexts we can sample an encryption of zero whose coins are the values of f_z at the points u. -/
theorem canSample_encryption (u : Position l n → Str d) :
    CanSample P (fun k (_ : Unit) => law fun ρ => encrypt C.noise (keyOf z L k) 0 ((u, ρ), fun q => f z (u q)))
      (T ^ 14) := by
  have labels := CanSample.pi fun q : Position l n => C.canSample_label z L q.1 (u q)
  -- A small circuit makes the ciphertext from the public strings and the labels.
  have input := IsProj.id (α := Unit × (Position l n → (Fin (T + 1) → Fin 4 → Str n) × Str n))
  have result (q : Position l n) := (IsProj.apply q).comp input.snd
  have coins := ((IsProj.const u).prodMk (.pi fun q => (result q).fst)).prodMk (.const fun q => f z (u q))
  have last_bit := HasCirc.sum .univ fun (q : Position l n) _ =>
    ((IsProj.apply q.2).comp (result q).snd).op (· + ·) (.const ((f z (u q) • q.1.elim 0 L) q.2))
  refine ((labels.map (coins.wiring.prodMk last_bit)).congr fun k _ => ?_).mono ?_
  · rw [← law_pi_eq_pi]
    exact law_congr fun ρ => Prod.ext rfl ((add_zero _).trans (unknown_key_cancels ..))
  · obtain ⟨two_le, _, _, _⟩ := C.bounds le_rfl
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, len_F2]
    monomial_bound two_le

end

/-! ## The key is hard to find -/

/-- An attacker reads N ciphertexts and guesses the key. -/
abbrev Attacker (n l d T N : ℕ) : Type :=
  (Fin N → Ciphertext (Position l n) ((Position l n → Str d) × PublicStrings n l T)) → Position l n → F2

/-- The attacker finds X from the N encryptions of zero that have the public strings ρ, the points u and the coins
`a`. -/
def Finds (A : Attacker n l d T N) (X : Position l n → F2) (ρ : Fin N → PublicStrings n l T)
    (u : Fin N × Position l n → Str d) (a : Fin N × Position l n → F2) : Prop :=
  A (fun t => encrypt C.noise X 0 ((fun q => u (t, q), ρ t), fun q => a (t, q))) = X

/-- **Step 1: a seed.** A small circuit can test whether the attacker succeeds. So the attacker does about as well when
the coins are values of a weak pseudorandom function. -/
theorem coins_from_a_seed (prf : IsWeakPRF f (Z ^ 25)) (large : T ≤ Z) (few : N ≤ Z) {A : Attacker n l d T N}
    (size : HasCirc A Z) (X ρ) :
    ((unif _).pr fun (u, a) => C.Finds A X ρ u a) ≤
      ((unif _).pr fun (z, u) => C.Finds A X ρ u (f z ∘ u)) + 1 / (Z ^ 25 : ℕ) := by
  have ciphertexts := HasCirc.pi_const fun t : Fin N => (hasCirc_encrypt C.hasCirc_noise).comp_proj
    (f := fun p : (Fin N × Position l n → Str d) × (Fin N × Position l n → F2) =>
      (X, 0, (fun q => p.1 (t, q), ρ t), fun q => p.2 (t, q))) (by fun_prop)
  have test := (size.comp ciphertexts).eqTest (IsProj.const X).wiring
  obtain ⟨two_le, _, _, _⟩ := C.bounds large
  refine pr_le_of_test (Indist.symm (prf (Fin N × Position l n) ?_)) (test.mono ?_) <;>
  · simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, len_fun, len_F2]
    monomial_bound two_le

/-- **Steps 2 to 4: the reduction.** With such coins we can sample the encryptions, and hence the attacker's guess for
the first block of X. That block is k, so the attacker rarely finds X. -/
theorem seeded_attack_fails (hard : KeyRecoveryIsHard P (Z ^ 25)) (large : T ≤ Z) (few : N ≤ Z)
    {A : Attacker n l d T N} (size : HasCirc A Z) (z u) :
    ((unif _).ex fun X => (unif _).pr fun ρ => C.Finds A X ρ u (f z ∘ u)) ≤ 2 / (4 * Z : ℕ) := by
  obtain ⟨two_le, _, -, -⟩ := C.bounds large
  rw [← ex_unif_comp (keyOf_uniform z), ex_unif_pair]
  refine Law.ex_le_const _ fun L => ?_
  have encryptions := CanSample.pi fun t : Fin N => C.canSample_encryption z L fun q => u (t, q)
  have first_block : IsProj fun X : Position l n → F2 => curry X none := .pi fun j => .apply (none, j)
  have guess := (encryptions.map (first_block.comp_circ (size.comp_proj IsProj.id.snd))).mono (S' := Z ^ 16)
    (by rw [Fintype.card_fin]; monomial_bound two_le)
  refine le_trans (Law.ex_mono _ fun k => ?_)
    (hard.cannot_sample_key C.size.forward guess () (by positivity) (by positivity) (by monomial_bound two_le))
  rw [← law_pi_eq_pi]
  exact Law.pr_mono (unif _) fun ρ found => (congrArg (curry · none) found).trans (keyOf_first z L k)

/-- Together, the two steps show that the key of the scheme is hard to find. -/
theorem key_is_hard_to_find (prf : IsWeakPRF f (Z ^ 25)) (hard : KeyRecoveryIsHard P (Z ^ 25)) (large : T ≤ Z) :
    KeyIsHardToFind C.noise Z := by
  intro N few A size
  have two_le := (C.bounds large).1
  have room : 2 * Z ≤ Z ^ 25 := by monomial_bound two_le
  let regroup : (Fin N → PublicStrings n l T) × (Fin N × Position l n → Str d) × (Fin N × Position l n → F2) ≃
      (Fin N → (Position l n → Str d) × PublicStrings n l T) × (Fin N → Position l n → F2) :=
    ⟨fun (ρ, u, a) => (fun t => (curry u t, ρ t), curry a),
      fun (v, a) => (fun t => (v t).2, uncurry fun t => (v t).1, uncurry a), fun _ => rfl, fun _ => rfl⟩
  calc _ = (unif _).ex fun X => (unif _).ex fun ρ => (unif _).pr fun (u, a) => C.Finds A X ρ u a := by
        refine Law.ex_congr _ fun X => ?_
        have same := pr_unif_equiv regroup fun p => A (fun t => encrypt C.noise X 0 (p.1 t, p.2 t)) = X
        exact (pr_unif_prod _).symm.trans (same.symm.trans (pr_unif_prod _))
    -- Step 1.
    _ ≤ (unif _).ex fun X => (unif _).ex fun ρ =>
          ((unif _).pr fun (z, u) => C.Finds A X ρ u (f z ∘ u)) + 1 / (Z ^ 25 : ℕ) :=
        Law.ex_mono _ fun X => Law.ex_mono _ fun ρ => C.coins_from_a_seed prf large few size X ρ
    _ = ((unif _).ex fun (z, u) => (unif _).ex fun X => (unif _).pr fun ρ => C.Finds A X ρ u (f z ∘ u)) +
          1 / (Z ^ 25 : ℕ) := by
        simp only [Law.ex_add, Law.ex_const]
        exact congrArg (· + _) ((Law.ex_congr _ fun X => Law.ex_comm ..).trans (Law.ex_comm ..))
    -- Steps 2 to 4, for each seed and each list of points.
    _ ≤ 2 / (4 * Z : ℕ) + 1 / (2 * Z : ℕ) :=
        add_le_add (Law.ex_le_const _ fun (z, u) => C.seeded_attack_fails hard large few size z u) (by gcongr)
    _ = 1 / Z := by push_cast; ring

/-- **Proposition 9.4.** There is an absolute constant c with the following property for all Z ≥ T. If f is a Z^c-secure
weak pseudorandom function and key recovery is Z^c-hard, then the scheme is affine-KDM secure against size Z. -/
theorem scheme_is_secure : ∃ c > 0, ∀ {n l d T Z : ℕ} {P : Equiv.Perm (Str n)} {f : Str l → Str d → F2}
    (C : Construction P f T), T ≤ Z → IsWeakPRF f (Z ^ c) → KeyRecoveryIsHard P (Z ^ c) →
      C.scheme.AffineKDMSecure Z := by
  -- Apply Lemma 9.1 to attackers of size Z^20, which are as large as the scheme. It multiplies the exponent by 20 · 23,
  -- and the reduction multiplies it by 25.
  refine ⟨20 * 20 * 23 * 25, by omega, fun {n l d T Z P f} C large prf hard => ?_⟩
  have grows (x e : ℕ) : x ≤ x ^ (e + 1) := Nat.le_self_pow e.succ_ne_zero x
  rw [pow_mul, pow_mul, pow_mul] at prf hard
  have key := C.key_is_hard_to_find prf hard (large.trans ((grows ..).trans ((grows ..).trans (grows ..))))
  exact (key.affineKDMSecure _ _ (Nat.pow_le_pow_left large 20)).mono (by linarith [(C.bounds large).1]) (grows ..)

end OwnKey.Construction
