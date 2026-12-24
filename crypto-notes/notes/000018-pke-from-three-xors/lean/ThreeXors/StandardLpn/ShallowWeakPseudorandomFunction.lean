import ThreeXors.AnyPredicate.NoisyParities.MajorityOverRows
import ThreeXors.AnyPredicate.NoisyParities.WeakFunctionDefinitionsAgree
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements

/-! # A shallow weak pseudorandom function from LPN

Hardness of LPN gives a weak pseudorandom function of small depth (`padFnSt`). Its key consists of secrets, and its
input of ciphertexts, in which a bit is added to several LPN samples. The function decrypts each ciphertext by a
majority vote and adds the results. The number of its quadratic layers is logarithmic in the number of votes
(`layers_for_lpn_function`).

The main theorem does not need this file. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Pke.Keys Pke.Split Finset NoisyTools NoisyTools.DecP NoisyParity

/-- A sum of majorities of R bits takes about 2 log R quadratic layers, since each majority has a branching program of
size O(R²). -/
theorem layers_for_sum_of_majorities {H : Type} [Fintype H] {R j : ℕ} (hj : R * (R + 1) * 2 + 1 ≤ 2 ^ j) :
    HasTower (fun y : H → Fin R → F2 => ∑ h, majority (y h)) (j + 1)
      (Fintype.card H * (R * (R + 1) * 2 + 1 + 1) ^ 2 + 1) := by
  have pr : HasProg (fun x : Fin R → F2 => majority x) (R * (R + 1) * 2 + 1) := by
    have := HasProg.count (T := 1) (univ : Finset (Fin R)) (b := fun i (x : Fin R → F2) => x i)
      (fun i _ => IsAffine.hasProg (IsAffine.apply i)) fun k => if Fintype.card (Fin R) < 2 * k then 1 else 0
    rw [card_univ, Fintype.card_fin R] at this
    exact this.congr fun x => by simp only [majority, Fintype.card_fin]
  have top : HasTower (fun y : H → F2 => ∑ h, y h) 0 1 := IsAffine.hasTower (by fun_prop)
  have all : HasTowers (fun (y : H → Fin R → F2) h => majority (y h)) j ((R * (R + 1) * 2 + 1 + 1) ^ 2) := by
    rintro ⟨h, ⟨⟩⟩
    exact (HasProg.hasTower pr hj).comp_affine (IsAffine.apply h)
  have := top.subst all
  simp only [len_fun, len_F2, mul_one] at this
  exact this

/-- The inner product of a public vector r and a secret k. -/
def lpnInnerProduct {D : ℕ} (r k : V D) : F2 := 0 + ∑ l, r l * k l

/-- The function takes at most three more layers, which compute the votes from the key and the input. -/
theorem layers_for_lpn_function {H : Type} [Fintype H] {R j D : ℕ} (hj : R * (R + 1) * 2 + 1 ≤ 2 ^ j) :
    HasTower (fun p : (H → Fin R → V D) × (H → Fin R → (V D × V D) × F2) => sumOfMajorities lpnInnerProduct p.1 p.2)
      (j + 4) (Fintype.card H * R * (2 * (2 * D + 1) + 1) + (Fintype.card H * (R * (R + 1) * 2 + 1 + 1) ^ 2 + 1)) := by
  -- An inner product takes one layer.
  have tw : HasTower (fun p : V D × V D => lpnInnerProduct p.1 p.2) 1 (2 * D + 1) := by
    have := hasTower_affine_add_inner (O := Fin D) (IsAffine.const (0 : F2)) (u := fun c (p : V D × V D) => p.1 c)
      (v := fun c p => p.2 c) (fun c => by fun_prop) fun c => by fun_prop
    rwa [Fintype.card_fin] at this
  -- A vote is a bit of the input plus an inner product of affine functions.
  have pt (h : H) (i : Fin R) : IsAffine fun p : (H → Fin R → V D) × (H → Fin R → (V D × V D) × F2) => p.2 h i :=
    (IsAffine.apply i).comp ((IsAffine.apply h).comp IsAffine.id.snd)
  have key (h : H) (i : Fin R) : IsAffine fun p : (H → Fin R → V D) × (H → Fin R → (V D × V D) × F2) => p.1 h i :=
    (IsAffine.apply i).comp ((IsAffine.apply h).comp IsAffine.id.fst)
  have plus : HasTower (fun y : F2 × F2 => y.1 + y.2) 0 1 := IsAffine.hasTower (IsAffine.id.fst.add IsAffine.id.snd)
  have forms : HasTowers (fun (p : (H → Fin R → V D) × (H → Fin R → (V D × V D) × F2)) h i =>
      (p.2 h i).2 + lpnInnerProduct (p.2 h i).1.1 ((p.2 h i).1.2 + p.1 h i)) (1 + 1) (2 * (2 * D + 1) + 1) := by
    rintro ⟨h, i, ⟨⟩⟩
    have r : HasTowers (fun p : (H → Fin R → V D) × (H → Fin R → (V D × V D) × F2) =>
        lpnInnerProduct (p.2 h i).1.1 ((p.2 h i).1.2 + p.1 h i)) 1 (2 * D + 1) :=
      fun _ => tw.comp_affine ((pt h i).fst.fst.prodMk ((pt h i).fst.snd.add (key h i)))
    have := plus.subst ((IsAffine.hasTowers (pt h i).snd (Nat.le_add_left ..)).prodMk r)
    rw [len_prod, len_F2] at this
    exact this
  -- Feed the votes to the sum of majorities.
  have all := (layers_for_sum_of_majorities (H := H) hj).subst forms
  simp only [len_fun, len_F2, mul_one, Fintype.card_fin] at all
  exact all.mono (by omega) le_rfl

/-- Encrypt a uniform bit for each of the 2^(4n + 3) inputs. The ciphertexts hide these bits, and with probability at
least 3/4 they all decrypt correctly. The sum over 2^σ independent copies is then pseudorandom, unless every copy has an
error. -/
theorem padFnSt : LpnGivesShallowWeakPrf := by
  classical
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  refine ⟨200, fun n D a b J ρ σ L hJ vote hD hL hρ lpn => HasShallowWeakPrf.hasWeakPrf ?_⟩
  -- One instance of LPN has a sample (ψ, T) for each input, and the outputs T are pseudorandom given the vectors ψ.
  have card : Fintype.card (V (4 * n + 3)) = 2 ^ (4 * n + 3) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have ι := Fintype.equivFinOfCardEq card
  unfold LpnHardAt at lpn
  generalize 2 ^ (4 * n + 3) = Q at lpn ι
  let Ω := (Fin Q → V D) × V D × (Fin Q → Fin (b + 1))
  let ψ (ω : Ω) (x : V (4 * n + 3)) : V D := ω.1 (ι x)
  let T (ω : Ω) (x : V (4 * n + 3)) : F2 := ∑ l, ω.1 (ι x) l * ω.2.1 l + nz a (ω.2.2 (ι x))
  have e₃ : (law fun q : Ω × (Fin Q → F2) => (q.1.1, q.2)) = unif _ :=
    law_pair_unif ((law_fst fun a : Fin Q → V D => a).trans law_id) fun _ => law_id
  have hid₀ : Hides _ _ (fun ω : Ω => ω.1) fun ω i => ∑ l, ω.1 i l * ω.2.1 l + nz a (ω.2.2 i) :=
    indist_congr lpn rfl e₃.symm
  have hid : Hides _ _ ψ T := hid₀.map_shift (f := fun A x => A (ι x)) (g := fun _ y x => y (ι x))
    (fun _ => law_restrict ι.injective) (IsProj.isShift (by fun_prop))
  -- With the secrets, a vote is wrong only by the noise. So with probability 3/4 all majorities are right.
  have noise (ω : Ω) (x) : T ω x + lpnInnerProduct (ψ ω x) ω.2.1 = nz a (ω.2.2 (ι x)) := by
    simp only [T, ψ, lpnInnerProduct, zero_add]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have rare : ((unif (DcOne (V (4 * n + 3)) Ω J)).pr fun ω =>
      (fun x => majority fun i => ω.1 x + (T (ω.2 i) x + lpnInnerProduct (ψ (ω.2 i) x) (ω.2 i).2.1)) ≠ ω.1) ≤
          1 / 4 := by
    have one (x : V (4 * n + 3)) : ((unif (DcOne (V (4 * n + 3)) Ω J)).pr fun ω =>
        J < #{i | nz a ((ω.2 i).2.2 (ι x)) = 1}) ≤ 1 / 2 ^ (4 * n + 5) := by
      have u : (law fun ω : Ω => ω.2.2 (ι x)) = unif _ :=
        (law_snd fun q : V D × (Fin Q → Fin (b + 1)) => q.2 (ι x)).trans
          ((law_snd fun q : Fin Q → Fin (b + 1) => q (ι x)).trans (law_apply _))
      have v := law_pi_unif (K := fun _ : Fin (2 * J + 1) => Ω) fun _ => u
      rw [pr_unif_snd (E := fun ω : Fin (2 * J + 1) → Ω => J < #{i | nz a ((ω i).2.2 (ι x)) = 1})]
      unfold MajorityRarelyErrs at vote
      rw [← v] at vote
      exact vote
    refine (Law.pr_mono _ fun ω bad => ?_).trans ((Law.pr_exists_le_card_mul_const _ one).trans ?_)
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 bad
      simp only [noise] at hx
      exact ⟨x, lt_of_not_ge fun few => hx (Obf.majority_add_of_few few _)⟩
    · have := mul_err_le (c := (Fintype.card (V (4 * n + 3)) : ℝ)) (x := 4 * n + 3) (L := 2) (L' := 4 * n + 5)
        (by rw [card]; push_cast; exact le_rfl) le_rfl
      rw [err_eq, err_eq] at this
      exact this.trans (by norm_num)
  -- Add 2^σ independent copies, and put the secrets into the input, masked by the key.
  have xo := hides_xor (maskedVotes_hide hid) rare (2 ^ σ)
  have main := hides_with_masked_secret xo (fun ω h i => ((ω h).2 i).2.1)
      (f := inputAtAddress (A := V (4 * n + 3))) isShift_inputAtAddress_votes
  -- The function has 2ρ + 7 layers, of width at most 2^(12 σ).
  have R1 : 2 * J + 1 + 1 = 2 ^ (ρ + 1) := by rw [pow_succ]; omega
  have hj : (2 * J + 1) * (2 * J + 1 + 1) * 2 + 1 ≤ 2 ^ (2 * ρ + 3) := by
    rw [show 2 * ρ + 3 = (ρ + 1) + (ρ + 1) + 1 by omega, pow_succ, pow_add, ← R1, add_mul (2 * J + 1) 1]
    omega
  have tower := layers_for_lpn_function (H := Fin (2 ^ σ)) (D := D) hj
  rw [Fintype.card_fin] at tower
  have two : 2 ≤ 2 ^ σ := pow (show 1 ≤ σ by omega)
  have hR : 2 * J + 1 ≤ 2 ^ σ := le_trans (by omega) (pow (show ρ + 1 ≤ σ by omega))
  have w₁ : 2 ^ σ * (2 * J + 1) * (2 * (2 * D + 1) + 1) +
      (2 ^ σ * ((2 * J + 1) * (2 * J + 1 + 1) * 2 + 1 + 1) ^ 2 + 1) ≤ (2 ^ σ) ^ 12 := by
    generalize 2 ^ σ = Z at two hR hD ⊢
    generalize 2 * J + 1 = R at hR ⊢
    monomial_bound two
  rw [← pow_mul] at w₁
  -- The advantages against LPN and the probability that every copy fails add up to at most 2^-L.
  have error : 2 * (((2 * J + 1 : ℕ) : ℝ) * err (L + ρ + 200) + ((2 * J + 1 : ℕ) : ℝ) * err (L + ρ + 200)) +
      1 / 2 ^ 2 ^ σ ≤ err L := by
    have c : 4 * (2 * J + 1) ≤ 2 ^ (ρ + 3) := by rw [pow_add, ← hJ]; omega
    have a := mul_err_le (c := 4 * ((2 * J + 1 : ℕ) : ℝ)) (x := ρ + 3) (L := L + 1) (L' := L + ρ + 200)
      (by exact_mod_cast c) (by omega)
    have b := err_le hL
    rw [err_eq (2 ^ σ)] at b
    rw [← err_add_err L]
    exact add_le_add (le_of_eq_of_le (by ring) a) b
  -- Collect these facts. It remains to bound the lengths of the key and the input, and to evaluate the function.
  have deep : (2 * (σ * 12) + 4) * (2 * ρ + 3 + 4) ≤ 200 * (ρ + 1) * σ :=
    (Nat.mul_le_mul (show _ ≤ 28 * σ by omega) (show _ ≤ 7 * (ρ + 1) by omega)).trans
      ((le_of_eq (by ring)).trans (Nat.mul_le_mul_right σ (Nat.mul_le_mul_right (ρ + 1) (show 196 ≤ 200 by omega))))
  have fin : NoisyTools.HasShallowWeakPrf n (200 * (ρ + 1) * σ) (2 * ρ + 3 + 4) L := by
    refine hasShallowWeakPrf_of_spaces (s := σ * 12) (Ω := Fin (2 ^ σ) → DcOne (V (4 * n + 3)) Ω J)
      (P := fun ω k => inputAtAddress ((fun h i => ((ω h).2 i).2.1) + k) fun h => maskedVotes ψ T (ω h))
      (le_trans ?_ w₁) (le_trans ?_ w₁) (tower.mono le_rfl w₁)
      (le_trans (le_of_eq (mul_comm _ _)) (Nat.mul_le_mul_right σ (by omega))) deep
      (fun ω => isShift_inputAtAddress_key _ _)
      ((main.congr (fun _ => rfl) fun p => funext fun x => ?_).mono (pow (by omega)) error)
    · simp only [len_fun, len_F2, Fintype.card_fin, mul_one, mul_assoc]
      exact le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    · simp only [len_fun, len_prod, len_F2, Fintype.card_fin, mul_one, mul_assoc]
      exact le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    · rw [sumOfMajorities_inputAtAddress, Finset.sum_apply]
      refine sum_congr rfl fun h _ => congrArg majority (funext fun i => ?_)
      simp only [maskedVotes]
      rw [add_assoc]
  obtain ⟨k, p, f, a, b, c, d⟩ := fin
  exact ⟨k, p, f, a, b, c.mono (by omega) le_rfl, d⟩

end Pke.GeneralProof
