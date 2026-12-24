import LpnToLwe.LPN.Digits
import LpnToLwe.Relation.Definition
import LpnToLwe.SubsetSum.Planted
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Part

/-!
# Pads with few symbols

Lemma 18.4. Sparse subset sum modulo 2, used once for each binary digit, gives a pad without noise: the symbols of the
key are the choices from the lists. Using this pad as the secret of LPN modulo `Q` gives a pad with as many rows as we
like, whose noise is rare.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset Matrix

variable {ι Λ V : Type} [Fintype ι] [Fintype Λ] [Fintype V] [DecidableEq V] {S T k w b d J : ℕ} {ε δ : ℝ}

/-- The binary vector that selects the chosen entries. -/
def selection {R : Type} [CommRing R] (key : Λ → V) (c : Λ × V) : R := if key c.1 = c.2 then 1 else 0

theorem dotProduct_selection {R : Type} [CommRing R] (a : Λ × V → R) (key : Λ → V) :
    a ⬝ᵥ selection key = ∑ l, a (l, key l) := by
  simp [dotProduct, selection, Fintype.sum_prod_type]

/-- Subset sum as a system of equations. -/
theorem system_of_subsetSum {R : Type} [CommRing R] [Finite R] [Nonempty V] (h : subsetSum (ι → R) Λ V ≋[S, ε] unif _) :
    system (law fun key : Λ → V => (selection key, (0 : ι → R))) ≋[S, ε] unif _ :=
  AffIndist.planted_map (rhs' := fun key (A : ι → Λ × V → R) i => A i ⬝ᵥ selection key + 0) h (fun P i c => P c i) id
    (fun A => ⟨fun c i => A i c, rfl⟩) Function.surjective_id fun key _ P => by
      ext i
      simp [dotProduct_selection]

/-- There is a pad distribution with `d` symbols of `b` bits and no noise. -/
def HasNoiselessPad (Q : ℕ) [NeZero Q] (ι : Type) [Fintype ι] (S : ℕ) (ε : ℝ) (d b : ℕ) : Prop :=
  ∃ pad : Pad Q ι d b, pad.Secure S ε ∧ pad.noise = 0

theorem HasNoiselessPad.le {Q : ℕ} [NeZero Q] (h : HasNoiselessPad Q ι S ε d b) (le : ε ≤ δ) :
    HasNoiselessPad Q ι S δ d b := h.imp fun _ h => ⟨AffIndist.le h.1 le, h.2⟩

theorem HasNoiselessPad.hasPad {Q : ℕ} [NeZero Q] (h : HasNoiselessPad Q ι S ε d b) : HasPad Q ι S ε d b 0 :=
  let ⟨pad, secure, silent⟩ := h
  ⟨pad, secure, by rw [silent]; exact NoiseLevel.zero⟩

/-- There is one symbol for each binary digit and each list, and its vectors are the entries of the list, multiplied by
the power of two of that digit. -/
theorem HasNoiselessPad.of_digits
    (h : BitsLookUniform S ε (system (law fun key : Λ → Str b => (selection key, (0 : ι → F2)))))
    (hd : J * Fintype.card Λ ≤ d) : HasNoiselessPad (2 ^ J) ι S (J * ε) d b := by
  obtain ⟨slot, inj⟩ : Nonempty (Fin J × Λ ↪ Fin d) := Function.Embedding.nonempty_of_card_le (by simpa using hd)
  let family (H : Matrix ι (Λ × Str b) (ZMod (2 ^ J))) (l : Fin d) (v : Str b) (i : ι) :=
    ∑ s with slot s = l, 2 ^ s.1.val * H i (s.2, v)
  have affine : Affine family := fun x y z => by
    ext
    simp only [family, Matrix.sub_apply, Matrix.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
      Pi.sub_apply, Pi.add_apply]
  have lifted (key : Λ → Str b) : (lift (selection key) : _ → ZMod (2 ^ J)) = selection key := by
    ext c
    simp only [lift, selection]
    split_ifs
    exacts [Nat.cast_one, Nat.cast_zero]
  have keys : (law fun (key : Fin d → Str b) (p : Fin J) l => key (slot (p, l))) = unif _ :=
    (law_comp (law_restrict inj) Function.curry).trans (law_bijective (Equiv.curry _ _ _).bijective)
  refine ⟨⟨law family, 0⟩, ((system_digits h J).map (fun p => (family p.1, p.2))
    ((affine.comp Affine.id.fst).prodMk Affine.id.snd)).congr ?_ (law_pair family fun z => z), rfl⟩
  simp only [sum_range, ← unif_map, Law.map_map]
  rw [← pi_map_sum, ← unif_pi, ← keys]
  ext φ
  simp only [system, Law.ex_map, Law.ex_bind, ex_law, ex_zero_law]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun H => Law.ex_congr _ fun key => congrArg φ (Prod.ext rfl (funext fun i => ?_))
  calc _ = ∑ s : Fin J × Λ, 2 ^ s.1.val * H i (s.2, key (slot s)) := by
        simp [Prod.fst_sum, Prod.snd_sum, lifted, lift, mulVec, dotProduct_sum, dotProduct_selection,
          Fintype.sum_prod_type, mul_sum]
    _ = _ := by
      simp only [add_zero, Finset.sum_apply, family, sum_filter]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true]

/-- **Lemma 18.4 (a).** Subset sum modulo 2 with `w` lists gives a pad modulo `2 ^ J` with `J w` symbols. -/
theorem HasNoiselessPad.of_subsetSum {r : ℕ} (h : subsetSum (Str r) (Fin w) (Str b) ≋[T, ε] unif _)
    (hT : S + r * (w * 2 ^ b + 1) * (S + 4) ≤ T) (hd : J * w ≤ d) :
    HasNoiselessPad (2 ^ J) (Fin r) S (J * ε) d b := by
  have bits : len (Matrix (Fin r) (Fin w × Str b) F2 × Str r) = r * (w * 2 ^ b + 1) := by
    simp only [len_prod, len_matrix, len_fun, len_F2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      mul_one, mul_add]
  have plain := (system_of_subsetSum h).indist
    ((HasCirc.add (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))).mono
      (by have := bits.trans_le (Nat.le_mul_of_pos_right _ (show 0 < S + 4 by omega))
          simpa only [zero_add] using this.trans ((Nat.le_add_left _ _).trans hT)))
  exact .of_digits (.of_indist plain (by rwa [bits])) (by rwa [Fintype.card_fin])

/-- A pad without noise can stand in for the secret of a system. -/
theorem Pad.Secure.stretch {Q : ℕ} [NeZero Q] {pad : Pad Q (Fin k) d b} (h : pad.Secure S ε) (silent : pad.noise = 0)
    {noise : Law (ι → ZMod Q)} (hard : system ((unif (Fin k → ZMod Q)).prod noise) ≋[S, δ] unif _) :
    Pad.Secure ⟨pad.family.bind fun P => law fun (A : Matrix ι (Fin k) (ZMod Q)) l v => A *ᵥ P l v, noise⟩ S
      (ε + δ) := by
  have secret := AffIndist.reduce h ((unif (Matrix ι (Fin k) (ZMod Q))).prod noise)
    (fun c p => (fun l v => c.1 *ᵥ p.1 l v, c.1 *ᵥ p.2 + c.2)) fun c =>
    (Affine.pi fun l => .pi fun v =>
      ((Affine.apply v).comp ((Affine.apply l).comp Affine.id.fst)).const_mulVec _).prodMk
      ((Affine.id.snd.const_mulVec _).add (.const _))
  have rest := AffIndist.bind pad.family fun P => hard.map (fun p => (fun l v => p.1 *ᵥ P l v, p.2))
    ((Affine.pi fun _ => .pi fun _ => Affine.id.fst.mulVec _).prodMk Affine.id.snd)
  refine (secret.congr ?_ ?_).trans (rest.congr rfl ?_) <;> ext φ <;>
    simp only [system, silent, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, ex_zero_law, ex_unif_pair, add_zero,
      mulVec_sum] <;> refine Law.ex_congr _ fun P => ?_
  · exact Law.ex_comm _ _ _
  · exact Law.ex_congr _ fun g => Law.ex_comm _ _ _

/-- **Lemma 18.4 (b).** LPN stretches a pad without noise to any number of rows, at the price of a rare noise. -/
theorem HasNoiselessPad.hasRarePads (h : HasNoiselessPad (2 ^ J) (Fin k) S ε d b) {m : ℕ} {η : ℝ}
    (lpn : HardLPN S δ k m η) (η0 : 0 ≤ η) (η1 : η ≤ 1) :
    HasRarePads (2 ^ J) S (ε + J * δ) m d b (J * η) := fun rows _ few => by
  obtain ⟨pad, secure, silent⟩ := h
  refine ⟨_, secure.stretch silent (lpn.digits few J), fun i => ?_⟩
  have digit (p : Fin J) : (((bernoulliBits rows η).iid (Fin J)).pr fun e => e p i ≠ 0) ≤ η :=
    ((Law.pr_pi_apply (fun _ => bernoulliBits rows η) p fun e : rows → F2 => e i ≠ 0).trans
      (Law.pr_pi_apply (fun _ => bernoulliBit η) i fun x : F2 => x ≠ 0)).trans_le (pr_bernoulliBit_ne_zero η0 η1).le
  have any := Law.pr_exists_le_card_mul_const _ digit
  rw [Fintype.card_fin] at any
  refine le_trans (((bernoulliBits rows η).iid (Fin J)).pr_mono fun e he => ?_) any
  by_contra! zero
  exact he (by simp [digitSum, lift, zero])

end LpnToLwe
