import LpnToLwe.LPN.Digits

/-!
# A shared instance from LPN

Lemma 9.1. The sum `z₀ + 2 z₁ + 4 z₂ + …` breaks into shares with small errors, by putting one copy of the error of
`z_p` into each of `2 ^ p` shares. With `j + 1` independent groups of shares, any `j` shares leave one group untouched.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {ι : Type} [Fintype ι] {S J j k m : ℕ} {ε η : ℝ}

/-- The randomness of one group: a uniform secret, and LPN noise for each digit. -/
def groupCoins (ι : Type) [Fintype ι] (J k : ℕ) (η : ℝ) : Law ((Fin k → ZMod (2 ^ J)) × (Fin J → ι → F2)) :=
  (unif _).prod ((bernoulliBits ι η).iid (Fin J))

/-- The `i`-th share of a group has the errors `e_p` with `i < 2 ^ p`. The first share also has the secret. -/
def groupShare (ω : (Fin k → ZMod (2 ^ J)) × (Fin J → ι → F2)) (i : Fin (2 ^ J)) :
    (Fin k → ZMod (2 ^ J)) × (ι → ZMod (2 ^ J)) :=
  (if i = 0 then ω.1 else 0, ∑ p : Fin J, if i.val < 2 ^ p.val then lift (ω.2 p) else 0)

omit [Fintype ι] in
theorem sum_groupShare (H : Matrix ι (Fin k) (ZMod (2 ^ J))) (ω) :
    ∑ i, (H *ᵥ (groupShare ω i).1 + (groupShare ω i).2) = H *ᵥ ω.1 + digitSum ω.2 := by
  rw [sum_add_distrib, ← mulVec_sum]
  simp only [groupShare, sum_ite_eq', mem_univ, ite_true]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right (Nat.pow_le_pow_right two_pos p.2.le),
    ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ J)), Nat.cast_pow, Nat.cast_ofNat]

/-- `j + 1` independent groups of shares, for one uniform matrix. -/
@[reducible] def lpnInstance (ι : Type) [Fintype ι] (J j k : ℕ) (η : ℝ) : SharedInstance (2 ^ J) ι where
  Col := Fin k
  Share := Fin (j + 1) × Fin (2 ^ J)
  law := ((groupCoins ι J k η).iid (Fin (j + 1))).bind fun ω => law fun H => (H, fun s => groupShare (ω s.1) s.2)

theorem lpnInstance_secure (h : HardLPN S ε k m η) (hι : Fintype.card ι ≤ m) (J j : ℕ) :
    (lpnInstance ι J j k η).Secure j S (J * ε) := by
  intro F few
  obtain ⟨a, -, untouched⟩ := exists_mem_notMem_of_card_lt_card (s := F.image Prod.fst) (t := univ)
    (by simpa [Nat.lt_succ_iff] using card_image_le.trans few)
  -- The other groups are advice.
  let others (ω : Fin (j + 1) → (Fin k → ZMod (2 ^ J)) × (Fin J → ι → F2)) (H : Matrix ι (Fin k) (ZMod (2 ^ J))) :=
    ∑ a' ∈ univ.erase a, (H *ᵥ (ω a').1 + digitSum (ω a').2)
  refine (AffIndist.bind ((groupCoins ι J k η).iid (Fin (j + 1))) fun ω =>
    (h.digits hι J).map fun q => (∑ s ∈ F, groupShare (ω s.1) s.2, q.1, q.2 + others ω q.1)).congr ?_ ?_
  · conv_rhs => simp only [Law.iid]; rw [← Law.pi_resample_one _ a]
    rw [show (unif (Fin k → ZMod (2 ^ J))).prod (((bernoulliBits ι η).iid (Fin J)).map digitSum) =
      (groupCoins ι J k η).map fun g => (g.1, (digitSum g.2 : ι → ZMod (2 ^ J))) from rfl]
    simp only [system, Law.bind_bind, Law.map_bind, Law.bind_map, law_map]
    refine Law.bind_congr _ fun ω => (groupCoins ι J k η).bind_congr fun g =>
      law_congr (Ω := Matrix ι (Fin k) (ZMod (2 ^ J))) fun H =>
        Prod.ext (sum_congr rfl fun s hs => ?_) (Prod.ext rfl ?_)
    · exact congrArg (groupShare · s.2) (Function.update_of_ne (fun e => untouched (mem_image.2 ⟨s, hs, e⟩)) _ _).symm
    · simp only [Fintype.sum_prod_type, sum_groupShare, ← add_sum_erase univ _ (mem_univ a), Function.update_self]
      exact congrArg _ (sum_congr rfl fun a' ha' => by rw [Function.update_of_ne (ne_of_mem_erase ha')])
  · ext φ
    simp only [Law.ex_map, Law.ex_bind, ex_law, Law.ex_prod, Law.ex_const, ex_unif_pair]
    exact Law.ex_congr _ fun ω => Law.ex_congr _ fun H =>
      ex_unif_comp (law_add_right (others ω H)) fun z => φ (_, H, z)

/-- The sum of the errors of `j` shares has independent entries, in which each noise bit counts at most `j` times. -/
theorem lpnInstance_error (h0 : 0 ≤ η) (h1 : η ≤ 1) (F : Finset (lpnInstance ι J j k η).Share) (few : #F ≤ j) :
    ∃ χ, SmallError j ((j + 1) * (J * η)) χ ∧ (lpnInstance ι J j k η).error F = χ.iid ι := by
  let count (a : Fin (j + 1)) (p : Fin J) := #(F.filter fun s => s.1 = a ∧ s.2.val < 2 ^ p.val)
  let term (a p) (b : F2) : ZMod (2 ^ J) := (count a p * b.val : ℕ)
  refine ⟨∑ a, ∑ p, (bernoulliBit η).map (term a p), ?_, ?_⟩
  · exact (SmallError.sum _ fun a _ => .sum _ fun p _ => .bernoulli h0 h1 ((card_filter_le _ _).trans few)).mono
      (by simp)
  have regroup (ω : Fin (j + 1) → (Fin k → ZMod (2 ^ J)) × (Fin J → ι → F2)) :
      ∑ s ∈ F, (groupShare (ω s.1) s.2).2 = ∑ a, ∑ p, fun r => term a p ((ω a).2 p r) := by
    simp only [← sum_fiberwise F Prod.fst, groupShare]
    refine sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun p _ => ?_)
    rw [← sum_filter, filter_filter, sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2.1]]
    ext r
    simp [term, count, lift]
  calc _ = ((groupCoins ι J k η).iid (Fin (j + 1))).map fun ω => ∑ a, ∑ p, fun r => term a p ((ω a).2 p r) := by
        ext; simp [SharedInstance.error, regroup]
    _ = ∑ a, ((bernoulliBits ι η).iid (Fin J)).map fun e => ∑ p, fun r => term a p (e p r) :=
      (pi_map_sum (fun _ => groupCoins ι J k η) (fun a g => ∑ p, fun r => term a p (g.2 p r)) univ).trans
        (sum_congr rfl fun a _ => by ext; simp [groupCoins, Law.ex_prod])
    _ = ∑ a, ∑ p, iidHom ι ((bernoulliBit η).map (term a p)) := sum_congr rfl fun a _ =>
      (pi_map_sum (fun _ => bernoulliBits ι η) (fun p e r => term a p (e r)) univ).trans
        (sum_congr rfl fun p _ => (Law.pi_map _ fun _ => term a p).symm)
    _ = _ := by simp only [← map_sum]; rfl

/-- **Lemma 9.1**, for gates of order 2. -/
theorem HardLPN.hasInstance (h : HardLPN S ε k m η) (hι : Fintype.card ι ≤ m) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hε : 0 ≤ ε)
    (hJ : J ≤ k) : HasInstance (2 ^ J) ι S ε (3 * 2 ^ J) 2 k (3 * (J * η)) ⊤ := by
  refine ⟨lpnInstance ι J 2 k η, by simp, by simp, fun F few => AffIndist.le (lpnInstance_secure h hι J 2 F few)
    (by gcongr), fun F few r => ?_, fun _ _ _ _ => le_top⟩
  obtain ⟨χ, small, eq⟩ := lpnInstance_error h0 h1 F few
  rw [eq, Law.pi_map_apply]
  exact small.mono (by norm_num)

end LpnToLwe
