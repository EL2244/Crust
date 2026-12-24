import WeightedVote.Examples
import WeightedVote.Levels
import WeightedVote.Tree.Heights
import WeightedVote.Tree.OneTree

/-!
# Security of the full function

An XOR of independent functions is as secure as the best of them, and for each attacker one of the trees has the right
height.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Filter Function Shared

/-- An XOR of functions with independent keys is as secure as any one of them. The reduction computes the others itself. -/
theorem prf_sum {J X : Type} [Fintype J] [Bits X] [Finite X] {K : J → Type} [∀ j, Finite (K j)] [∀ j, Nonempty (K j)]
    {F : ∀ j, K j → X → F2} {a : J} {S T c : ℕ} {ε : ℝ} (secure : PRF (F a) T ε) (circ : ∀ j key, HasCirc (F j key) c)
    (size : S * (Fintype.card J * (c + 1) + 2 + 1) ≤ T) : PRF (fun (key : ∀ j, K j) x => ∑ j, F j (key j) x) S ε := by
  classical
  rw [PRF, (isPart_update a).law_eq, ← (unif (∀ j, K j)).bind_const (unif (X → F2))]
  refine .bind _ fun key => ?_
  let others (x : X) : F2 := ∑ j ∈ Finset.univ.erase a, F j (key j) x
  have small : HasCirc others (Fintype.card J * (c + 1)) :=
    (HasCirc.sum _ fun j _ => circ j (key j)).mono (by rw [len_F2]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  have add : HasOracleCirc (fun O : X → F2 => O + others) (Fintype.card J * (c + 1) + 2) :=
    (HasOracleCirc.query.share (HasCirc.op (· + ·) (IsProj.id.snd.hasCirc (s := 0))
      (small.comp_proj IsProj.id.fst)).hasOracleCirc).mono (by rw [len_F2]; omega)
  have shifted := OracleIndist.map secure add size
  rw [unif_map, law_add_right, law_map] at shifted
  rwa [law_congr (Y := fun k => F a k + others)]
  refine fun k => funext fun x => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), update_self]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])

variable {k : ℕ → ℕ} {f : ∀ N, Str (k N) → Str N → F2}

/-- The full function is secure against attackers for which one of its trees has the right height. -/
theorem prf_forest_of_rightHeight {a N S h : ℕ}
    (poly : ∀ M ≥ 2, k M + M ≤ M ^ (a + 1) ∧ HasCirc (uncurry (f M)) (M ^ (a + 1)))
    (pos : 0 < S) (right : RightHeight (fun M T ε => ∀ q ≤ T, Pseudorandom ((law (f M)).bind (examples q)) T ε)
      ((a + 1) * 13 * 4) (indexLength N) S h) : PRF (forest f N) S (1 / S) := by
  -- One bound `B` serves for the attacker and for the parts of all the trees.
  obtain ⟨B, hB⟩ : ∃ B, B = (S * 2 ^ indexLength N) ^ (a + 1) := ⟨_, rfl⟩
  have base : S * 2 ^ indexLength N ≤ B := hB ▸ Nat.le_self_pow a.succ_ne_zero _
  have hS : S ≤ B := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans base
  have rows : 2 ^ indexLength N ≤ B := (Nat.le_mul_of_pos_left _ pos).trans base
  have two : 2 ≤ B := (Nat.le_self_pow (Nat.succ_ne_zero _) 2).trans rows
  have hN : N ≤ B := (le_two_pow_indexLength N).trans rows
  have trees : (indexLength N).sqrt ≤ B := (Nat.sqrt_le_self _).trans (Nat.lt_two_pow_self.le.trans rows)
  have low (j : Heights N) : j.val + 1 ≤ indexLength N := le_trans j.2 (Nat.sqrt_le_self _)
  have node (j : Heights N) : k (dimension N (j + 1)) + dimension N (j + 1) ≤ B ∧
      HasCirc (uncurry (f (dimension N (j + 1)))) B := by
    have le : dimension N (j + 1) ^ (a + 1) ≤ B := hB ▸ Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)).trans (Nat.le_mul_of_pos_left _ pos)) _
    exact (poly _ (Nat.le_self_pow (Nat.div_pos (low j) (Nat.succ_pos _)).ne' 2)).imp (·.trans le) (·.mono le)
  -- The tree of the right height is secure, even against an attacker that also computes the other trees.
  obtain ⟨j, rfl⟩ : ∃ j : Heights N, h = j + 1 := by
    have := right.pos
    have := Nat.le_sqrt.2 right.occurs
    exact ⟨⟨h - 1, by omega⟩, by simp only; omega⟩
  have grow : B ≤ B ^ 13 := Nat.le_self_pow (by omega) B
  have mono : Monotonic fun M T ε => ∀ q ≤ T, Pseudorandom ((law (f M)).bind (examples q)) T ε := by monotonic
  have best := prf_oneTree (N := N) (l := indexLength N) (h := j + 1) (f := f (dimension N (j + 1))) (S := B ^ 13) rfl
    (by rw [hB, ← pow_mul, ← pow_mul, ← mul_assoc]; exact right.tall)
    (mono.of_le right.secure (by positivity) (Nat.pow_le_pow_right (by positivity) (by omega)))
    ((node j).2.mono grow) (two.trans grow) (hN.trans grow) ((node j).1.trans grow) (Nat.succ_pos _)
  refine (prf_sum (F := fun j : Heights N => oneTree (l := indexLength N) (h := j + 1) (f (dimension N (j + 1))))
    (a := j) (S := S) best (fun j key => hasCirc_oneTree key (node j).2 two hN rows
      ((Nat.pow_le_pow_right two_pos (low j)).trans rows) (node j).1) ?_).mono le_rfl
    (one_div_natCast_le pos (hS.trans grow))
  rw [Fintype.card_fin]
  monomial_bound two

/-- **The trees turn a weak PRF into a full one**, with polynomial or quasi-polynomial security. -/
theorem isPRF_forest (hk : PolyBounded k) (circ : ∃ c, ∀ N ≥ 2, HasCirc (uncurry (f N)) (N ^ c)) :
    ∀ L ∈ [Polynomially, QuasiPolynomially], IsWeakPRF L f → IsPRF L (forest f) := by
  obtain ⟨a, poly⟩ : ∃ a, ∀ M ≥ 2, k M + M ≤ M ^ (a + 1) ∧ HasCirc (uncurry (f M)) (M ^ (a + 1)) := by
    obtain ⟨b, hb⟩ := hk.add .id
    obtain ⟨c, hc⟩ := circ
    refine ⟨b + c, fun M two => ⟨(hb M).trans ?_, (hc M two).mono (Nat.pow_le_pow_right (by omega) (by omega))⟩⟩
    exact (add_le_pow_succ two le_rfl (le_pow_of_le_two_pow two Nat.lt_two_pow_self.le) le_rfl).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  intro L mem weak
  obtain rfl | rfl : L = Polynomially ∨ L = QuasiPolynomially := by simpa using mem
  · intro d
    filter_upwards [rightHeight_polynomially (isWeakPRF_iff.1 weak) (by monotonic) ((a + 1) * 13 * 4) d,
      eventually_gt_atTop 0] with N ⟨h, right⟩ pos
    exact prf_forest_of_rightHeight poly (Nat.pow_pos pos) right
  · intro d
    filter_upwards [rightHeight_quasiPolynomially (isWeakPRF_iff.1 weak) (by monotonic) ((a + 1) * 13 * 4) d]
      with N ⟨h, right⟩
    exact prf_forest_of_rightHeight poly (Nat.two_pow_pos _) right

end WeightedVote
