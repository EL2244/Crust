import DecodingToLWE.BinaryProblems.Decision
import Shared.Probability.Birthday

/-! # From decoding to sparse subset sum modulo 2 (Proposition 8.2 (b))

Divide the positions of the code into `w` sets. With noticeable probability no set contains two errors, so decoding stays hard
when the errors are conditioned on this event. By Lemma 7.3 the syndrome is then pseudorandom, and by Lemma 7.2 the sets become
the lists of a sparse subset sum. -/

noncomputable section
namespace DecodingToLWE
open Classical Function
local prefix:max "#" => Fintype.card
variable {N : Type} [Fintype N] {t w b K : ℕ}

/-! ## The errors fall into different sets -/

/-- The probability that `t` independent uniform elements of a set of size `w` are distinct. -/
def apart (w t : ℕ) : ℝ := w.descFactorial t / w ^ t

theorem apart_eq_pr (w : ℕ) [NeZero w] (T : Type) [Fintype T] : apart w #T = (unif (T → Fin w)).pr Injective := by
  rw [pr_unif_injective, Fintype.card_fin, apart]

theorem apart_pos (le : t ≤ w) : 0 < apart w t :=
  have pos := Nat.descFactorial_pos.2 le
  div_pos (Nat.cast_pos.2 pos) (by exact_mod_cast pos.trans_le (Nat.descFactorial_le_pow w t))

/-- The birthday bound. -/
theorem half_le_apart [NeZero w] (many : 2 * t ^ 2 ≤ w) : 2⁻¹ ≤ apart w t := by
  have collision := pr_not_injective (ι := Fin t) (α := Fin w)
  rw [pr_not, ← apart_eq_pr, Fintype.card_fin, Fintype.card_fin] at collision
  have rare : (t : ℝ) ^ 2 / w ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos w)) two_pos, one_mul, mul_comm]; exact_mod_cast many
  linarith

/-- No set contains two errors, when `σ` divides the positions into `w` sets of size `b`. -/
def OnePerList (σ : N ≃ Fin w × Fin b) (e : N → ℤ) : Prop := ∀ j k, e j = 1 → e k = 1 → (σ j).1 = (σ k).1 → j = k

/-- This is at least as likely for `t` distinct positions as for `t` independent ones. -/
theorem apart_le_pr (σ : N ≃ Fin w × Fin b) (ht : t ≤ w) (pos : 0 < b) : apart w t ≤ (ones N t).pr (OnePerList σ) := by
  rcases w.eq_zero_or_pos with rfl | sets
  · rw [Law.pr_eq_one (E := OnePerList σ) _ fun _ j => (σ j).1.elim0, Nat.le_zero.1 ht]; simp [apart]
  have : NeZero w := ⟨sets.ne'⟩
  have : NeZero b := ⟨pos.ne'⟩
  have : Nonempty N := ⟨σ.symm (0, 0)⟩
  have size : #N = w * b := by simpa using Fintype.card_congr σ
  obtain ⟨v, hv⟩ := exists_hasOnes (M := N) (size ▸ ht.trans (Nat.le_mul_of_pos_right w pos))
  obtain ⟨T, _, x, rfl, distinct, errors⟩ :
      ∃ (T : Type) (_ : Fintype T) (x : T → N), #T = t ∧ Injective x ∧ ∀ j, v j = 1 → ∃ i, x i = j :=
    ⟨{j // v j ≠ 0}, inferInstance, Subtype.val, (Fintype.card_subtype _).trans hv.2, Subtype.val_injective,
      fun j one => ⟨⟨j, by omega⟩, rfl⟩⟩
  let Apart (y : T → N) := Injective fun i => (σ (y i)).1
  let split : (T → N) ≃ (T → Fin w) × (T → Fin b) := (Equiv.piCongrRight fun _ => σ).trans (.arrowProdEquivProdArrow ..)
  calc apart w #T = (unif (T → N)).pr Apart :=
      (apart_eq_pr w T).trans (pr_unif_comp (law_fst_of_bijective split.bijective) _).symm
    _ = (unif (T → N)).pr Injective * ((unif (T → N)).cond Injective).pr Apart := by
      rw [Law.pr_mul_pr_cond]
      exact pr_congr fun y => ⟨fun h => ⟨h.of_comp (f := fun j => (σ j).1), h⟩, And.right⟩
    _ ≤ ((unif (T → N)).cond Injective).pr Apart := mul_le_of_le_one_left (pr_nonneg _ _) (pr_le_one _ _)
    _ = (unif (Equiv.Perm N)).pr fun π => Apart fun i => π⁻¹ (x i) := by
      rw [← law_perm_comp distinct, pr_law]
      exact (pr_unif_comp law_inv fun π : Equiv.Perm N => Apart fun i => π (x i)).symm
    _ ≤ (unif (Equiv.Perm N)).pr fun π => OnePerList σ fun j => v (π j) := pr_mono fun π h j k hj hk same => by
      obtain ⟨i, hi⟩ := errors _ hj
      obtain ⟨l, hl⟩ := errors _ hk
      exact π.injective (hi.symm.trans ((congrArg x (@h i l (by simpa [hi, hl] using same))).trans hl))
    _ = _ := hv.ex fun e => if OnePerList σ e then 1 else 0

/-! ## The reduction -/

/-- If decoding is hard, then so is sparse subset sum modulo 2, with at least `w` lists that are longer than the `w` sets of
positions. -/
theorem Decoding.lists [Subroutines] {r w' b' : ℕ} [NeZero b']
    (h : ProgramHard (searchSyndrome (Fin r) (exactWeight (ZMod 2) (Fin (w * b)) t)).adv (K ^ 2000)) (two : 2 ≤ K) (hr : r ≤ K)
    (hN : w * b ≤ K) (hw : w' ≤ K) (hb : b' ≤ K) (ht : t ≤ w) (more : w ≤ w') (pos : 0 < b) (long : b < b')
    (likely : (K : ℝ)⁻¹ ≤ apart w t) : ProgramHard (subsetSumIn (Fin r → ZMod 2) (Fin w') (ZMod b')).adv K := by
  have σ : Fin (w * b) ≃ Fin w × Fin b := finProdFinEquiv.symm
  have chance := apart_le_pr σ ht pos
  have fits : t ≤ #(Fin (w * b)) := by simpa using ht.trans (Nat.le_mul_of_pos_right w pos)
  have good : Always ((ones _ t).cond (OnePerList σ)) fun e => HasOnes t e ∧ OnePerList σ e := always_iff.2 fun e possible =>
    ((Law.mem_support_cond ((apart_pos ht).trans_le chance)).1 possible).imp_left (always_iff.1 (always_hasOnes fits) e)
  have syndrome := Decoding.pseudorandom (K := K ^ 20) (h.mono (by positivity) (by poly)) (by poly) (by poly) (by poly)
    (OnePerList σ) ((inv_le_inv_nat (by omega) (by poly)).trans (likely.trans chance))
  -- Each set becomes a list, whose position `place none` stays free.
  obtain ⟨place⟩ := Embedding.nonempty_of_card_le (α := Option (Fin b)) (β := ZMod b') (by simpa using long)
  exact syndrome.tight (make_regular _ _ _ _ (Fin w') (ZMod b') (AddMonoidHom.id _)
    (fun j => ((σ j).1.castLE more, place (some (σ j).2))) _ (K ^ 2) surjective_id
    (((Fin.castLE_injective more).prodMap (place.injective.comp (Option.some_injective _))).comp σ.injective)
    (Fn.id.le (Nat.zero_le _)) (Gates.addsVec _ 2 (by poly) (by poly)) (Gates.adds _ (by poly) (by poly))
    (fun e possible => ⟨(good e possible).1.1,
      fun j k hj hk same => (good e possible).2 j k hj hk (Fin.castLE_injective more same)⟩)
    fun _ => .inl ⟨place none, fun ⟨_, taken⟩ => Option.some_ne_none _ (place.injective (congrArg Prod.snd taken))⟩)
    (by omega) (by poly)

/-- **Proposition 8.2 (b).** If decoding `t` errors is hard, then so is sparse subset sum modulo 2 with `u` rows and 2 t² lists of
length `u`. We need 8 t³ ≤ u, which is a slightly smaller range than the paper's. -/
theorem lists_of_decoding [Subroutines] {u : ℕ} [NeZero b] (h : ProgramHard (decoding u t).adv (K ^ 10001)) (errors : 1 < t)
    (few : 8 * t ^ 3 ≤ u) (many : 2 * t ^ 2 ≤ w) (long : u ≤ b) (size : w * b ≤ K) :
    ProgramHard (subsetSumIn (Fin u → ZMod 2) (Fin w) (ZMod b)).adv K := by
  have t₁ : t ≤ t ^ 2 := Nat.le_self_pow two_ne_zero t
  have t₂ : 2 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left errors 2
  have t₃ : t ^ 2 ≤ t ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hw : w ≤ K := (Nat.le_mul_of_pos_right w (by omega)).trans size
  have hb : 2 * b ≤ K := (Nat.mul_le_mul_right b (by omega)).trans size
  have two : 2 ≤ K := by omega
  have hu : u ≤ K := by omega
  have : NeZero (2 * t ^ 2) := ⟨by omega⟩
  -- Keep 2 t² sets of `b₀` positions each, and delete the remainder.
  have division := Nat.div_add_mod (2 * u) (2 * t ^ 2)
  have remainder := Nat.mod_lt (2 * u) (show 0 < 2 * t ^ 2 by omega)
  generalize 2 * u / (2 * t ^ 2) = b₀ at division
  have short := Nat.mul_le_mul_right b₀ (show 8 ≤ 2 * t ^ 2 by omega)
  have shortened := Decoding.shorten (K := K ^ 2000) (j := 1) (n := 2 * t ^ 2 * b₀) (h.mono (by positivity) (by poly)) (by poly)
    (by poly) (by poly) (by omega) (by omega) <|
      (Nat.mul_le_mul_left _ (show _ ≤ 2 * t ^ 2 by omega)).trans ((le_of_eq (by ring)).trans (few.trans (by omega)))
  exact Decoding.lists shortened two hu (by omega) hw (by omega) (by omega) many
    (Nat.pos_of_ne_zero fun zero => by rw [zero] at division; omega) (by omega)
    ((inv_anti₀ two_pos (by exact_mod_cast two)).trans (half_le_apart le_rfl))

end DecodingToLWE
