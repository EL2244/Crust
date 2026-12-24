import Vrf.Qrom.Statement.Levels
import Vrf.Qrom.Proof.Normal.Wrappers
import Vrf.Qrom.Proof.Normal.Relays
/-! # The normal form and requests in superposition in plain numbers -/
noncomputable section
namespace Vrf.Qrom.Normal.Levels
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Code)
open Common hiding right map_bind
set_option exponentiation.threshold 400
theorem root {W W' ε c : ℝ} (h : W ≤ W') (e : 0 ≤ ε) (c0 : 0 ≤ c) (u : W' * ε ≤ c ^ 2) : √(W * ε) ≤ c :=
  Real.sqrt_le_iff.2 ⟨c0, (mul_le_mul_of_nonneg_right h e).trans u⟩
theorem root_pow {W : ℝ} {b w l : ℕ} (e : w + 2 * l ≤ b) (h : W ≤ 2 ^ w) : √(W * (1 / 2 ^ b)) ≤ 1 / 2 ^ l :=
  root h (by positivity) (by positivity) (by
    rw [mul_one_div, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega))
theorem outer : Outer := fun Q J Y En R S cell name μ M η k E A j q d h b w' l e st t sp w => by
  have r := root_pow e w
  refine ⟨fun c => ?_, fun c n o => ?_⟩
  · have := (outerHash.1 _ _ _ _ _ S cell name μ M η k st).2 E _ A j q d h t (by positivity) sp c
    linarith
  · have := (inSuperposition.1 _ _ _ _ _ S cell name μ M η k E _ A j q d h st n t (by positivity) sp c).2.1 o
    linarith
theorem predicted : Predicted := fun Q J Y En R S W cell name μ E t => by
  refine ⟨fun m A q d h sh => ⟨fun c e x => ?_, fun c l a => ?_⟩, fun A => ?_⟩
  · have lg : Real.log d ≤ 45 := by
      rw [e]; push_cast; rw [show (18446744073709551616 : ℝ) = 2 ^ 64 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    refine ((Normal.predicted.1 _ _ _ _ _ S W cell name μ E t m A q d h sh c).2.1 64 x (lg.trans (by norm_num))).trans ?_
    rw [add_comm]; gcongr; linarith
  · obtain ⟨u, v, -⟩ := Normal.predicted.2.1 _ _ _ _ _ S W cell name μ E t m A q d h sh c
    have l : (q + h : ℝ) ≤ 2 ^ 40 := by exact_mod_cast l
    have key {c x y : ℝ} (c0 : 0 ≤ c) (cx : c ≤ x) (y0 : 0 ≤ y) (xy : x * (1 / 2 ^ 172) ≤ y ^ 2) {z : ℝ} (hz : z ≤ 1 / 2 ^ 172) : √(c * z) ≤ y :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hz c0)).trans (root cx (by positivity) y0 xy)
    refine ⟨fun l' => u.trans ?_, fun l' => v.trans ?_⟩
    · have l' : (d + h : ℝ) ≤ 2 ^ 40 := by exact_mod_cast l'
      have := key (by positivity) (mul_le_mul l l' (by positivity) (by positivity)) (y := 1 / 2 ^ 46) (by positivity) (by norm_num) a
      linarith
    · have l' : (4 * d + 1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : 4 * d + 1 ≤ 5)
      have := key (by positivity) (mul_le_mul l' l (by positivity) (by positivity)) (y := 1 / 2 ^ 64) (by positivity) (by norm_num) a
      linarith
  · exact ((classical.1 _ _ _ _ _ S W cell name μ E t).2.1 A).trans (add_comm ..).le
theorem games : Games := fun Q Y R S n asked plain defined μ E => by
  intro T W δ same t g
  refine ⟨fun m A q d h => ?_, fun A => ?_⟩
  · intro L sh c
    rw [← (Normal.predicted.2.2.2.1 Q R S n asked plain defined).1 E _ t g, add_comm]
    exact (Normal.predicted.2.1 _ _ _ _ _ T W id named μ E t m A q d h sh c).1
  · rw [← (classical.2 Q R T W E _ _ t rfl fun u k c s => g u ..).1, add_comm]
    exact (classical.1 _ _ _ _ _ T W id named μ E t).1 A
theorem inner : Inner := fun Q X R S _ _ _ n r E t => by
  refine ⟨fun q d h cU hr ht dq => ?_, fun plain corrupt asked B hn hr => ?_⟩
  · have T : (q + h + 1 : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ht
    have hr' : (2 : ℝ) ^ 140 ≤ r := by exact_mod_cast hr
    have U : (Fintype.card S.In : ℝ) = 2 ^ 256 := by exact_mod_cast cU
    have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
    have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
    have dq : (d : ℝ) ≤ q := by exact_mod_cast dq
    have sq {c x : ℝ} (c0 : 0 ≤ c) (x0 : 0 ≤ x) (hx : x ≤ 2 ^ 64) : c * x ^ 2 / r ≤ c * (2 ^ 64) ^ 2 / 2 ^ 140 := by gcongr
    refine ⟨fun fake A p c => ?_, fun plain corrupt asked b m => ?_⟩
    · have := (innerHash.1 Q X R S n r E fake A q d h t p c (by omega)).1
      have a := sq (c := 24) (x := ((q + h : ℕ) : ℝ)) (by norm_num) (by positivity) (by push_cast; linarith)
      have b : Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card S.In) ≤ 4 ^ 2 * (2 * 2 ^ 64) ^ 3 / (3 * 2 ^ 256) := by
        rw [U]; gcongr
        exacts [Real.pi_le_four, by linarith]
      intro t'
      norm_num at a b this ⊢
      linarith
    · intro W W' A p c t'
      have := (innerHash.2.1 Q X R S n r plain corrupt asked b E m q d h A t p c (by omega)).1
      have a := sq (c := 12) (x := ((q + h + 1 : ℕ) : ℝ)) (by norm_num) (by positivity) (by push_cast; linarith)
      have s : √(2 * (d + h) * (q + h) : ℝ) ≤ 2 * 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]⟩
      have b : Quantum.collisionBound (q + h) (d + h) (h + 1) (1 / Fintype.card S.In) ≤
          (2 * (2 * 2 ^ 64) + 2 ^ 64) ^ 2 * ((2 ^ 64 + 2 ^ 64) * (1 / 2 ^ 256)) := by
        rw [U, Quantum.collisionBound]; gcongr <;> linarith
      refine this.trans ?_
      have : (12 : ℝ) * (2 ^ 64) ^ 2 / 2 ^ 140 + (2 * (2 * 2 ^ 64) + 2 ^ 64) ^ 2 * ((2 ^ 64 + 2 ^ 64) * (1 / 2 ^ 256)) ≤ 1 / 2 ^ 8 := by norm_num
      linarith
  · refine (innerHash.2.2.1.1 Q R S n r plain corrupt asked E B t).trans (le_of_eq (congrArg (· * _) ?_))
    rw [hn, hr]; norm_num
theorem bias : Bias := fun Q J Y N R S E μ j q d h t => by
  refine ⟨fun T m χ e w => ?_, fun target A e c w => ?_⟩
  · have r : √(work (j * q) d h * (2 ^ 64 / 2 ^ 256)) ≤ 1 / 2 ^ 32 := root w (by positivity) (by positivity) (by norm_num)
    exact ⟨fun want A c => (unbiased.1 _ _ _ _ S E μ T m χ want A _ j q d h t (by positivity) e c).trans (by linarith),
      fun code input want A n c => (withDigest.2.2.2.2.1 _ _ _ _ _ S code input E μ T m χ want A _ j q d h n t (by positivity) e c).trans (by linarith)⟩
  · exact (unbiased.2.1 _ _ _ S E μ target A _ j q d h t (by positivity) e c).trans
      ((mul_le_mul_of_nonneg_right w (by positivity)).trans (by norm_num))
theorem cipher : Cipher := fun K X Seed In Y _ _ _ _ _ _ key b B μ A j q d h ne cK cX cB c w => by
  intro E
  have o {Q En P : Type} : (all : Q ⊕ Asks En Empty P → Bool) = open' := funext fun | .inl _ | .inr (.output _) | .inr (.peek _) => rfl
  have : ∀ c, Nonempty (Two (Calls K X Seed In) (Normal.cipher key b B).Reply c) := by
    rintro ((_ | _) | _ | ⟨⟨⟩⟩ | _) <;> exact inferInstanceAs (Nonempty _)
  have U : (Fintype.card X : ℝ) = 2 ^ 256 := by exact_mod_cast cX
  have cs i := (superposedCounts _ _ Y _ _ (Normal.cipher key b B) id Prod.mk μ A).1 j q d h i (o ▸ c i)
  have one (B') (u : ∀ i, Counted open' open' j q d h (B' i)) := inSuperposition.2 K X Seed In key b B B' j q d h ne (o ▸ u)
  have v := (one _ fun i => (cs i).1).2.1 cK cB w
  have v' := (one _ fun i => (cs i).2).2.1 cK cB w
  have := (outer _ _ Y _ _ (Normal.cipher key b B) id Prod.mk μ (keyless key b B) (fun _ => unif X) 2 E A j q d h 256 128 64 le_rfl (one _ fun i => (cs i).1).2.2
    (tabled_beside (classes.2.2.2.1 K X) _) (fun _ => U ▸ Witness.spread) w).2
    (fun i => Trees.counted_less (fun _ _ => rfl) (o ▸ c i)) (fun _ _ => trivial) fun _ _ => id
  rw [((terms _ _ Y _ E).1 _ (Normal.cipher key b B) Prod.mk fun _ _ _ e => congrArg Prod.snd e).2] at this
  have r : √(2 * work (j * q) d h / Fintype.card X) ≤ 1 / 2 ^ 63 := by
    rw [U, div_eq_mul_one_div]; exact root (W' := 2 * 2 ^ 128) (by linarith) (by positivity) (by positivity) (by norm_num)
  linarith
theorem split : Split := fun Q J Y En R S cell name μ P M η k k' E A j q d h b w' l e p st t sp w c => by
  obtain ⟨u, v, -⟩ := composes.1 Q R S P M η k k'
  intro B
  have := (outer _ _ _ _ _ S cell name μ (P.on M) η _ E A j q d h b w' l e ((v p).2 st) t sp w).1 c
  have := u E B t
  linarith
theorem schemes : Schemes := fun Q D Y R S U E μ j q d h t => by
  refine ⟨fun M η k b w' l e st sp w => ?_, fun H G A n e c w => ?_⟩
  · have r := root_pow e w
    refine ⟨fun A c => (outerHash.2.2.1 _ _ _ S U E μ M η k _ A j q d h st t (by positivity) sp c).2.trans (by linarith), fun H n => ?_⟩
    intro digest name code A c
    exact (withDigest.2.2.1 _ _ _ _ _ _ (S.system U) digest id name code μ M η k E _ A j q d h (withDigest.2.2.2.1 Q D R S U H n).1 st t
      (by positivity) sp c).2.trans (by linarith)
  · exact (withDigest.2.2.2.2.2.2 _ _ _ _ S.toVerifier _ E μ _ (fun _ => G) A _ j q d h
      (fun k x => ⟨Hop.noDraw_bind (n k) fun _ => by trivial, Hop.leaves_map _ fun _ => subset_rfl⟩) t (by positivity) (fun _ => e) c).trans
      ((mul_le_mul_of_nonneg_right w (by positivity)).trans (by norm_num))
theorem shot : Shot := fun Q Y R S Γ μ E G v₀ tries χ A m nd l s => by
  intro B
  refine ⟨le_trans ?_ ((oneShot.2.2.1 Q Y R S Γ μ E G v₀ tries χ _).2.1 A nd s), fun T j q d h t e c w => ?_⟩
  · rw [m, l]; norm_num
  · have r : √(work (j * q) d h * (1 / 2 ^ 256)) ≤ 1 / 2 ^ 64 := root w (by positivity) (by positivity) (by norm_num)
    refine le_trans ?_ (oneShot.2.2.2 Q Y R S Γ μ E G v₀ tries χ _ _ A T j q d h t (by positivity) e c nd s)
    rw [m, l]; norm_num at r ⊢; linarith
end Vrf.Qrom.Normal.Levels
