import Vrf.Qrom.Witness.Keyed
/-! # Keyed calls: controls for the bound in rounds, the value at 128-bit keys, two batches and two cipher keys -/
noncomputable section
namespace Vrf.Qrom.Keyed.Witness
open Classical Common Vrf.Core
open Quantum hiding mean mean_mul mean_const mean_map mean_bind

/-- The value of `Rounds`. -/
def rounds (q d h b Q : ℕ) (ε η : ℝ) : ℝ :=
  √(8 * work q (max d b) h * ε) + √(work q (max d b) h * (η - 2 * ε)) + 2 * Q * ε
/-- It fails without any one of its three terms. -/
def RoundTerms : Prop :=
  (¬ Within fun q d h b Q ε η => √(work q (max d b) h * (η - 2 * ε)) + 2 * Q * ε) ∧
  (¬ Within fun q d h b Q ε _ => √(8 * work q (max d b) h * ε) + 2 * Q * ε) ∧
  ¬ Within fun q d h b _ ε η => √(8 * work q (max d b) h * ε) + √(work q (max d b) h * (η - 2 * ε))
/-- Tests add at most `√(W η)`, and nothing for `η ≤ 2 ε`. At `ε = 2/2^128`, with tests of a 128-bit key and `2^64` calls, the
value is `√(16 W/2^128) + 2^-62`. -/
def Values : Prop := ∀ q d h b : ℕ, let W := work q (max d b) h
  (∀ (Q : ℕ) (ε η : ℝ), 0 ≤ ε → rounds q d h b Q ε η ≤ √(8 * W * ε) + √(W * η) + 2 * Q * ε ∧
    (η ≤ 2 * ε → rounds q d h b Q ε η = √(8 * W * ε) + 2 * Q * ε)) ∧
  rounds q d h b (2 ^ 64) (2 / 2 ^ 128) (1 / 2 ^ 128) = √(16 * W / 2 ^ 128) + 1 / 2 ^ 62
/-- One call `P(s) + s` on `2^128` blocks and three queries in one layer meet the premises, under a value below `2^-60`. -/
def Large : Prop := Case 3 1 0 1 1 (1 / 2 ^ 128) 0 (3 / 2 ^ 128) (3 / 2 ^ 256) ∅ ∧ rounds 3 1 0 1 1 (1 / 2 ^ 128) 0 < 1 / 2 ^ 60
/-- The two calls of `Outputs` in two batches: the log holds each call once. -/
def Batches : Prop := Case 0 0 0 2 2 (2 / 1024) 0 0 (1 / 1024) ∅
/-- The calls `P_k(s) + s` under two cipher keys share no load and no input. Under one key they do. -/
def Keys : Prop := ∀ (k k' : Bool) (s y y' : ZMod 1024),
  Bad (M := fun _ : Bool => ZMod 1024) (unif _) 2 (1 / 1024) s [⟨{ key := k, z := id, lam := id }, y⟩, ⟨{ key := k', z := id, lam := id }, y'⟩] ↔ k = k'
/-- The claims have these values, and each bound for played programs holds for attackers, so the controls cover `InGames`. -/
def Covers : Prop := (Rounds ↔ Within rounds) ∧ (InGames ↔ Played split ∧ Played rounds) ∧ ∀ bound, Played bound → Within bound
def Pinned : Prop := Covers ∧ RoundTerms ∧ Values ∧ Large ∧ Batches ∧ Keys

theorem batches : Batches := by
  let c : Fin 1 → Req (Blocks 1023) (Z 1023) := ![req id id]
  let c' : Fin 1 → Req (Blocks 1023) (Z 1023) := ![req (· + 1) id]
  let t : Tree bare (C 1023) (Rp 1023) Prop := .ask (.keyed 1 c) fun y => .ask (.keyed 1 c') fun y' => .ret (y' 0 = y 0)
  have n (s : Z 1023) : s ≠ s + 1 := fun e => cast_ne (m := 1023) (a := 0) (b := 1) (by omega) (by omega) (by omega) (by simpa [eq_comm] using e)
  have val (b P s ψ) (φ : (Prop × Log (Blocks 1023) (Z 1023) × Unit) → ENNReal) :
      mean (lawWith (host₀ (noTest 1023) b P s) (t.shadow ψ) ([], ())) φ =
      mean (if b then .pure fun i => (c i).turn s (P _ ((c i).z s)) + (c i).lam s else unif (∀ i, Blocks 1023 (c i).key)) fun y =>
        mean (if b then .pure fun i => (c' i).turn s (P _ ((c' i).z s)) + (c' i).lam s else unif (∀ i, Blocks 1023 (c' i).key)) fun y' =>
          φ (y' 0 = y 0, Log.push [] ![req id id, req (· + 1) id] ![y 0, y' 0], ()) :=
    (Common.mean_bind _ _ _).trans ((Common.mean_map _ _ _).trans (congrArg _ (funext fun y =>
      (Common.mean_bind _ _ _).trans ((Common.mean_map _ _ _).trans (congrArg _ (funext fun y' => mean_pure _ _))))))
  refine ⟨Unit, Z 1023, Empty, Empty, Prop, Blocks 1023, none₀, none₀, inferInstance, inferInstance, inferInstance, unif _, noTest _,
    Env.closed, fun _ => false, ⟨bare, fun _ => 1, fun _ => t⟩, fun r => r.1, Lifting.tabled_fixed _ _, by norm_num, nofun,
    ⟨mass_bare, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ u => absurd (u.2 0).1 (show ¬ 1 ≤ 0 by decide), ?_, ?_, ?_⟩ <;> rw [chance_closed] <;> simp only [Attacker.shadow, val]
  · simp only [if_true, mean_pure]
    have (s) (P : Fam (Blocks 1023)) : ind (P () (s + 1) + s = P () s + s) = 0 := ind_neg fun e => n s (by simpa [eq_comm] using e)
    exact (congrArg ENNReal.toReal (mean_congr _ (g' := fun _ => 0) fun s _ =>
      (mean_congr _ fun P _ => this s P).trans (mean_const _ _))).trans (by simp)
  · have (i j) (y : Z 1023) := @hit1 1023 i j True y
    simp only [true_and, ind_true, one_mul] at this
    simp only [Bool.false_eq_true, if_false, this, mean_const, inv_real, size]
  · have z (s : Z 1023) (y) : ind (∃ i ∉ (∅ : Set (Fin 4)), part (unif (Z 1023)) 2 (2 / 1024) s (Log.push [] ![req id id, req (· + 1) id] y) i) = 0 :=
      ind_neg fun ⟨i, _, u⟩ => loads2 (add_left_injective 1) 2 s y i (fun _ => le_rfl) (fun _ => n s) (by rwa [size])
    exact (congrArg ENNReal.toReal (mean_congr _ (g' := fun _ => 0) fun s _ => (mean_congr _ (g' := fun _ => 0) fun P _ =>
      (mean_congr _ (g' := fun _ => 0) fun y _ => (mean_congr _ fun y' _ => z s _).trans (mean_const _ _)).trans
        (mean_const _ _)).trans (mean_const _ _))).trans (by simp)
theorem keys : Keys := fun k k' s y y' => by
  refine ⟨fun u => by_contra fun ne => ?_, fun e => .inr (.inr (.inr (by simp [e])))⟩
  have one (j : Bool) {f : ZMod 1024 → ZMod 1024} (hf : f.Injective) (a : Σ _ : Bool, ZMod 1024) :
      ((unif (ZMod 1024)).map (fun s => (⟨j, f s⟩ : Σ _ : Bool, ZMod 1024)) a).toReal ≤ if j = a.1 then 1 / 1024 else 0 := by
    rw [← mean_ind_eq, mean_map]
    split_ifs with w
    · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_unif_set {s | (⟨j, f s⟩ : Σ _ : Bool, ZMod 1024) = a} 1 ?_).trans (le_of_eq ?_))
      · exact Set.encard_le_one_iff.2 fun s s' e e' => hf (eq_of_heq (Sigma.mk.inj (e.trans e'.symm)).2)
      · rw [ZMod.card, ENNReal.ofReal_div_of_pos (by positivity)]; simp
    · simp only [fun s => ind_neg (show ¬ (⟨j, f s⟩ : Σ _ : Bool, ZMod 1024) = a from fun e => w (congrArg Sigma.fst e)), mean_const]; simp
  have two (a : Bool) : (if k = a then 1 / 1024 else 0 : ℝ) + (if k' = a then 1 / 1024 else 0) ≤ 1 / 1024 := by
    cases k <;> cases k' <;> cases a <;> simp at ne ⊢
  rcases u with u | ⟨a, u⟩ | ⟨a, u⟩ | u
  · simp at u
  · exact absurd u (not_lt.2 (le_trans (by simpa [loadIn] using add_le_add (one k Function.injective_id a) (one k' Function.injective_id a)) (two a.1)))
  · exact absurd u (not_lt.2 (le_trans (by
      simpa [loadOut, -PMF.map_apply] using add_le_add (one k (f := (y - ·)) sub_right_injective a) (one k' (f := (y' - ·)) sub_right_injective a)) (two a.1)))
  · exact u (by simp [ne])
theorem pinned : Pinned := by
  obtain ⟨-, -, ⟨t, -⟩, ⟨c, -⟩, o, -⟩ := witnesses
  have W (q d h : ℝ) : 0 ≤ work q d h := sq_nonneg _
  have zero {W ε η : ℝ} (w : 0 ≤ W) (l : η ≤ 2 * ε) : √(W * (η - 2 * ε)) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos w (by linarith))
  refine ⟨⟨Iff.rfl, Iff.rfl, fun _ => within_of_played⟩, ⟨c.refutes ?_, t.refutes (by norm_num), Case.refutes o (by norm_num [work])⟩, fun q d h b => ⟨fun Q ε η e => ⟨?_, fun l => ?_⟩, ?_⟩,
    ⟨?_, ?_⟩, batches, keys⟩
  · rw [zero (W ..) (by norm_num)]; norm_num
  · have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (show η - 2 * ε ≤ η by linarith) (W q (max d b) h))
    unfold rounds; linarith
  · rw [rounds, zero (W ..) l, add_zero]
  · rw [rounds, zero (W ..) (by norm_num), add_zero]
    congr 1
    · congr 1; ring
    · norm_num
  · have := layer3 (m := 2 ^ 128 - 1) (by norm_num)
    norm_num at this ⊢; exact this
  · rw [rounds, zero (W ..) (by norm_num), add_zero]
    have w : work (3 : ℕ) (max (1 : ℕ) (1 : ℕ)) (0 : ℕ) = 12 := by simp [work, mul_pow]; norm_num
    have := small (x := 8 * 12 * (1 / 2 ^ 128)) (y := 10 / 2 ^ 64) (by norm_num) (by norm_num)
    rw [w]; norm_num at this ⊢; linarith
end Vrf.Qrom.Keyed.Witness
