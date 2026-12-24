import Vrf.Vole.CipherSound.Proof.Top
/-! # Theorem B where the hashes cover the statement, and the page's numbers -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Fintype
open Quantum (Tabled)
variable {Q G α : Type} {R : Q → Type} {RG : G → Type} {P : Params} {b : Bool}

abbrev Void : Empty → Type := fun _ => Unit
def into (c : Q) : Prog (Q ⊕ Empty) (Two R Void) (R c) := call (R := Two R Void) (.inl c)
theorem law_into (E₀ : Env Q R) (ρ) (E : Env G RG) (p : Prog (Q ⊕ G) (Two R RG) α) :
    (Core.beside (Core.beside E₀ (.random ρ)) E).law (p.via (lift into)) = (Core.beside E₀ E).law p := by
  have one (u) := lawWith_abs (h := fun x u => lawWith (Core.beside (Core.beside E₀ (.random ρ)) E).answer (lift into x) u)
    (fun u => (u.1.1, u.2)) (h' := (Core.beside E₀ E).answer) (fun c u => by
      rcases c with c | g
      · refine (congrArg (PMF.map _) (lawWith_call (Core.beside (Core.beside E₀ (.random ρ)) E).answer (.inl (.inl c)) u)).trans ?_
        simp only [Core.beside, PMF.map_comp]; rfl
      · refine (congrArg (PMF.map _) (lawWith_call (Core.beside (Core.beside E₀ (.random ρ)) E).answer (.inr g) u)).trans ?_
        exact PMF.map_comp ..) p u
  refine ext_mean fun φ => ?_
  simp only [Env.law, Common.mean_bind, Common.mean_map, lawWith_via]
  simp only [Core.beside, Env.random, Common.mean_bind, Common.mean_map, mean_pure] at one ⊢
  exact congrArg _ (funext fun a => congrArg _ (funext fun s =>
    ((congrArg (mean · fun r => φ r.1) (one ((a, fun _ => none), s))).symm.trans (Common.mean_map ..)).symm))
theorem into_reads (c : Q) : Reads Qrom.all Sum.isLeft (into (R := R) c) (if Qrom.all c then 1 else 0) := ⟨rfl, le_rfl, fun _ => trivial⟩
/-- The statement is its own name. -/
def whole (P : Params) : Names P Void := ⟨id, pure, 0⟩
theorem whole_ok : (whole P).Ok := ⟨fun _ => trivial, fun _ => trivial, Nat.zero_le _, fun _ => trivial⟩
theorem cheats_whole {ε : ℝ} (D : P.R.Doom ε) (E : Env G RG) (p) :
    (opsB P b).cheats (ideal P) D E p = (whole P).cheatsB (b := b) D (fun _ => .pure ()) E (p.via (lift into)) := by
  unfold Ops.cheats Names.cheatsB Vole.cheats Env.Pr
  rw [← law_into (ρ := fun _ => .pure ()), via_bind]
  refine congrArg (fun q => (Env.law _ (Prog.bind _ q) True).toReal) (funext fun y => ?_)
  beta_reduce
  rw [via_bind, left_lift]
  unfold Names.verifyB
  rw [left_bind]
  refine Eq.trans (bind_congr fun ok => ?_) (LawfulMonad.bind_assoc ..).symm
  refine congrArg Prog.ret ?_
  change (ok = true ∧ _) = ((ok && decide (y.1 = y.1)) = true ∧ _)
  rw [decide_eq_true rfl, Bool.and_true]; rfl
section
variable (P) (ε n ρ : ℝ) (D : P.R.Doom ε) (fl : Flat P b) (ok : P.Sound) (few : Aes.Holds P.G (2 ^ P.c) n ρ)
include fl ok few
theorem classicalB (G : Type) (RG : G → Type) (E : Env G RG) (p) (h : ℕ) (c : Law.Calls Sum.isLeft p h) : let N : ℝ := h + nv P + 13
    (opsB P b).cheats (ideal P) D E p ≤ N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000 := by
  have := (soundB P ε n ρ D Empty G Void RG (whole P) (fun _ => .pure ()) E (p.via (lift into)) fl ok few whole_ok).1 h
    (calls_lift into_reads ((funext fun c => by cases c <;> rfl : Sum.isLeft = Sum.elim Qrom.all fun _ : G => false) ▸ c))
  rw [← cheats_whole] at this
  simpa only [whole, Nat.cast_zero, add_zero] using this
theorem quantumB : (opsB P b).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
    W * ρ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000 := fun G RG E a p q d h tab c => by
  have := (soundB P ε n ρ D Empty G Void RG (whole P) (fun _ => .pure ()) E (p.via (lift into)) fl ok few whole_ok).2 a q d h tab
    (player_lift into_reads c)
  rw [← cheats_whole] at this
  simpa only [whole, Nat.cast_zero, add_zero] using this
end
theorem soundClassical : SoundClassical := fun P ε n ρ D => classicalB (b := false) P ε n ρ D nofun
theorem soundQuantum : SoundQuantum := fun P ε n ρ D => quantumB (b := false) P ε n ρ D nofun

set_option exponentiation.threshold 1100
theorem err_le {B : ℝ} (hB : B ≤ 128.8) (thr : max 2 (P.dm + 1) * P.thr * 2 ^ 64 ≤ card P.G.Chal) :
    err P (2 ^ B) ≤ 1.00001 / 2 ^ 128 := by
  have a : ((2 : ℝ) ^ B) ^ 3 / 6 / 2 ^ 512 ≤ 1 / 2 ^ 128 := by
    have : ((2 : ℝ) ^ B) ^ 10 ≤ 2 ^ 1288 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    have b : ((2 : ℝ) ^ B) ^ 3 ≤ 6 * 2 ^ 384 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
      rw [← pow_mul, mul_comm 3, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) this 3).trans ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, show 1288 * 3 = 24 + 384 * 10 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), show 512 = 384 + 128 from rfl, pow_add]
    nlinarith [show (0 : ℝ) < 2 ^ 128 by positivity]
  have c : (max 2 (P.dm + 1) : ℝ) / card P.G.Chal * (P.thr / 2 ^ 64) ≤ 1 / 2 ^ 128 := by
    have : (max 2 (P.dm + 1) : ℝ) * P.thr * 2 ^ 64 ≤ card P.G.Chal := by exact_mod_cast thr
    have p : (0 : ℝ) < card P.G.Chal := Nat.cast_pos.2 card_pos
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), show 128 = 64 + 64 from rfl, pow_add, ← mul_assoc, one_mul]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  exact (mul_le_mul_of_nonneg_left (max_le a (max_le le_rfl c)) (by positivity)).trans (by norm_num)
theorem atB (P : Params) (ε B : ℝ) (D : P.R.Doom ε) (fl : Flat P b) (ok : P.Sound) (hB : B ≤ 128.8)
    (few : Aes.Holds P.G (2 ^ P.c) (2 ^ B) (2 ^ (-140 : ℝ))) (thr : max 2 (P.dm + 1) * P.thr * 2 ^ 64 ≤ card P.G.Chal) :
    (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv P + 13
      (opsB P b).cheats (ideal P) D E p ≤ 1.03 * N / 2 ^ 128 + 19 * N ^ 2 / 2 ^ 256) ∧
    (opsB P b).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
      W / 2 ^ 139 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12 := by
  have e := err_le hB thr
  have r : (2 : ℝ) ^ (-140 : ℝ) = 1 / 2 ^ 140 := by
    rw [Real.rpow_neg zero_le_two, one_div]; exact congrArg _ (Real.rpow_natCast 2 140)
  refine ⟨fun G RG E p h c => ?_, fun G RG E a p q d h tab c => ?_⟩
  · intro N
    have N1 : 1 ≤ N := by simp only [N]; linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) (nv P)]
    refine (classicalB P ε _ _ D fl ok few G RG E p h c).trans ?_
    have a : N * (err P (2 ^ B) + 2 ^ (-140 : ℝ)) ≤ 1.03 * N / 2 ^ 128 :=
      (mul_le_mul_of_nonneg_left (add_le_add e r.le) (by linarith)).trans (by
        rw [mul_comm 1.03, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) (by linarith))
    have b : (1 : ℝ) / 2 ^ 1000 ≤ N ^ 2 / 2 ^ 256 := by gcongr <;> first | exact one_le_pow₀ N1 | norm_num
    change N * _ + 18 * N ^ 2 / _ + _ ≤ _
    rw [mul_div_assoc 18, mul_div_assoc 19]; linarith
  · refine (quantumB P ε _ _ D fl ok few G RG E a p q d h tab c).trans ?_
    have W1 : 1 ≤ Core.work q d (h + nv P + 1) := by simpa using one_le_work q d (h + nv P)
    dsimp only
    generalize Core.work q d (h + nv P + 1) = W at W1
    have a : sharedBound W (err P (2 ^ B)) (2 ^ 256) 12 ≤ sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12 := by
      unfold sharedBound; gcongr
    have b : (1 : ℝ) / 2 ^ 1000 ≤ W / 2 ^ 140 := by gcongr <;> norm_num
    have : W / 2 ^ 139 = W / 2 ^ 140 + W / 2 ^ 140 := by ring
    rw [r, mul_one_div]; linarith
theorem soundAt : SoundAt := fun P ε B D => atB (b := false) P ε B D nofun
theorem soundTwoAt : SoundTwoAt := fun P ε B D a b ok hB few thr =>
  atB (b := true) P ε B D (fun _ => ⟨a, b⟩) ok hB few (by rwa [a])
end Vrf.Vole.Cipher
