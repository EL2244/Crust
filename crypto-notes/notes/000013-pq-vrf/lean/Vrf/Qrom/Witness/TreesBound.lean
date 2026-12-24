import Vrf.Qrom.Witness.Trees
import Vrf.Qrom.Witness.NormalSuper
import Vrf.Qrom.Proof.Normal.Joined
import Vrf.Vole.Proof.CompleteFigures
import Vrf.Vole.Sound.Proof.Calls
/-! # The bound on proofs in superposition is below 1, with two inputs outside B -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees.Witness
open Classical Vrf.Core Function Fintype
open Common hiding right
open Vole (Shape Rel Bits F2 Whole Pt Space Tr Idx)
open Normal.Witness (users mute muteSim req)

/-- One user with a table of three bytes. B is the first input, and the other values are peeks. -/
abbrev first : Set (Fin 1 × Fin 3) := {e | e.2 = 0}
abbrev three := within (users (Fin 3) Byte 1 false) first
abbrev threeSim := fakedWithin (users (Fin 3) Byte 1 false) first (pure fun _ => ()) fun _ => unif Byte
/-- The statement is the value with its first bit set to the name of the input. -/
def stated (c : {e // e ∉ first}) (v : Option Byte) : Byte := update (v.getD 0) 0 (if c.1.2 = 1 then 1 else 0)
def pair : Subject (Sh := shape) three rel :=
  { C := {e // e ∉ first}, Val := Option Byte, look := fun _ c => call (R := Two Nothing three.Seen) (.inr c), st := fun _ => stated,
    say := fun _ => ((), fun _ _ => ()), wit := fun _ c v => Sum.elim nofun (word (stated c v)),
    test := fun _ c v δ => pure (if word (stated c v) = δ then some (Sum.elim nofun (word (stated c v))) else none) }
/-- The premises of Page hold for two inputs outside B, with no flaw, no clash and Adv_sup = 0. At work 2^100 the price is below 2^-13,
also for 2^256 inputs, so the bound at W = 16 is below 1/3. -/
def Bound : Prop := card pair.C = 2 ∧ pair.Fair 1 ∧ Env.closed.Pr pair.flawed = 0 ∧ threeSim.Still (fun _ => unif Byte) 1 ∧
  (∀ A, threeSim.delta .closed (fun _ => unif Byte) A = 0) ∧ clash (fun _ (e : first) => e) threeSim .closed (fun _ => unif Byte) = 0 ∧
  (∀ tree formed e (U : Type) [Fintype U] (owner : _ → U) (W n : ℝ), 0 ≤ W → W ≤ 2 ^ 100 → 0 ≤ n → n ≤ 2 ^ 256 →
    price (form tree formed) e owner W n < 1 / 2 ^ 13) ∧ 2 * (1 / 2 ^ 13 + 0) + √(16 * (1 / 256) : ℝ) + 0 + 0 + 0 < 1 / 3
/-- The price holds the root for seeds and the root for keys. -/
def Roots : Prop := ∀ (F : Whole) e (U : Type) [Fintype U] (owner : _ → U) (W n : ℝ), 0 ≤ W → 0 ≤ n →
  √(W / card F.Seed) + √(W / card F.z.Key) ≤ price F e owner W n

theorem count_le {P ι : Type} (hid : ι → Prop) (t : Tr P ι) : t.count hid ≤ t.leaves.length := by
  have pos (t : Tr P ι) : 0 < t.leaves.length := by induction t <;> simp_all [Tr.leaves]
  induction t with
  | leaf x => simp only [Tr.count, Tr.leaves]; split_ifs <;> simp
  | node p l r a b =>
    rw [Tr.count]; split_ifs
    exacts [pos _, by simpa only [Tr.leaves, List.length_append] using add_le_add a b]
theorem stuck_eq (F : Whole) (e) {U : Type} [Fintype U] (owner : _ → U) : (whole F e owner).F.stuck = (1 - (min F.X.num F.X.den : ℕ) / F.X.den *
    (Nat.card {c : F.S.Chal // c ≠ 0 ∧ Vole.Fits F.G F.tree F.cap c} / Nat.card F.S.Chal : ℝ)) ^ F.X.counters := Vole.hashedStuck ..
theorem power (x : ℝ) (k : ℕ) (h : 1 / 2 ^ 17 ≤ x) (h' : x ≤ 1) (hk : (400 * 2 ^ 17 : ℝ) ≤ k) : (1 - x) ^ k ≤ 1 / (2 ^ 200 * 2 ^ 200) :=
  calc _ ≤ (Real.exp (-(1 / 2 ^ 17))) ^ k :=
        pow_le_pow_left₀ (sub_nonneg.2 h') (le_trans (by linarith) (Real.one_sub_le_exp_neg _)) _
    _ ≤ Real.exp (-1) ^ (200 + 200) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    _ ≤ (1 / 2) ^ (200 + 200) := pow_le_pow_left₀ (Real.exp_pos _).le (by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])) _
    _ = _ := by rw [one_div_pow, pow_add]
theorem stuck_of (F : Whole) (e) {U : Type} [Fintype U] (owner : _ → U) (h₁ : F.X.num = 1) (h₂ : F.X.den = 2 ^ 16) (h₃ : F.X.counters = 2 ^ 32)
    (fits : ∀ c, Vole.Fits F.G F.tree F.cap c) (hc : Nat.card F.S.Chal = 2 ^ 112) : (whole F e owner).F.stuck ≤ 1 / (2 ^ 200 * 2 ^ 200) := by
  have e : Nat.card {c : F.S.Chal // c ≠ 0 ∧ Vole.Fits F.G F.tree F.cap c} = 2 ^ 112 - 1 := by
    simp only [fits, and_true]
    rw [← hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [stuck_eq, e, hc, h₁, h₂]
  exact power _ _ (by norm_num) (by norm_num) (by rw [h₃]; norm_num)
theorem stuck_le (tree formed e) {U : Type} [Fintype U] (owner : _ → U) : (whole (form tree formed) e owner).F.stuck ≤ 1 / (2 ^ 200 * 2 ^ 200) := by
  refine stuck_of _ e owner rfl rfl rfl (fun c => ?_) (Vole.Crt.exact_sets (9, 112) (by decide)).2.2.1
  refine (add_le_add (count_le ..) (count_le ..)).trans (List.length_append.ge.trans (formed.1.length_le_card.trans ?_))
  rw [Vole.card_leaves]; change _ ≤ 2 ^ 20; decide
theorem bound : Bound := by
  have fair : pair.Fair 1 := ⟨fun _ c c' v v' h => ?_, fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩, fun _ _ _ _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ a => a.elim⟩
  swap
  · have := congrFun h 0
    simp only [pair, stated, update_self] at this
    obtain ⟨⟨i, x⟩, hx⟩ := c; obtain ⟨⟨i', x'⟩, hx'⟩ := c'
    refine Subtype.ext (Prod.ext (Subsingleton.elim ..) ?_)
    change ¬ x = 0 at hx; change ¬ x' = 0 at hx'
    exact (by decide : ∀ x x' : Fin 3, ¬ x = 0 → ¬ x' = 0 → ((if x = 1 then 1 else 0 : ZMod 2) = if x' = 1 then 1 else 0) → x = x') x x' hx hx' this
  have out := outside _ _ (users (Fin 3) Byte 1 false) first (pure fun _ => ()) fun _ => unif Byte
  refine ⟨by change card {e // e ∉ first} = 2; simp [first, Fintype.card_subtype]; decide, fair, ?_, out.2.1, fun A => (out.1 _ A (Normal.Witness.simulated Unit Unit false).2.1).trans
    ((Normal.Witness.muted _ _ false).1 _), Normal.Witness.zero_of _ (not_not.2 injective_id), fun tree formed e U _ owner W n a b c d => ?_, ?_⟩
  · have ok (y) : Sound pair (fun _ => ()) y := fun c => ⟨fun _ => ⟨fun i => Vole.add_self2 _, fun _ _ => nofun⟩,
      fun _ => ⟨fun e => one_ne_zero (congrFun e none), fun _ => rfl⟩⟩
    rw [Env.Pr, Env.closed, Env.law_fixed, fixed_flawed _ fair, ← mean_ind_true, mean_map, (mean_ind_eq_zero ..).2 fun y _ n => n (ok y)]
    rfl
  · have s := stuck_le tree formed e owner
    have s0 : 0 ≤ (whole (form tree formed) e owner).F.stuck := ENNReal.toReal_nonneg
    have k (m : ℕ) : (card (Bits (Fin m)) : ℝ) = 2 ^ m := by simp [ZMod.card]
    rw [price]
    generalize (whole (form tree formed) e owner).F.stuck = t at s s0
    change √(W * (max (1 / card (Bits (Fin 128)) : ℝ) (1 / (card (Bits (Fin 256)) : ℝ) ^ 9) + t)) + 2 * (n * t) + √(W / card (Bits (Fin 256))) < _
    rw [k, k, max_eq_left (by norm_num)]
    have r1 : √(W * (1 / 2 ^ 128 + t)) ≤ 3 / 2 ^ 15 := Real.sqrt_le_iff.2 ⟨by norm_num,
      (mul_le_mul b (add_le_add le_rfl s) (by positivity) (by norm_num)).trans (by norm_num)⟩
    have r2 : √(W / 2 ^ 256) ≤ 1 / 2 ^ 78 := Real.sqrt_le_iff.2 ⟨by norm_num, (div_le_div_of_nonneg_right b (by norm_num)).trans (by norm_num)⟩
    have r3 : n * t ≤ 2 ^ 256 * (1 / (2 ^ 200 * 2 ^ 200)) := mul_le_mul d s s0 (by norm_num)
    norm_num at r1 r2 r3 ⊢; linarith
  · rw [show (16 * (1 / 256) : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
theorem roots : Roots := fun F e U _ owner W n a b => by
  have s0 : 0 ≤ (whole F e owner).F.stuck := ENNReal.toReal_nonneg
  have := Real.sqrt_le_sqrt (show W / card F.Seed ≤ W * (max (1 / card F.Seed : ℝ) (1 / card F.Com ^ F.G.τ) + (whole F e owner).F.stuck) from
    (div_eq_mul_one_div ..).trans_le (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_add_of_nonneg_right s0)) a))
  have := mul_nonneg b s0
  rw [price]; linarith
theorem boundClaim : Bound ∧ Roots := ⟨bound, roots⟩
end Vrf.Qrom.Normal.Trees.Witness
