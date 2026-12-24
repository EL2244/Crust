import StatelessSigner.ParameterSet
import StatelessSigner.WindowDensity
/-! Numerical figures, as inequalities on their formulas. The value given to each game is a hypothesis. Each figure is certified from below. -/
open Finset BigOperators
set_option exponentiation.threshold 600
namespace HashSigs.NumericFigures
open Cover
noncomputable def X23 : ℝ := X1 (2 ^ 64) (1 / 2 ^ 64) 256 23
noncomputable def X30 : ℝ := X1 (2 ^ 64) (1 / 2 ^ 64) 256 30
/-- Up to budget 2^b the bound A x^2 + L x, plus any constant up to 2^-60, stays below 1. -/
def Reach (A L b : ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ (2 : ℝ) ^ b → A * x ^ 2 + L * x + 1 / 2 ^ 60 < 1
theorem reach {A L : ℝ} (a l : ℚ) (n m : ℕ) (T : ℚ) (hA : A ≤ a) (hL : L ≤ l)
    (h : m ≠ 0 ∧ 0 ≤ a ∧ 0 ≤ l ∧ 0 ≤ T ∧ 2 ^ n ≤ T ^ m ∧ a * T ^ 2 + l * T + 1 / 2 ^ 60 < 1) :
    Reach A L (n / m) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  intro x x0 hx
  have t : x ≤ T := hx.trans (le_of_pow_le_pow_left₀ h0 (by exact_mod_cast h3) (by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by exact_mod_cast h0),
      Real.rpow_natCast]; exact_mod_cast h4))
  have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ l := by exact_mod_cast h2
  calc _ ≤ (a : ℝ) * T ^ 2 + l * T + 1 / 2 ^ 60 := by gcongr
    _ < 1 := by have := (Rat.cast_lt (K := ℝ)).2 h5; push_cast at this; exact this
theorem x23 : X23 ≤ (4087 / 10000 / 2 ^ 128) := X_rat
theorem x30 : X30 ≤ (7578 / 10000 / 2 ^ 161) := by
  have := X1_le 1 30 70 (by norm_num) (by norm_num) (by norm_num) (7578 / 10000 / 2 ^ 161) (by decide +kernel)
  rw [one_mul] at this; exact this.trans_eq (by push_cast; rfl)
macro "dig" : tactic => `(tactic| (push_cast; linarith [x23, x30]))
/-- forgery_sum_keys, one key. -/
theorem forge_one : Reach (1 / 2 ^ 257)
    (11 / 2 ^ 128 + X23) (1244 / 10) :=
  reach (1 / 2 ^ 257) (11 / 2 ^ 128 + (4087 / 10000 / 2 ^ 128)) 1244 10 (1319509 / 1000000 * 2 ^ 124)
    (by dig) (by dig) (by decide +kernel)
/-- forgery_sum_keys, 2^30 keys. -/
theorem forge_many : Reach (1 / 2 ^ 257)
    (2 ^ 30 * (11 / 2 ^ 128 + X23)) (944 / 10) :=
  reach (1 / 2 ^ 257) (2 ^ 30 * (11 / 2 ^ 128 + (4087 / 10000 / 2 ^ 128))) 944 10 (1319509 / 1000000 * 2 ^ 94)
    (by dig) (by dig) (by decide +kernel)
/-- With the two PRF hops of derived seeds. -/
theorem forge_two_hops : Reach (1 / 2 ^ 257)
    (13 / 2 ^ 128 + X23) (1242 / 10) :=
  reach (1 / 2 ^ 257) (13 / 2 ^ 128 + (4087 / 10000 / 2 ^ 128)) 1242 10 (1148700 / 1000000 * 2 ^ 124)
    (by dig) (by dig) (by decide +kernel)
/-- With the PRF hops of derived seeds and one more hop; also constant 2 for TCR. -/
theorem forge_three_hops : Reach (1 / 2 ^ 257)
    (14 / 2 ^ 128 + X23) (1241 / 10) :=
  reach (1 / 2 ^ 257) (14 / 2 ^ 128 + (4087 / 10000 / 2 ^ 128)) 1241 10 (1071775 / 1000000 * 2 ^ 124)
    (by dig) (by dig) (by decide +kernel)
/-- One key, for a reduction that guesses the signer's counter among 2^18 values in place of swapping it. -/
theorem forge_guess_one : Reach (1 / 2 ^ 257)
    ((2 ^ 18 + 11) / 2 ^ 128 + X23) (1099 / 10) :=
  reach (1 / 2 ^ 257) ((2 ^ 18 + 11) / 2 ^ 128 + (4087 / 10000 / 2 ^ 128)) 1099 10 (1866067 / 1000000 * 2 ^ 109)
    (by dig) (by dig) (by decide +kernel)
/-- The same for 2^30 keys. -/
theorem forge_guess_many : Reach (1 / 2 ^ 257)
    (2 ^ 30 * ((2 ^ 18 + 11) / 2 ^ 128 + X23)) (799 / 10) :=
  reach (1 / 2 ^ 257) (2 ^ 30 * ((2 ^ 18 + 11) / 2 ^ 128 + (4087 / 10000 / 2 ^ 128))) 799 10 (1866067 / 1000000 * 2 ^ 79)
    (by dig) (by dig) (by decide +kernel)
/-- quantum values: 8 terms 32 (q+1/2)^2 / 2^128 + 16 q^2 / 2^256 without their constant. -/
theorem qforge_one : Reach (256 / 2 ^ 128 + 128 / 2 ^ 256 + X23)
    (256 / 2 ^ 128 + 24 / 2 ^ 64 + 36 / 2 ^ 128) (589 / 10) :=
  reach (256 / 2 ^ 128 + 128 / 2 ^ 256 + (4087 / 10000 / 2 ^ 128)) (256 / 2 ^ 128 + 24 / 2 ^ 64 + 36 / 2 ^ 128) 589 10 (1866067 / 1000000 * 2 ^ 58)
    (by dig) (by dig) (by decide +kernel)
/-- The same for 2^30 keys. The drop is the loss of the sum over keys in the proof. -/
theorem qforge_many : Reach (2 ^ 30 * (256 / 2 ^ 128 + 128 / 2 ^ 256 + X23))
    (2 ^ 30 * (256 / 2 ^ 128 + 24 / 2 ^ 64 + 36 / 2 ^ 128)) (294 / 10) :=
  reach (2 ^ 30 * (256 / 2 ^ 128 + 128 / 2 ^ 256 + (4087 / 10000 / 2 ^ 128))) (2 ^ 30 * (256 / 2 ^ 128 + 24 / 2 ^ 64 + 36 / 2 ^ 128)) 294 10 (1319509 / 1000000 * 2 ^ 29)
    (by dig) (by dig) (by decide +kernel)
/-- random_fn_bound, classical, for 2^30 keys with 128-bit seeds. The first term is a generic guess at any one of the seeds. -/
theorem randfn_short : Reach (0)
    (2 ^ 30 / 2 ^ 128 + (1 / 2 ^ 127 + 1 / 2 ^ 137)) (9799 / 100) :=
  reach (0) (2 ^ 30 / 2 ^ 128 + (1 / 2 ^ 127 + 1 / 2 ^ 137)) 9799 100 (1986186 / 1000000 * 2 ^ 97)
    (by dig) (by dig) (by decide +kernel)
/-- 128-bit seeds: 2 (sqrt eps1 + sqrt eps2) with sqrt eps2 at most 2^-63. -/
theorem randfn_short_q : Reach (0)
    (2 * (1 / 2 ^ 49 + 1 / 2 ^ 63)) (4799 / 100) :=
  reach (0) (2 * (1 / 2 ^ 49 + 1 / 2 ^ 63)) 4799 100 (1986186 / 1000000 * 2 ^ 47)
    (by dig) (by dig) (by decide +kernel)

/-! Calls: blocks of eight words after the shared first block. -/
def blocks (w : ℕ) : ℕ := (w + 7) / 8
/-- Calls of one evaluation: its input has two words a value. -/
def cost (e : Addr ConcreteParams.Word × List (ConcreteParams.By 16)) : ℕ :=
  blocks (ConcreteParams.enc e.1 (List.replicate (2 * e.2.length) 0)).length
section
open ConcreteParams Par
variable {h : Addr Word → List (By 16) → By 32} {σ : Raw Word (By 16)}
theorem walk_cost (l α i p z) : ((par.walkT h l α i p z).map cost).sum = p := by
  induction p generalizing z with
  | zero => rfl
  | succ p ih => rw [walkT, List.map_cons, List.sum_cons, ih, add_comm]; simp [cost, enc, blocks]
theorem climb_cost (a : ℕ → ℕ → Addr Word) (ha : ∀ j b x y, cost (a (j + 1) b, [x, y]) = 1) (path x o n) :
    ((par.climbT h a path x o n).map cost).sum = n := by
  rw [climbT, List.map_map, List.map_congr_left (g := fun _ => 1) fun j _ => ?_]
  · simp
  · simp only [Function.comp, pair]; split_ifs <;> exact ha _ _ _ _
theorem sum_flat {ι β} (l : List ι) (f : ι → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
theorem up_cost {vk} (l α o) (hu : par.up h σ vk l α o) :
    ((par.upT h σ l α o).map cost).sum = l * (71 + 18) + par.cum l := by
  induction l generalizing α o with
  | zero => rfl
  | succ l ih =>
    have a : ((List.range par.v).map fun i => par.digit (par.yv h σ l α o) i).sum = 71 := hu.1
    have e : (par.endsV h σ l α o).length = 64 := by rw [endsV, List.length_map, List.length_range]; rfl
    have b : cost (.leaf0 l α, (par.endsV h σ l α o).take par.sp) = 15 := by
      simp only [cost, enc, List.length_cons, List.length_replicate, List.length_take, e]; rfl
    have c : cost (.node l 0 α, par.leafM h σ l α o) = 2 := by
      simp only [cost, enc, leafM, List.length_cons, List.length_replicate, List.length_drop, e]; rfl
    have d : cost (.dg l α (σ.ctr l), [par.tr o]) = 1 := by simp [cost, enc, blocks]
    simp only [upT, layerT, List.map_append, List.map_cons, List.sum_append, List.sum_cons, ih _ _ hu.2, sum_flat,
      walk_cost, a, b, c, d, climb_cost (.node l) (fun _ _ _ _ => by simp [cost, enc, blocks]), cum_succ]
    ring
/-- First block, the call of type 8 on 14 words, and the trace: 1,348 calls. -/
theorem calls {vk D} (hv : par.vfD h σ vk D) : 1 + blocks 14 + ((par.trace h σ D).map cost).sum = 1348 := by
  have b : cost (.fkey (par.idx D), par.froots h σ D) = 6 := by
    simp only [cost, enc, froots, List.length_cons, List.length_replicate, List.length_map, List.length_range]; rfl
  have d : ∀ i, cost (.fnode (par.idx D) i 0 (par.lf D i), [σ.fs i]) = 1 := fun _ => by simp [cost, enc, blocks]
  have c := fun i => climb_cost (h := h) (.fnode (par.idx D) i) (fun _ _ _ _ => by simp [cost, enc, blocks])
  simp only [trace, forsT, List.map_append, List.sum_append, up_cost _ _ _ hv, sum_flat, List.map_cons,
    List.sum_cons, b, c, d, cum_L, List.map_const', List.length_range]
  rfl
theorem calls_unrouted : 1348 + 12 * (192 - 71) = 2800 := rfl
/-- One-time keys, and addresses counted row by row from the parameter table. -/
def nKeys : ℕ := ∑ l ∈ range 12, 2 ^ (∑ i ∈ range (l + 1), hs i)
def nAddr : ℕ := nKeys * (64 * 3 + 2 + 1) + (nKeys - ∑ l ∈ range 12, 2 ^ (∑ i ∈ range l, hs i))
  + 2 ^ 64 * (23 * 511 + 1)
theorem addr_digit : 2 ^ 775 ≤ nAddr ^ 10 ∧ nAddr ^ 10 ≤ 2 ^ 776 ∧
    2 ^ 7770 ≤ (nAddr + nKeys * 1410) ^ 100 ∧ (nAddr + nKeys * 1411) ^ 100 ≤ 2 ^ 7772 := by decide +kernel
/-- The mean number of tries is between 1411 and 1412. -/
theorem tries : 1 / 1412 ≤ pr (fun y => ConcreteParams.win y = true) ∧ pr (fun y => ConcreteParams.win y = true) ≤ 1 / 1411 := by
  have a : (7255 * 2 ^ 118 : ℝ) ≤ 10000 * F 64 71 := by exact_mod_cast F_val.1
  have b : (10000 * F 64 71 : ℝ) ≤ 7257 * 2 ^ 118 := by exact_mod_cast F_val.2
  rw [dens_eq, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith
end
end HashSigs.NumericFigures
