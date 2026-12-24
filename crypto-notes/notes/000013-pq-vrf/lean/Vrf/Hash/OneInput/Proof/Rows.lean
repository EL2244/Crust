import Vrf.Hash.OneInput.Statement
import Vrf.Hash.OneInput.Proof.Fixed
import Vrf.Hash.Proof.Digits
import Vrf.Math.View
/-! The law of a search on uniform digests. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Vrf.View
open scoped ENNReal
variable {Msg Y D : Type} {k : ℕ}

theorem card_str (n : ℕ) : (Fintype.card (Str n) : ℝ≥0∞) = 256 ^ n := by simp
theorem inv_node : (Fintype.card Node : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 256) := by
  rw [card_str, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; norm_num
theorem inv_half : (Fintype.card Half : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 128) := by
  rw [card_str, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; norm_num
theorem mean_cut {n : ℕ} (h : n ≤ 32) (φ : Str n → ℝ≥0∞) : mean (unif Node) (fun y => φ (cut n y h)) = mean (unif (Str n)) φ := by
  let L : Lens Node (Str n) := ⟨(cut n · h), fun y w i => if j : i.1 < n then w ⟨i, j⟩ else y i,
    fun y w => funext fun i => by simp [cut], fun y w => funext fun i => by by_cases j : i.1 < n <;> simp [cut, j]⟩
  rw [L.redraw]; exact (mean_congr _ fun y _ => mean_congr _ fun w _ => congrArg φ (L.get_put y w)).trans (mean_const ..)
section
variable [Fintype Y] [Nonempty Y]
theorem mean_count (P : Y → Prop) :
    mean (unif Y) (fun y => ind (P y)) = .ofReal (Finset.univ.filter P).card * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  simp [mean, ind, ← Finset.sum_filter]
theorem mean_cons (φ : (Fin (k + 1) → Y) → ℝ≥0∞) :
    mean (unif (Fin (k + 1) → Y)) φ = mean (unif Y) fun a => mean (unif (Fin k → Y)) fun v => φ (Fin.cons a v) := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ => Y), mean_unif_prod]; rfl
theorem mean_all (P : Y → Prop) : mean (unif (Fin k → Y)) (fun r => ind (∀ t, P (r t))) = mean (unif Y) (fun y => ind (P y)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [mean_cons, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, mean_mul, ih, mean_mul_const, pow_succ']
/-- The first value that passes is d. -/
theorem mean_first (f : Y → Option D) (d : D) : mean (unif (Fin k → Y)) (fun r => ind ((List.ofFn r).findSome? f = some d)) =
    mean (unif Y) (fun y => ind (f y = some d)) * ∑ t ∈ Finset.range k, mean (unif Y) (fun y => ind (f y = none)) ^ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have (a : Y) (v : Fin k → Y) : ind ((List.ofFn (Fin.cons a v : Fin (k + 1) → Y)).findSome? f = some d) =
        ind (f a = some d) + ind (f a = none) * ind ((List.ofFn v).findSome? f = some d) := by
      cases h : f a <;> simp [List.findSome?_cons, h]
    simp only [mean_cons, this, mean_add, mean_const, mean_mul, ih, mean_mul_const, Finset.sum_range_succ', pow_succ', ← Finset.mul_sum]
    ring
end

variable (s : Shape Msg)
/-- No digest has valid digits. -/
def Fails (r : Fin s.tries → Node) : Prop := ∀ t, ¬ s.Valid (s.read (cut 16 (r t)))
theorem share_nonneg : 0 ≤ share s := by unfold share; positivity
theorem mean_valid : mean (unif Node) (fun y => ind (s.Valid (s.read (cut 16 y)))) = .ofReal (share s) := by
  rw [mean_cut (by decide) fun z => ind (s.Valid (s.read z)), share, div_eq_mul_one_div, ENNReal.ofReal_mul (by positivity), ← inv_half]
  convert mean_count fun z => s.Valid (s.read z)
theorem share_le : share s ≤ 1 := ENNReal.ofReal_le_one.1 (mean_valid s ▸ mean_ind_le_one ..)
theorem mean_invalid : mean (unif Node) (fun y => ind (¬ s.Valid (s.read (cut 16 y)))) = .ofReal (1 - share s) := by
  have := mean_ind_add_not (unif Node) fun y => s.Valid (s.read (cut 16 y))
  rw [mean_valid] at this
  rw [ENNReal.ofReal_sub _ (share_nonneg s), ENNReal.ofReal_one, ← this, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
theorem mean_fails : mean (unif (Fin s.tries → Node)) (fun r => ind (Fails s r)) = .ofReal ((1 - share s) ^ s.tries) := by
  rw [ENNReal.ofReal_pow (sub_nonneg.2 (share_le s)), ← mean_invalid]; exact mean_all fun y => ¬ s.Valid (s.read (cut 16 y))
theorem miss_nonneg : 0 ≤ miss s := by
  unfold miss; split
  exacts [le_rfl, pow_nonneg (sub_nonneg.2 (share_le s)) _]
theorem ix_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : ix a = ix b) : a = b := by
  have : a % 2 ^ 32 = b % 2 ^ 32 := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
variable {s}
theorem Shape.Ok.counter (ok : s.Ok) {t t' : Fin s.tries} (h : ix t = ix t') : t = t' :=
  Fin.ext (ix_inj (t.2.trans ok.counters) (t'.2.trans ok.counters) h)
theorem Shape.Ok.slot_lt (ok : s.Ok) (c : s.Slot) : c.1 < 2 ^ 27 := c.2.trans_le (Nat.pow_le_pow_right two_pos ok.slots)
theorem Shape.Ok.slot (ok : s.Ok) {c c' : s.Slot} (h : ix c = ix c') : c = c' :=
  Fin.ext (ix_inj (by have := ok.slot_lt c; omega) (by have := ok.slot_lt c'; omega) h)
/-- g and g' agree off the digests. -/
def Off (g g' : s.Pt → Node) : Prop := ∀ p, (∀ pk c r m t, p ≠ .digest pk c r m t) → g p = g' p
section
variable {g g' : s.Pt → Node} (h : Off g g')
include h
theorem Off.run (t c i a b x) : runI s g t c i a b x = runI s g' t c i a b x := by
  unfold runI OneInput.run; congr 1; funext k x; exact h _ (by intros; nofun)
theorem Off.seed (σ c) : seedI s g σ c = seedI s g' σ c := h _ (by intros; nofun)
theorem Off.rand (σ c) : randI s g σ c = randI s g' σ c := by rw [randI, h.seed, h _ (by intros; nofun)]; rfl
theorem Off.chain (σ t c i j) : chainI s g σ t c i j = chainI s g' σ t c i j := by rw [chainI, h.seed, h.run, h _ (by intros; nofun)]; rfl
theorem Off.leaf (σ t) : leafI s g σ t = leafI s g' σ t := funext fun c => by
  rw [leaf_eq, leaf_eq, h.rand, h _ (by intros; nofun)]; simp only [h.chain]
theorem Off.par : parI s g = parI s g' := by funext _ _ l r; exact h _ (by intros; nofun)
theorem Off.key (σ t) : keyI s g σ t = keyI s g' σ t := by rw [key_eq, key_eq, h.par, h.leaf]
theorem Off.eval {σ pk c m} (k : pickI s g pk c (randI s g σ c) m = pickI s g' pk c (randI s g σ c) m) :
    evalI s g σ pk c m = evalI s g' σ pk c m := by
  rw [eval_eq, eval_eq, k, h.rand]; simp only [h.chain]; congr 1; funext z; exact h _ (by intros; nofun)
theorem Off.prove {σ pk c m} (k : pickI s g pk c (randI s g σ c) m = pickI s g' pk c (randI s g σ c) m) :
    proveI s g σ pk c m = proveI s g' σ pk c m := by
  rw [prove_eq, prove_eq, k, h.rand, h.par, h.leaf]; simp only [h.chain]
end
end Vrf.Hash.OneInput
