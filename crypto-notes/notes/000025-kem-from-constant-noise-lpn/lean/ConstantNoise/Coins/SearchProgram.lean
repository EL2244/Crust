import ConstantNoise.Coins.Credit
import ConstantNoise.Coins.Loops

/-! # The sequential search as a routine

The credit is kept in two's complement with 400 bits, which never overflow. -/

noncomputable section
namespace ConstantNoise
open Complexity Binary

/-- A way to write the credit in `w` bits, with circuits that test whether it has run out and that update it. -/
structure CreditCircuits (rule : SearchRule) (w : ℕ) where
  written : ℤ → Str w
  alive : Str w → F2
  next : Str w × Bool → Str w
  alive_circ : HasCirc alive 1600
  next_circ : HasCirc next 7000
  alive_iff : ∀ x, |x| ≤ 2 ^ 398 → (alive (written x) = 1 ↔ 0 ≤ x)
  next_eq : ∀ x heads, |x| ≤ 2 ^ 398 → next (written x, heads) = written (rule.next x heads)

theorem nonempty_creditCircuits (rule : SearchRule) {w : ℕ} (hw : w = 400) : Nonempty (CreditCircuits rule w) := by
  have size : 2 ^ w = 2 ^ 400 := by rw [hw]
  obtain ⟨written, value⟩ : ∃ written : ℤ → Str w, ∀ x, (num (written x) : ℤ) = x % 2 ^ 400 :=
    ⟨fun x => bin w (x % 2 ^ 400).toNat, fun x => by rw [num_bin_eq_mod, size]; omega⟩
  let alive (y : Str w) : F2 := if num y < num (written (2 ^ 399)) then 1 else 0
  let gain (heads : Bool) : Str w := written (rule.gain heads)
  have alive_circ : HasCirc alive (4 * w) := (hasCirc_lt w).comp_proj (f := fun y => (y, written (2 ^ 399))) (by fun_prop)
  have gain_circ : HasCirc gain (2 * (1 + 2 * w)) := (HasCirc.table gain).mono (by simp [len_bool, len_fun, len_F2])
  have alive_iff (x : ℤ) (h : |x| ≤ 2 ^ 398) : alive (written x) = 1 ↔ 0 ≤ x := by
    have := value x
    have := value (2 ^ 399)
    rw [abs_le] at h
    simp only [alive, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    omega
  have old : HasCirc (fun p : Str w × Bool => p.1) 0 := IsProj.id.fst.hasCirc
  refine ⟨written, alive, fun p => if alive p.1 = 1 then bin w (num p.1 + num (gain p.2)) else p.1,
    alive_circ.mono (by omega), (HasCirc.ite (alive_circ.comp_proj IsProj.id.fst)
      ((hasCirc_add w).comp (old.prodMk (gain_circ.comp_proj IsProj.id.snd))) old).mono (by count_costs; omega), alive_iff,
    fun x heads h => ?_⟩
  simp only [alive_iff x h, SearchRule.next, gain]
  split_ifs
  · refine num_injective ?_
    have := value x
    have := value (rule.gain heads)
    have := value (x + rule.gain heads)
    rw [num_bin_eq_mod, size]
    omega
  · rfl

variable {rule : SearchRule} {w B N : ℕ} {x y : ℤ} {C : Type}

theorem SearchRule.abs_next_le (x : ℤ) (heads : Bool) : |rule.next x heads| ≤ |x| + 2 ^ 200 := by
  rw [next]
  split_ifs
  · linarith [abs_add_le x (rule.gain heads), rule.gain_le heads]
  · omega

theorem abs_creditAfter_le {toss : Law Bool} (h : y ∈ (creditAfter rule toss B x).support) : |y| ≤ |x| + B * 2 ^ 200 := by
  induction B generalizing x with
  | zero => simp [Finset.mem_singleton.1 (Law.support_pure x ▸ h)]
  | succ B ih =>
    obtain ⟨heads, -, h⟩ := Law.mem_support_bind.1 h
    push_cast
    linarith [ih h, rule.abs_next_le x heads]

namespace CreditCircuits
variable (K : CreditCircuits rule w)

/-- The written credit after `B` tosses. -/
def tosses (toss : Law Bool) (B : ℕ) : Str w → Law (Str w) := repeated (fun y => toss.map fun heads => K.next (y, heads)) B

/-- A step of the search, on a coin and its written credit. -/
def step (draw : Law C) (toss : C → Law Bool) (B : ℕ) (held : C × Str w) : Law (C × Str w) :=
  (K.tosses (toss held.1) B held.2).bind fun y => draw.map fun c =>
    if K.alive y = 1 then (held.1, y) else (c, K.written rule.start)

theorem tosses_eq (toss : Law Bool) (small : |x| + B * 2 ^ 200 ≤ 2 ^ 398) :
    K.tosses toss B (K.written x) = (creditAfter rule toss B x).map K.written := by
  induction B generalizing x with
  | zero => rfl
  | succ B ih =>
    rw [tosses, repeated_succ, creditAfter, Law.map_bind, Law.bind_map]
    refine toss.bind_congr fun heads => ?_
    rw [K.next_eq x heads (by omega)]
    exact ih (by have := rule.abs_next_le x heads; omega)

/-- As long as the credit cannot overflow, these steps are those of the search. -/
theorem steps_eq (draw : Law C) (toss : C → Law Bool) (few : N * B ≤ 2 ^ 150) (c : C)
    (small : |x| + (N * B : ℕ) * 2 ^ 200 ≤ 2 ^ 398) :
    (repeated (K.step draw toss B) N (c, K.written x)).map Prod.fst = searchFrom rule draw toss B N c x := by
  induction N generalizing c x with
  | zero => rfl
  | succ N ih =>
    rw [Nat.succ_mul] at few small
    generalize N * B = rest at *
    rw [repeated_succ, step, K.tosses_eq _ (by omega), searchFrom]
    simp only [Law.map_bind, Law.bind_bind, Law.bind_map]
    refine Law.bind_congr_support _ fun y hy => ?_
    have := abs_creditAfter_le hy
    have := rule.start_le
    simp only [K.alive_iff y (by omega)]
    split_ifs
    · rw [Law.bind_const, ih (by omega) c (by omega)]
    · exact draw.bind_congr fun c => ih (by omega) c (by rw [Nat.abs_cast]; omega)

end CreditCircuits

variable {σ α D : Type} [Store σ] [Bits α] [Bits C] [Bits D] {drawing preparing tossing : Cost}

/-- Each step prepares its coin, tosses it `B` times, and draws a new coin in case it is needed. -/
theorem ReadsOnly.search {draw : σ → α → Law C} {prepare : σ → α × C → D} {toss : σ → D → Law Bool} (rule : SearchRule)
    (hdraw : ReadsOnly draw drawing) (hprepare : ReadsOnly (fun s p => .pure (prepare s p)) preparing)
    (htoss : ReadsOnly toss tossing) (pos : 0 < B) (few : N * B ≤ 2 ^ 150) :
    ReadsOnly (fun s a => search rule (draw s a) (fun c => toss s (prepare s (a, c))) B N)
      (drawing + (preparing + (tossing + .gates 7000).times B + drawing + .gates (5 * len C + 5000)).loop N) := by
  obtain ⟨w, hw⟩ : ∃ w, w = 400 := ⟨_, rfl⟩
  obtain ⟨K⟩ := nonempty_creditCircuits rule hw
  have tosses : ReadsOnly (fun s (p : D × Str w) => K.tosses (toss s p.1) B p.2) ((tossing + .gates 7000).times B) :=
    ((htoss.comp_proj fun p : D × Str w => p.1).map
      (K.next_circ.comp_proj (f := fun p : (D × Str w) × Bool => (p.1.2, p.2)) (by fun_prop))).unrolled B
  have choose : HasCirc (fun p : ((α × C × Str w) × Str w) × C =>
      if K.alive p.1.2 = 1 then (p.1.1.2.1, p.1.2) else (p.2, K.written rule.start)) (1600 + 0 + 0 + 3 * len (C × Str w)) :=
    .ite (K.alive_circ.comp_proj (by fun_prop)) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
  have step := ((hprepare.comp_proj fun p : α × C × Str w => (p.1, p.2.1)).bind (tosses.comp_proj fun p => (p.2, p.1.2.2))).bind
    ((hdraw.comp_proj fun p : (α × C × Str w) × Str w => p.1.1).map choose)
  have short : N < 2 ^ 256 := by have := Nat.le_mul_of_pos_right N pos; omega
  refine (hdraw.bind (((step.loop short ?_).comp_proj fun p : α × C => (p.1, p.2, K.written rule.start)).map_proj
    (·.2.1))).congr fun s a => Law.bind_congr _ fun c => ?_
  · count_costs
    omega
  · refine (K.steps_eq (draw s a) (fun c => toss s (prepare s (a, c))) few c ?_).symm
    have := rule.start_le
    rw [Nat.abs_cast]
    generalize N * B = total at few
    omega

end ConstantNoise
