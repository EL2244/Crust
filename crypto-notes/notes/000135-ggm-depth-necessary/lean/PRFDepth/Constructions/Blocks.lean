import PRFDepth.Constructions.Iteration
import PRFDepth.Constructions.Leaves
/-!
# Feeding the generator its own output, on short blocks

The seed is cut into blocks of `b` bits. A generator that adds one bit doubles each of them in `b` rounds, side by side.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared Filter Function

/-! ## Two hybrid arguments -/

/-- Over the blocks. In the hybrid `i`, the first `i` of them are uniform. -/
theorem gap_iid_le {K U : Type} [Finite K] [Nonempty K] [Finite U] [Nonempty U] (g : K → U) {B : ℕ}
    (D : (Fin B → U) → Bool) {ε : ℝ}
    (steps : ∀ i < B, ((unif (Fin B → K × U)).ex fun coins => gap (law g) (unif U) fun y =>
      D fun t => if t.val = i then y else if t.val < i then (coins t).2 else g (coins t).1) ≤ ε) :
    gap ((law g).iid (Fin B)) ((unif U).iid (Fin B)) D ≤ B * ε := by
  let mix (i : ℕ) (coins : Fin B → K × U) (t : Fin B) := if t.val < i then (coins t).2 else g (coins t).1
  let H (i : ℕ) := (law (mix i)).ex fun ys => indicator (D ys)
  have step (i : ℕ) (hi : i < B) : H i - H (i + 1) ≤ ε := by
    have redraw (j : ℕ) : H j = (unif _).ex fun coins => (unif _).ex fun c =>
        indicator (D (mix j (update coins ⟨i, hi⟩ c))) := by
      simp only [H]
      rw [ex_law, unif_pi, Law.ex_pi_update _ ⟨i, hi⟩]
    have before (coins c) : mix i (update coins ⟨i, hi⟩ c) = fun t => if t.val = i then g c.1 else mix i coins t := by
      funext t; simp only [mix, update_apply]; grind
    have after (coins c) : mix (i + 1) (update coins ⟨i, hi⟩ c) = fun t => if t.val = i then c.2 else mix i coins t := by
      funext t; simp only [mix, update_apply]; grind
    refine le_of_eq_of_le ?_ (steps i hi)
    simp only [redraw, before, after]
    simp only [mix, gap_eq, Law.ex_sub, ex_law, unif_prod, Law.ex_bind, Law.ex_map, Law.ex_const]
  have first := law_pi_eq_pi fun (_ : Fin B) (c : K × U) => g c.1
  have last := law_pi_eq_pi fun (_ : Fin B) (c : K × U) => c.2
  rw [law_fst] at first
  rw [law_snd fun y => y, law_id] at last
  calc _ = H 0 - H B := by
        simp only [H, gap_eq, mix, Nat.not_lt_zero, Fin.is_lt, ite_true, ite_false, first, last, Law.iid]
    _ = ∑ i ∈ .range B, (H i - H (i + 1)) := (Finset.sum_range_sub' ..).symm
    _ ≤ ∑ _i ∈ .range B, ε := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = _ := by simp

/-- Over the rounds, for a test that makes a random choice `z`. -/
theorem gap_feed_le (f : Oracle (· + 1)) {b : ℕ} {Z : Type} (ζ : Law Z) (D : Z → Str (b + b) → Bool) {ε : ℝ}
    (steps : ∀ j < b, ∀ k ≥ b, (ζ.ex fun z => gap (law (f.at k)) (unif _) fun y =>
      D z (feed _ f j (clip _ ⟨k + 1, y⟩))) ≤ ε) :
    (ζ.ex fun z => gap (law fun s : Str b => feed _ f b (clip _ ⟨b, s⟩)) (unif _) (D z)) ≤ b * ε := by
  let hybrid (j k : ℕ) := ζ.ex fun z => (unif (Str k)).pr fun s => D z (feed _ f j (clip _ ⟨k, s⟩)) = true
  have chain (j : ℕ) : j ≤ b → ∀ k ≥ b, k + j = b + b → hybrid j k - hybrid 0 (b + b) ≤ j * ε := by
    induction j with
    | zero => rintro - k - (rfl : k = _); simp
    | succ j ih =>
      intro hj k hk ends
      have fits (s : Str k) : clip (b + b) ⟨k, s⟩ = ⟨⟨k, s⟩, (by omega : k ≤ b + b)⟩ := dite_eq_left _
      have step : hybrid (j + 1) k - hybrid j (k + 1) ≤ ε := by
        simp only [hybrid, fits, ← Law.ex_sub]
        exact steps j hj k hk
      push_cast
      linarith [ih (by omega) (k + 1) (by omega) (by omega)]
  refine le_of_eq_of_le ?_ (chain b le_rfl b le_rfl rfl)
  have same (s : Str (b + b)) : feed (b + b) f 0 (clip (b + b) ⟨b + b, s⟩) = s := by
    rw [clip, dite_eq_left le_rfl]
    exact funext fun i => dite_eq_left i.2
  simp only [hybrid, same, ← Law.ex_sub]
  rfl

/-! ## The generator -/

variable {b : ℕ → ℕ}

/-- Each block of `b n` bits is fed to the generator `b n` times. -/
abbrev doubledBlocks (b : ℕ → ℕ) : Construction (· + 1) :=
  .generator (fun n => n / b n * (b n + b n)) fun n f seed =>
    concat fun t : Fin (n / b n) => feed _ f (b n) (clip _ ⟨b n, block (b n) seed t⟩)

theorem doubledBlocks_runsInPolyTime (hb : PolyTime b) : (doubledBlocks b).RunsInPolyTime b := by
  have hb' : PTime enc fun x : Σ n, Str n × Unit => b x.1 := hb.call PTime.self.sigmaFst
  have hM : PTime enc fun x : Σ n, Str n × Unit => b x.1 + b x.1 := by ptime
  have small := bounded_upTo hM
  refine Construction.runsInPolyTime_of_states (fun x => Fin (x.1 / b x.1) → UpTo (b x.1 + b x.1))
    (fun x t => clip _ ⟨b x.1, block (b x.1) x.2.1 t⟩) (fun _ s => List.ofFn fun t => (s t).1)
    (fun _ s round t => clip _ (round.1.getD t (s t).1))
    (fun x s => ⟨_, concat fun t (i : Fin (b x.1 + b x.1)) => orZero (s t).1.2 i⟩)
    (fun ⟨n, seed, _⟩ f => congrArg (Sigma.mk _) (congrArg concat (funext fun t => ?correct))) hb ?_ ?_ ?_ ?_ ?_
  case correct =>
    refine congrArg (fun (p : UpTo (b n + b n)) (i : Fin (b n + b n)) => orZero p.1.2 i) ?_
    refine (List.foldl_hom (fun s : Fin (n / b n) → UpTo (b n + b n) => s t)
      (g₂ := fun p _ => clip _ (f.answer p.1)) fun s i => ?_).symm.trans
      ((List.foldl_const (fun p => clip _ (f.answer p.1)) ..).trans (by rw [List.length_range]))
    exact congrArg (clip _) (by simp)
  all_goals dsimp only; ptime

/-- The advantage against the generator at `k` of the test that applies it `j` more times, puts the result in the block `i`,
fills the other blocks with the help of its coins, and asks the adversary at `n`. -/
def blockStep (w : (doubledBlocks b).prgGame.World) (n i j k : ℕ)
    (coins : Fin (n / b n) → Str (b n) × Str (b n + b n)) : ℝ :=
  w.advantage k fun y => w.adversary n ((), concat fun t : Fin (n / b n) =>
    if t.val = i then feed _ w.oracle j (clip _ ⟨k + 1, y⟩)
    else if t.val < i then (coins t).2 else feed _ w.oracle (b n) (clip _ ⟨b n, (coins t).1⟩))

theorem exploits_blockStep {α : Type} {e : α → Tree} {w : α → (doubledBlocks b).prgGame.World} {n i j k : α → ℕ}
    (hn : PTime e n) (hi : PTime e i) (hj : PTime e j) (hk : PTime e k) (hb : PTime e fun a => b (n a)) :
    Exploits e (fun a => (unif _).ex fun coins => blockStep (w a) (n a) (i a) (j a) (k a) coins ^ 2) w k := by
  refine .ex (.square _ (by ptime) (by ptime) ?_)
  refine otime_let (fun q => Str (b (n q.1.1) + b (n q.1.1)))
    (fun q => feed _ (w q.1.1).oracle (j q.1.1) (clip _ ⟨k q.1.1 + 1, q.2⟩))
    (fun ⟨⟨a, coins⟩, _⟩ u => (w a).adversary (n a) ((), concat fun t : Fin (n a / b (n a)) =>
      if t.val = i a then u
      else if t.val < i a then (coins t).2 else feed _ (w a).oracle (b (n a)) (clip _ ⟨b (n a), (coins t).1⟩)))
    (otime_feed (by fun_prop) (by ptime) (by ptime) (by ptime)) ?_
  refine otime_let (fun q => Fin (n q.1.1.1 / b (n q.1.1.1)) → Str (b (n q.1.1.1) + b (n q.1.1.1)))
    (fun q t => feed _ (w q.1.1.1).oracle (b (n q.1.1.1)) (clip _ ⟨b (n q.1.1.1), (q.1.1.2 t).1⟩))
    (fun ⟨⟨⟨a, coins⟩, _⟩, u⟩ real => (w a).adversary (n a) ((), concat fun t : Fin (n a / b (n a)) =>
      if t.val = i a then u else if t.val < i a then (coins t).2 else real t))
    (otime_table (by ptime) (by ptime) (otime_feed (by fun_prop) (by ptime) (by ptime) (by ptime)))
    (otime_adversary (by ptime) (by ptime))

theorem doubledBlocks_advantage_le {w : (doubledBlocks b).prgGame.World} {n : ℕ} {ε : ℝ}
    (steps : ∀ i < n / b n, ∀ j < b n, ∀ k ≥ b n, (unif _).ex (blockStep w n i j k) ≤ ε) :
    (doubledBlocks b).prgGame.advantage w.oracle n (w.adversary n) ≤ (n / b n : ℕ) * (b n * ε) := by
  let g (s : Str (b n)) : Str (b n + b n) := feed _ w.oracle (b n) (clip _ ⟨b n, s⟩)
  refine le_of_eq_of_le ((gap_without_public_string ..).trans ?_)
    (gap_iid_le g (fun ys : Fin (n / b n) → _ => w.adversary n ((), concat ys)) fun i hi =>
      gap_feed_le w.oracle _ (fun (coins : Fin (n / b n) → Str (b n) × Str (b n + b n)) u =>
        w.adversary n ((), concat fun t => if t.val = i then u else if t.val < i then (coins t).2 else g (coins t).1))
        (steps i hi))
  have blocks : (law fun (seed : Str n) (t : Fin (n / b n)) => block (b n) seed t) = unif _ :=
    (law_comp (law_apply (K := fun _ : Unit => Str n) ()) fun seed (t : Fin (n / b n)) => block (b n) seed t).symm.trans
      (law_blocks (Nat.div_mul_le_self n (b n)) (fun t => ((), t)) fun _ _ => congrArg Prod.snd)
  simp only [gap, Law.iid, ← law_pi_eq_pi, ← unif_pi, pr_law]
  rw [← pr_unif_comp blocks, ← pr_unif_comp (law_bijective concat.bijective)]
  rfl

/-- At the length `k`, the reduction guesses a parameter `n`, a block `i` and a step `j`. -/
theorem doubledBlocks_isPRG (hb : PolyTime b) {d : ℕ} (long : ∀ n, n ≤ (2 * b n) ^ d) (c : ℕ) :
    (doubledBlocks b).prgGame.ReducesWith enc c := by
  have hk := (doubledBlocks b).prgGame.inWorlds (advice := enc) (P := fun k => k) PTime.self
  let term (w : (doubledBlocks b).prgGame.World) (n i j k : ℕ) := (unif _).ex fun coins => blockStep w n i j k coins ^ 2
  have nonneg (w n i j k) : 0 ≤ term w n i j k := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  refine ⟨fun a => ∑ n ∈ .range ((2 * a.2) ^ d + 1), ∑ i ∈ .range n, ∑ j ∈ .range n, term a.1 n i j a.2,
    .sum (.sum (.sum ?_ ?_) ?_) ?_, fun w useless breaks => breaks ?_⟩
  · exact exploits_blockStep (by ptime) (by ptime) (by ptime) (by ptime) (hb.call (by ptime))
  · ptime
  · ptime
  · ptime
  obtain ⟨K, small⟩ := eventually_atTop.1 (eventually_lt_of_negligible
    (useless.poly_mul (m := fun k => ((2 * k) ^ d) ^ ((2 + c) * 2)) (by fun_prop)) one_pos)
  filter_upwards [eventually_gt_atTop ((2 * K) ^ d), eventually_ge_atTop 2] with n large two
  have pos : (0 : ℝ) < n := by positivity
  refine not_le.2 ((doubledBlocks_advantage_le (ε := 1 / n ^ (2 + c)) fun i hi j hj k hk => ?_).trans_lt ?_)
  · have near : n ≤ (2 * k) ^ d := (long n).trans (by gcongr)
    have far : K ≤ k := by
      by_contra short
      exact large.not_ge (near.trans (by gcongr; omega))
    have fits : n / b n * b n ≤ n := Nat.div_mul_le_self ..
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have le : term w n i j k ≤ ∑ n ∈ .range ((2 * k) ^ d + 1), ∑ i ∈ .range n, ∑ j ∈ .range n, term w n i j k :=
      calc _ ≤ ∑ j ∈ .range n, term w n i j k :=
          Finset.single_le_sum (f := (term w n i · k)) (fun _ _ => nonneg ..) (Finset.mem_range.2 (by nlinarith))
        _ ≤ ∑ i ∈ .range n, ∑ j ∈ .range n, term w n i j k :=
          Finset.single_le_sum (f := fun i => ∑ j ∈ .range n, term w n i j k)
            (fun _ _ => Finset.sum_nonneg fun _ _ => nonneg ..) (Finset.mem_range.2 (by nlinarith))
        _ ≤ _ := Finset.single_le_sum (f := fun n => ∑ i ∈ .range n, ∑ j ∈ .range n, term w n i j k)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nonneg ..)
            (Finset.mem_range.2 (Nat.lt_succ_of_le near))
    refine (Law.ex_sq_le ..).trans (le.trans ?_)
    rw [one_div_pow, ← pow_mul, le_div_iff₀' (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ((nonneg ..).trans le)) (small k far).le
    exact_mod_cast Nat.pow_le_pow_left near _
  · have fits : ((n / b n : ℕ) * b n : ℝ) < n ^ 2 := by
      exact_mod_cast (Nat.div_mul_le_self n (b n)).trans_lt (by nlinarith)
    rw [← mul_assoc, pow_add, ← one_div_mul_one_div, ← mul_assoc, mul_one_div _ ((n : ℝ) ^ 2)]
    exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).2 fits)

end PRFDepth
