import LossyFunctions.Hybrids.Observers
import LossyFunctions.Hybrids.Instances
import Shared.Cryptography.OneWay.Losses
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Concentration.Hoeffding

/-!
# Using worst-case hardness

Both reductions end in the same way. An estimate that tells the yes-instances from the no-instances would be repeated
until it is right about every instance.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] [Attackers] {u s : Scale} {α : Type} [Coded α]

/-- Every attacker errs, with probability at least `2 ^ (-u)`, on some instance of size at most `u`. -/
def NoAttackerSolves (u : Scale) {Answer : ℕ → Type} [∀ s, Bits (Answer s)] (right : ∀ s, α → Answer s → Prop) : Prop :=
  ∀ D : ∀ i, Str (u i) → Law (Answer (u i)), Feasible D →
    ∀* i, ∃ a : α, codeLength a ≤ u i ∧ 1 / 2 ^ u i ≤ (D i (input (u i) a)).pr fun y => ¬ right (u i) a y

/-- The decision problem is hard on instances of size `u`. -/
def HardAt (u : Scale) (A : PromiseProblem α) : Prop :=
  NoAttackerSolves u fun _ a (answer : Bool) => (a ∈ A.yes → answer = true) ∧ (a ∈ A.no → answer = false)

omit [Attackers] in
/-- A difference that is not negligible is at least an inverse polynomial. -/
theorem exists_gap {p q : Index → ℝ} (h : ¬ Alike p q) : ∃ f, Poly ⊤ f ∧ ∀* i, 1 < f i * |p i - q i| := by
  simpa only [not_forall, exists_prop, ← Ultrafilter.eventually_not, not_le] using mt Alike.of_bound h

/-- If an estimable number is `p` on all yes-instances of a hard problem and `q` on all no-instances, then `p` and `q`
are alike. -/
theorem HardAt.alike [Nonempty α] {A : PromiseProblem α} (hard : HardAt u A) {φ : ∀ i, Str (u i) → ℝ} (hφ : Estimable s φ) {p q : Index → ℝ}
    (yes : ∀ a : Index → α, (∀* i, a i ∈ A.yes ∧ codeLength (a i) ≤ u i) → Alike (fun i => φ i (input (u i) (a i))) p)
    (no : ∀ a : Index → α, (∀* i, a i ∈ A.no ∧ codeLength (a i) ≤ u i) → Alike (fun i => φ i (input (u i) (a i))) q) :
    Alike p q := by
  by_contra far
  obtain ⟨f, hf, gap⟩ := exists_gap far
  obtain ⟨b, c, B, hB, hb, -, near⟩ := hφ
  -- On either side, the mean of the experiment is within a quarter of the gap of where it should be.
  have close (S : Set α) (r : Index → ℝ)
      (h : ∀ a : Index → α, (∀* i, a i ∈ S ∧ codeLength (a i) ≤ u i) → Alike (fun i => φ i (input (u i) (a i))) r) :=
    uniformly (P := fun i a => a ∈ S ∧ codeLength a ≤ u i)
      (Q := fun i a => (4 * f i : ℕ) * |(B i (input (u i) a)).ex (fun y => num y) - c i - r i| ≤ 1)
      fun a ha => ((near _).alike.symm.trans (h a ha)).bound (fun i => 4 * f i) (by small)
  -- So repeat it, and see whether the average is near `p`.
  obtain ⟨M, hM, M_eq⟩ : ∃ M : Index → ℕ, Poly ⊤ M ∧ ∀ i, M i = 8 * f i ^ 2 * (2 ^ b i) ^ 2 * (u i + 2) :=
    ⟨fun i => 8 * f i ^ 2 * (2 ^ b i) ^ 2 * (u i + 2), by small, fun _ => rfl⟩
  have lengths := hB.dom.prod hB.cod
  obtain ⟨test, htest, test_iff⟩ : ∃ test : ∀ i, (Fin (M i) → Str (b i)) → Prop, Small ⊤ test ∧
      ∀ i y, test i y ↔ 2 * f i * |(∑ j, (num (y j) : ℝ)) / M i - c i - p i| ≤ 1 := by
    obtain ⟨table, table_iff⟩ : ∃ table : ∀ i, Fin (M i * 2 ^ b i + 1) → Prop,
      ∀ i v, table i v ↔ 2 * f i * |(v.val : ℝ) / M i - c i - p i| ≤ 1 := ⟨_, fun _ _ => Iff.rfl⟩
    refine ⟨fun i y => ∃ v, table i v ∧ v.val = ∑ j, num (y j), by small, fun i y => ⟨fun ⟨v, h, e⟩ => ?_, fun h => ?_⟩⟩
    · simpa [table_iff, e] using h
    · refine ⟨⟨∑ j, num (y j), Nat.lt_succ_of_le ?_⟩, by simpa [table_iff] using h, rfl⟩
      exact (Finset.sum_le_sum fun j _ => (num_lt (y j)).le).trans (by simp)
  classical
  have errs := hard _ ((Attackers.iid hB hM).map (f := fun i _ y => decide (test i y)) (by small))
  obtain ⟨i, ⟨a, short, wrong⟩, gap, yes, no⟩ := (errs.and (gap.and ((close _ _ yes).and (close _ _ no)))).exists
  have pos : (0 : ℝ) < f i := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by rw [h] at gap; norm_num at gap)
  have rare := Law.hoeffding_mean (μ := B i (input (u i) a)) (ι := Fin (M i)) (X := fun y => num y) (l := 0) (u := 2 ^ b i)
    (ε := 1 / (4 * f i)) (fun y => ⟨Nat.cast_nonneg _, by exact_mod_cast (num_lt y).le⟩) (by positivity)
  rw [Fintype.card_fin] at rare
  have tail := exp_neg_le_one_div_two_pow (k := u i + 2) (x := 2 * M i * (1 / (4 * f i)) ^ 2 / (2 ^ b i - 0) ^ 2)
    (le_of_eq (by rw [M_eq, sub_zero]; push_cast; field_simp; ring))
  rw [Law.pr_map] at wrong
  refine absurd ((wrong.trans (Law.pr_mono _ fun y => ?_)).trans rare) (not_le.2 ?_)
  · refine fun h => not_lt.1 fun good => h ?_
    rw [lt_div_iff₀ (by positivity)] at good
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, test_iff]
    generalize (∑ j, (num (y j) : ℝ)) / M i = average at *
    have yes := fun h => yes a ⟨h, short⟩
    have no := fun h => no a ⟨h, short⟩
    generalize (B i (input (u i) a)).ex (fun y => num y) = mean at *
    push_cast at yes no
    have triangle (r : ℝ) := mul_le_mul_of_nonneg_left (abs_sub_le (average - c i) (mean - c i) r) pos.le
    simp only [sub_sub_sub_cancel_right] at triangle
    have split := mul_le_mul_of_nonneg_left (abs_sub_le (p i) (average - c i) (q i)) pos.le
    rw [abs_sub_comm (p i) (average - c i)] at split
    exact ⟨fun h => by linarith [yes h, triangle (p i)], fun h _ => by linarith [no h, triangle (q i)]⟩
  · have : (0 : ℝ) < 1 / 2 ^ u i := by positivity
    have : (1 : ℝ) / 2 ^ (u i + 2) = 1 / 2 ^ u i / 4 := by rw [pow_add, div_div]; norm_num
    linarith

omit [Attackers] in
/-- From polynomially many candidates, a small circuit picks one that passes a check. -/
theorem exists_small_pick {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] {check : ∀ i, X i → Y i → Prop}
    (hcheck : Small₂ s check) {M : Index → ℕ} (hM : Poly s M) : ∃ pick : ∀ i, X i → (Fin (M i + 1) → Y i) → Y i,
      Small₂ s pick ∧ ∀ i x y j, check i x (y j) → check i x (pick i x y) := by
  classical
  let step (i) (j : ℕ) (p : (X i × (Fin (M i + 1) → Y i)) × Y i) := if check i p.1.1 p.2 then p.2 else p.1.2 (Fin.ofNat _ j)
  let state (i) (j : ℕ) (p : X i × (Fin (M i + 1) → Y i)) : Y i := j.rec (p.2 0) fun j y => step i j (p, y)
  refine ⟨fun i x y => state i (M i + 1) (x, y), Small.loop (m := fun i => M i + 1) state step (by small)
    (show Small s fun i (p : X i × (Fin (M i + 1) → Y i)) => p.2 0 by small) (fun j _ => by dsimp only [step]; small)
    fun _ _ _ _ => rfl, fun i x y j good => ?_⟩
  suffices ∀ n, j.val < n → check i x (state i n (x, y)) from this _ j.2
  intro n lt
  induction n with
  | zero => omega
  | succ n ih =>
    show check i x (if check i x (state i n (x, y)) then state i n (x, y) else y (Fin.ofNat _ n))
    split_ifs with h
    · exact h
    · obtain rfl : j.val = n := by_contra fun ne => h (ih (by omega))
      rwa [Fin.ofNat_val_eq_self]

/-- A search for an answer that can be checked has a negligible chance of success on some instance of a hard problem. -/
theorem NoAttackerSolves.alike [Nonempty α] {Answer : ℕ → Type} [∀ s, Bits (Answer s)] [∀ s, Data (Answer s)]
    {right : ∀ s, α → Answer s → Prop} (hard : NoAttackerSolves u right) (promise : α → Prop)
    {D : ∀ i, Str (u i) → Law (Answer (u i))} (hD : Feasible D) {check : ∀ i, Str (u i) → Answer (u i) → Prop}
    (hcheck : Small₂ ⊤ check)
    (sound : ∀* i, ∀ a y, codeLength a ≤ u i → (promise a → check i (input (u i) a) y) → right (u i) a y) {p : Index → ℝ}
    (success : ∀ a : Index → α, (∀* i, promise (a i) ∧ codeLength (a i) ≤ u i) →
      Alike (fun i => (D i (input (u i) (a i))).pr (check i (input (u i) (a i)))) (fun _ => 0) → Alike p fun _ => 0) :
    Alike p fun _ => 0 := by
  classical
  by_contra far
  let chance (i) (a : α) := (D i (input (u i) a)).pr (check i (input (u i) a))
  -- The hardest instance is solved with noticeable probability, and so are all the others.
  obtain ⟨f, hf, often⟩ : ∃ f, Poly ⊤ f ∧ ∀* i, ∀ a, promise a ∧ codeLength a ≤ u i → 1 ≤ f i * chance i a := by
    have hardest (i) : ∃ a : α, ∀ a', promise a' ∧ codeLength a' ≤ u i →
        (promise a ∧ codeLength a ≤ u i) ∧ chance i a ≤ chance i a' := by
      obtain ⟨S, -, mem⟩ := exists_instances α (u i)
      have mem (a) : promise a ∧ codeLength a ≤ u i ↔ a ∈ S.filter promise := by simp [mem, and_comm]
      simp only [mem]
      rcases (S.filter promise).eq_empty_or_nonempty with empty | some
      · exact ⟨Classical.arbitrary _, by simp [empty]⟩
      · exact (Finset.exists_min_image _ (chance i) some).imp fun a h a' ha' => ⟨h.1, h.2 a' ha'⟩
    choose a ha using hardest
    rcases large.em fun i => promise (a i) ∧ codeLength (a i) ≤ u i with some | none
    · obtain ⟨f, hf, gap⟩ := exists_gap fun h => far (success a some h)
      refine ⟨f, hf, gap.mono fun i gap a' ha' => ?_⟩
      rw [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _)] at gap
      exact gap.le.trans (mul_le_mul_of_nonneg_left (ha i a' ha').2 (Nat.cast_nonneg _))
    · exact ⟨_, .const 0, none.mono fun i h a' ha' => absurd (ha i a' ha').1 h⟩
  obtain ⟨pick, hpick, picks⟩ := exists_small_pick hcheck (M := fun i => f i * (u i + 1)) (by small)
  have errs := hard _ ((Attackers.iid (m := fun i => f i * (u i + 1) + 1) hD (by small)).map hpick)
  obtain ⟨i, ⟨a, short, wrong⟩, often, sound⟩ := (errs.and (often.and sound)).exists
  have pos : (0 : ℝ) < 1 / 2 ^ u i := by positivity
  rw [Law.pr_map] at wrong
  by_cases ha : promise a
  swap
  · rw [Law.pr_eq_zero _ fun y h => h (sound a _ short fun h => absurd h ha)] at wrong
    linarith
  have misses := wrong.trans (Law.pr_mono _ (E' := fun y => ∀ j, ¬ check i (input (u i) a) (y j))
    fun y h j good => h (sound a _ short fun _ => picks i _ y j good))
  rw [Law.pr_iid_forall _ fun y => ¬ check i (input (u i) a) y, Law.pr_not, Fintype.card_fin] at misses
  have tail : (1 - chance i a) ^ (f i * (u i + 1) + 1) ≤ 1 / 2 ^ (u i + 1) := by
    refine (Real.one_sub_pow_le_exp_neg_mul (x := chance i a) (Law.pr_le_one _ _) _).trans
      (exp_neg_le_one_div_two_pow ?_)
    have := mul_le_mul_of_nonneg_left (often a ⟨ha, short⟩) (Nat.cast_nonneg (α := ℝ) (u i + 1))
    have : 0 ≤ chance i a := Law.pr_nonneg _ _
    push_cast at *
    linarith
  rw [pow_succ 2, ← div_div] at tail
  linarith [misses.trans tail]

omit [Attackers] in
/-- **A universal circuit.** If a circuit is computed in polynomial time from an instance and from `s`, then one small
circuit evaluates it, given the instance. -/
theorem exists_universal (circuit : α × ℕ → AnyCircuit) (h : PolyTime circuit) (le : u ≤ s) :
    ∃ (m : Index → ℕ) (inputs : ∀ i, Str (u i) → ℕ) (U : ∀ i, Str (u i) → Str (m i) → Str (m i)),
      SmallNat s inputs ∧ Small₂ s U ∧ ∀ i a, codeLength a ≤ u i →
        (circuit (a, s i)).1 ≤ m i ∧ (circuit (a, s i)).2.1 ≤ m i ∧ inputs i (input (u i) a) = (circuit (a, s i)).1 ∧
        ∀ x, U i (input (u i) a) x = fit (m i) ((circuit (a, s i)).run (fit _ x)) := by
  have h := h.ptime
  have hin : PTime enc fun p => (circuit p).1 := PTree.fst h
  have hout : PTime enc fun p => (circuit p).2.1 := (PTree.snd h).fst
  obtain ⟨c, hc⟩ := (by ptime : PTime enc fun p => (circuit p).1 + (circuit p).2.1).pbound
  obtain ⟨m, hm, fits⟩ : ∃ m : ℕ × ℕ → ℕ, PTime enc m ∧
      ∀ a p, codeLength a ≤ p.1 → (circuit (a, p.2)).1 + (circuit (a, p.2)).2.1 ≤ m p :=
    ⟨fun p => (p.1 + codeLength p.2 + 2) ^ c, by ptime, fun a p short => (hc _).trans (Nat.pow_le_pow_left (by
      rw [codeLength_eq] at short ⊢
      show (Complexity.Tree.node (enc a) (enc p.2)).size + 1 ≤ _
      simp only [Tree.size]
      omega) c)⟩
  have given : PTime (ext enc fun p => α × Str (m p)) fun q => circuit (q.2.1, q.1.2) :=
    h.pull (fun q : Σ p, α × Str (m p) => (q.2.1, q.1.2))
      (by ptime : PTime (ext enc fun p => α × Str (m p)) fun q => (q.2.1, q.1.2))
  obtain ⟨U, hU, runs⟩ := exists_on_inputs (e := enc) (u := Prod.fst) (by ptime) hm hm
    (f := fun p a x => fit (m p) ((circuit (a, p.2)).run (fit _ x))) (by unfold AnyCircuit.run; ptime)
  obtain ⟨V, hV, counts⟩ := exists_on_inputs (e := enc) (u := Prod.fst) (by ptime) hm hm
    (f := fun p a _ => bin (m p) (circuit (a, p.2)).1) (by ptime)
  have size : Poly s fun i => (enc (u i, s i)).size := (Poly.scale le).size_nat.size_node (Poly.scale le_rfl).size_nat
  have hU := Small.of_ptime (f := U) hU (by ptime) (by ptime) _ size
  have hV := Small.of_ptime (f := V) hV (by ptime) (by ptime) _ size
  refine ⟨fun i => m (u i, s i), fun i z => num (V (u i, s i) (z, 0)), fun i z x => U (u i, s i) (z, x),
    .num (hV.comp ((Small.id hV.dom.left).pair (.const _ hV.dom.left hV.dom.right))), hU, fun i a short => ?_⟩
  have := fits a (u i, s i) short
  refine ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this, ?_, fun x => runs (u i, s i) a x short⟩
  exact (congrArg num (counts (u i, s i) a 0 short)).trans
    (num_bin (((Nat.le_add_right _ _).trans this).trans_lt Nat.lt_two_pow_self))

end LossyFunctions
