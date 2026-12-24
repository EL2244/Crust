import Shared.Cryptography.Ideal.Simulation
import WhiteBox.Background.Limit
import WhiteBox.Background.Machines
import WhiteBox.Background.Settings

/-!
# From an ideal model to one fixed oracle

An ideal model has a random oracle for each security parameter. If a game is hard on average for all adversaries with few
queries, then one outcome of these oracles makes it hard for all polynomial-time machines, since there are only countably
many of these. The machines may have a further oracle that is fixed in advance.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Function Shared

variable {Ω Q X Y : ℕ → Type} [∀ t, Finite (Ω t)] [∀ t, Nonempty (Ω t)] [∀ t, Coded (Q t)] [∀ t, Coded (X t)]
  [∀ t, Coded (Y t)] [∀ t, Nonempty (Y t)]

/-! ## One oracle for all security parameters -/

/-- The oracle that answers the question `(t, x)` with the bit `F t x`. -/
def oracleOf (F : ∀ t, Q t → F2) : Oracle := extend encode (fun x : Σ t, Q t => decide (F x.1 x.2 = 1)) fun _ => false

theorem oracleOf_encode (F : ∀ t, Q t → F2) (x : Σ t, Q t) : oracleOf F (encode x) = decide (F x.1 x.2 = 1) :=
  encode_injective.extend_apply ..

theorem time_oracleOf (F : ∀ t, Q t → F2) : Time (ext enc Q) (fun x => F x.1 x.2) (.of (oracleOf F)) :=
  (Time.name (e := ext enc Q) _ (fun _ b => if b = true then (1 : F2) else 0)
    (.ask (oracleOf F) (PTime.self (α := Σ t, Q t)).encode) (.of_ptime (by ptime))).congr fun x => by
      simpa only [oracleOf_encode, decide_eq_true_eq] using F2.eq_ite (F x.1 x.2)

/-- If the other security parameters are fixed, then a question to the oracle is at most one question about `t`. -/
theorem hasQueries_oracleOf (F : ∀ t, Q t → F2) (t : ℕ) (z : BitString) :
    HasQueries (fun f => oracleOf (update F t f) z) 1 := by
  by_cases valid : ∃ x : Σ t, Q t, encode x = z
  · obtain ⟨⟨t', x⟩, rfl⟩ := valid
    simp only [oracleOf_encode]
    obtain rfl | other := eq_or_ne t' t
    · simpa only [update_self] using (HasQueries.query x).map fun b : F2 => decide (b = 1)
    · simpa only [update_of_ne other] using HasQueries.const (decide (F t' x = 1))
  · exact (HasQueries.const false).congr fun f => (extend_apply' _ (fun _ => false) z valid).symm

/-- Each answer depends on at most one security parameter. -/
theorem isLocallyConstant_oracleOf {Z : Type} [TopologicalSpace Z] {F : Z → ∀ t, Q t → F2}
    (hF : ∀ t, IsLocallyConstant (F · t)) (z : BitString) : IsLocallyConstant fun ω => oracleOf (F ω) z := by
  by_cases valid : ∃ x : Σ t, Q t, encode x = z
  · obtain ⟨x, rfl⟩ := valid
    simp only [oracleOf_encode]
    exact (hF x.1).comp fun f => decide (f x.2 = 1)
  · simp only [oracleOf, extend_apply' _ _ z valid]
    exact .const false

/-- A second oracle that is fixed costs no questions. -/
theorem hasQueries_join (F : ∀ t, Q t → F2) (B : Oracle) (t : ℕ) :
    ∀ z, HasQueries (fun f => (oracleOf (update F t f)).join B z) 1
  | [] => .const false
  | false :: z => hasQueries_oracleOf F t z
  | true :: z => .const (B z)

theorem isLocallyConstant_join {Z : Type} [TopologicalSpace Z] {F : Z → ∀ t, Q t → F2}
    (hF : ∀ t, IsLocallyConstant (F · t)) (B : Oracle) : ∀ z, IsLocallyConstant fun ω => (oracleOf (F ω)).join B z
  | [] => .const false
  | false :: z => isLocallyConstant_oracleOf hF z
  | true :: z => .const (B z)

omit [∀ t, Nonempty (Y t)] in
/-- A second copy of an oracle is no better than any other oracle. -/
theorem PPTWith.of_join_self {O : Oracle} {A : ∀ t, X t → Law (Y t)} (h : PPTWith (O.join O) A) (B : Oracle) :
    PPTWith (O.join B) A := by
  have reduces : (O.join O).ReducesTo (O.join B) :=
    Oracle.reducesTo_of_ptime (fun z => if z = [] then [] else false :: z.tail) (by ptime)
      (by rintro (_ | ⟨_ | _, _⟩) <;> rfl)
  obtain ⟨coins, f, few, efficient, laws⟩ := h
  exact ⟨coins, f, few, efficientWith_iff.2 ((efficientWith_iff.1 efficient).mono (Power.of_le_of reduces)), laws⟩

/-! ## Choosing the outcomes -/

/-- Countably many continuous functions of the outcomes `ω t` can be made negligible at once, if at each `t` they are small
on average over `ω t`. -/
theorem exists_outcomes_negligible [∀ t, TopologicalSpace (Ω t)] {I : Type} [Countable I] (φ : I → ℕ → (∀ t, Ω t) → ℝ)
    (continuous : ∀ i t, Continuous (φ i t))
    (small : ∀ i, ∃ ε, Negligible ε ∧ ∀ t ω, ((unif (Ω t)).ex fun w => |φ i t (update ω t w)|) ≤ ε t) :
    ∃ ω, ∀ i, Negligible fun t => φ i t ω := by
  let pad {N : ℕ} (ω : ∀ t : Fin N, Ω t) (t : ℕ) : Ω t := if h : t < N then ω ⟨t, h⟩ else Classical.ofNonempty
  refine exists_forall_negligible (fun N => (Law.pi fun t : Fin N => unif (Ω t)).map pad) φ continuous
    fun i => (small i).imp fun ε h => ⟨h.1, fun t => ?_⟩
  filter_upwards [eventually_gt_atTop t] with N lt
  rw [Law.ex_map, Law.ex_pi_update _ ⟨t, lt⟩]
  refine Law.ex_le_const _ fun ω => le_trans (Law.ex_congr _ fun w => ?_).le (h.2 t (pad ω))
  refine congrArg (|φ i t ·|) (funext fun t' => ?_)
  obtain rfl | other := eq_or_ne t' t
  · simp [pad, lt]
  · simp [pad, other]

/-- Whatever the oracle, each adversary is one of countably many random decision trees of polynomial depth. -/
theorem exists_countable_adversaries (short : Bounded enc X) :
    ∃ (I : Type) (_ : Countable I) (trees : I → ∀ t, Law (X t → QueryAlg BitString Bool (Y t))),
      (∀ i, ∃ q, PolyBounded q ∧ ∀ t, ∀ a ∈ (trees i t).support, ∀ x, (a x).AtMost (q t)) ∧
      ∀ O (A : ∀ t, X t → Law (Y t)), PPTWith O A → ∃ i, ∀ t x, A t x = (trees i t).map fun a => (a x).run O := by
  refine ⟨Machine × {coins : ℕ → ℕ // PolyTime coins}, inferInstance,
    fun i t => law fun (ρ : Str (i.2.1 t)) x => i.1.tree (Y t) t (x, ρ), ?_, ?_⟩
  · rintro ⟨M, coins, few⟩
    have := few.ptime
    obtain ⟨q, polynomial, cheap⟩ := M.exists_cost (X := fun t => X t × Str (coins t)) Y (short.prod (by ptime))
    refine ⟨q, polynomial, fun t a ha x => ?_⟩
    obtain ⟨ρ, rfl⟩ := mem_support_law.1 ha
    exact QueryAlg.atMost_iff_costsAtMost.2 ((cheap t (x, ρ)).of_le (fun _ => Nat.le_add_left ..) le_rfl)
  · rintro O A ⟨coins, f, few, efficient, laws⟩
    obtain ⟨M, computes⟩ := efficient.exists_tree
    exact ⟨(M, ⟨coins, few⟩), fun t x => (laws t x).trans (law_congr fun ρ => (computes t (x, ρ)).symm)⟩

/-- **One oracle.** At each `t`, an outcome `w` fixes the answers of the oracle and a game, in which the adversary has to
find `y` from `x`. One more quantity that is negligible on average, the `defect`, can be kept negligible as well. -/
theorem exists_hard_outcomes (answer : ∀ t, Ω t → Q t → F2) (game : ∀ t, Ω t → Law (X t × Y t)) (defect : ∀ t, Ω t → ℝ)
    (B : Oracle) (short : Bounded enc X) (rare : Negligible fun t => (unif (Ω t)).ex fun w => |defect t w|)
    (hard : ∀ q, PolyBounded q → ∃ ε, Negligible ε ∧ ∀ t (A : X t → QueryAlg (Q t) F2 (Y t)), (∀ x, (A x).AtMost (q t)) →
      ((unif (Ω t)).ex fun w => (game t w).pr fun z => (A z.1).run (answer t w) = z.2) ≤ ε t) :
    ∃ ω : ∀ t, Ω t, (Negligible fun t => defect t (ω t)) ∧
      ∀ A, PPTWith ((oracleOf fun t => answer t (ω t)).join B) A → Negligible fun t => success (A t) (game t (ω t)) := by
  obtain ⟨I, _, trees, few, all⟩ := exists_countable_adversaries (Y := Y) short
  let wins (i : I) (t : ℕ) (ω : ∀ t, Ω t) : ℝ :=
    (trees i t).ex fun a => (game t (ω t)).pr fun z => (a z.1).run ((oracleOf fun t => answer t (ω t)).join B) = z.2
  let _ (t : ℕ) : TopologicalSpace (Ω t) := ⊥
  have outcome (t : ℕ) : IsLocallyConstant fun ω : ∀ t, Ω t => ω t :=
    have := discreteTopology_bot (Ω t)
    (IsLocallyConstant.iff_continuous _).2 (continuous_apply t)
  refine (exists_outcomes_negligible (fun (i : Option I) t ω => i.elim (defect t (ω t)) (wins · t ω)) ?_ ?_).imp
    fun ω good => ⟨good none, fun A hA => ?_⟩
  -- At each `t`, an adversary can read only finitely many of the outcomes.
  · rintro (_ | i) t <;> apply IsLocallyConstant.continuous
    · exact (outcome t).comp (defect t)
    have oracle := isLocallyConstant_join (fun t => (outcome t).comp (answer t)) B
    exact isLocallyConstant_ex (.const (trees i t)) fun a => isLocallyConstant_pr ((outcome t).comp (game t)) fun z =>
      (isLocallyConstant_run (a z.1) oracle).comp (· = z.2)
  -- Once the outcomes for the other security parameters are fixed, it is an adversary of the ideal model.
  · rintro (_ | i)
    · exact ⟨_, rare, fun t ω => by simp⟩
    obtain ⟨q, polynomial, few⟩ := few i
    obtain ⟨ε, negligible, hard⟩ := hard q polynomial
    refine ⟨ε, negligible, fun t ω => ?_⟩
    have nonneg (ω) : |wins i t ω| = wins i t ω := abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
    simp only [Option.elim_some, nonneg]
    simp only [wins, update_self, apply_update answer]
    rw [Law.ex_comm]
    refine Law.ex_le_const_support _ fun a ha => ?_
    choose A fewer runs using fun x => (few t a ha x).hasQueries.comp
      (C := fun f => (oracleOf (update (fun t => answer t (ω t)) t f)).join B) (hasQueries_join _ B t)
    simpa only [runs] using hard t A (by simpa using fewer)
  · obtain ⟨i, same⟩ := all _ A hA
    refine (congrArg Negligible (funext fun t => ?_)).mp (good (some i))
    simp only [success, same]
    exact Law.ex_comm ..

end WhiteBox
