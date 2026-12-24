import ConstantDepthEncryption.SparseKeys.PlantedSum.Restriction
import Shared.Probability.Part

/-!
# The planted distribution, with a switch for each planted symbol

We give the planted symbol of each block an imaginary switch. Turning it off replaces the symbol by an ordinary random one. As
soon as one switch is off, the string is perfectly uniform. So a test that learns anything about the sum must be affected by all
the switches.

This is Steps 1 and 3 of Section 12.4. We use only the switches of a set `W` of blocks, where the paper discards the other blocks.
-/

noncomputable section

namespace ConstantDepthEncryption

open Finset

variable {V P A : Type}

/-- The planted coordinates in the blocks of `T`. -/
def plantedIn [DecidableEq V] [DecidableEq P] (π : V → P) (T : Finset V) : Finset (V × P) := T.image fun v => (v, π v)

/-- Given two symbols for each coordinate and the planted positions, the string in which the switches of `T` are on. -/
def hybrid [DecidableEq V] [DecidableEq P] (ω : (V × P → Bool → A) × (V → P)) (T : Finset V) : V × P → A :=
  switchOn ω.1 (plantedIn ω.2 T)

theorem hybrid_apply [DecidableEq V] [DecidableEq P] (ω : (V × P → Bool → A) × (V → P)) (T : Finset V) (i : V × P) :
    hybrid ω T i = ω.1 i (i.1 ∈ T ∧ ω.2 i.1 = i.2) :=
  congrArg (ω.1 i) (decide_eq_decide.2 (by simp [plantedIn, Prod.ext_iff]))

/-- An alternating sum over all settings vanishes if some switch has no effect. -/
theorem alternating_sum_eq_zero [DecidableEq V] {f : Finset V → ℝ} {W : Finset V} {v : V} (mem : v ∈ W)
    (idle : ∀ T ⊆ W, f (T.erase v) = f T) : ∑ T ∈ W.powerset, (-1) ^ #T * f T = 0 := by
  rw [← insert_erase mem, sum_powerset_insert (notMem_erase v W), ← sum_add_distrib]
  refine sum_eq_zero fun T hT => ?_
  obtain ⟨sub, off⟩ := subset_erase.1 (mem_powerset.1 hT)
  rw [← idle _ (insert_subset mem sub), erase_insert off, card_insert_of_notMem off]
  ring

variable [AddCommGroup A] [Fintype V]

/-- The sum of the planted symbols, for a string and a position in each block. -/
def plantedSum (z : (V × P → A) × (V → P)) : A := ∑ v, z.1 (v, z.2 v)

variable [Fintype A] [Fintype P] [Nonempty P]

variable (V P) in
/-- **The planted distribution** `𝒫(δ)` of Definition 12.3. A string and a position in each block are uniform, subject to the
symbols at these positions having the sum `δ`. The positions are then forgotten. -/
def planted (δ : A) : Law (V × P → A) := ((unif ((V × P → A) × (V → P))).cond (plantedSum · = δ)).map Prod.fst

/-- Without the condition, the sum is uniform. -/
theorem law_plantedSum [Nonempty V] : law (plantedSum : (V × P → A) × (V → P) → A) = unif A := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  -- Adding `a - b` to all the symbols of one block turns the sum `b` into `a`.
  refine law_eq_unif_of_symm fun a b => ⟨.prodCongrLeft fun _ => .addRight fun i => if i.1 = v then a - b else 0, ?_⟩
  rintro ⟨X, π⟩
  simp [plantedSum, sum_add_distrib, ← eq_sub_iff_add_eq]

/-- So we may draw the sum first, and then a string in which it is planted. -/
theorem law_with_plantedSum [Nonempty V] {Y : Type} (φ : (V × P → A) → A → Y) :
    (law fun z => φ z.1 (plantedSum z)) = (unif A).bind fun δ => (planted V P δ).map (φ · δ) := by
  rw [← law_plantedSum (V := V) (P := P) (A := A)]
  exact Law.ext' fun ψ => (Law.ex_ex_cond _ plantedSum fun δ z => ψ (φ z.1 δ)).symm

/-- An event is independent of a sum, if we can shift the sum at will by permuting the coins in ways that preserve the event. -/
theorem pr_cond_of_shift {Ω : Type} [Finite Ω] [Nonempty Ω] {sum : Ω → A} {E : Ω → Prop}
    (shift : ∀ a, ∃ e : Ω ≃ Ω, ∀ ω, sum (e ω) = sum ω + a ∧ (E (e ω) ↔ E ω)) (δ : A) :
    ((unif Ω).cond (sum · = δ)).pr E = (unif Ω).pr E := by
  have equal_shares (Q : Prop → Prop) :
      ((unif Ω).pr fun ω => Q (E ω)) = Fintype.card A * (unif Ω).pr fun ω => sum ω = δ ∧ Q (E ω) := by
    rw [Law.pr_eq_sum_fiber _ _ sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨e, he⟩ := shift (a - δ)
    rw [← pr_unif_equiv e]
    exact Law.pr_congr _ fun ω => by rw [(he ω).1, propext (he ω).2, ← eq_sub_iff_add_eq, sub_sub_cancel]
  have total : 1 = Fintype.card A * (unif Ω).pr (sum · = δ) := by simpa using equal_shares fun _ => True
  rw [equal_shares (·), ← Law.pr_mul_pr_cond, ← mul_assoc, ← total, one_mul]

/-! ## The switches -/

variable [DecidableEq V] [DecidableEq P] {S W : Finset V}

variable (P) in
/-- The coins are uniform, subject to the planted symbols having the sum `δ` when all the switches of `W` are on. -/
def switchCoins (W : Finset V) (δ : A) : Law ((V × P → Bool → A) × (V → P)) :=
  (unif _).cond fun ω => plantedSum (hybrid ω W, ω.2) = δ

theorem law_hybrid (T : Finset V) : (law fun ω : (V × P → Bool → A) × (V → P) => (hybrid ω T, ω.2)) = unif _ := by
  refine (law_comp_fst (e := fun π Z => hybrid (Z, π) T) (fun π => ?_) fun z => z).trans law_id
  refine (law_pi_eq_pi fun i (symbols : Bool → A) => symbols (i ∈ plantedIn π T)).trans ?_
  simp only [law_apply, ← unif_pi]

/-- With all the switches on, the string has the planted distribution. -/
theorem all_switches_on (W : Finset V) (δ : A) : (switchCoins P W δ).map (hybrid · W) = planted V P δ := by
  rw [planted, ← law_hybrid W, law, Law.cond_map]
  rfl

/-- **Any proper part of the planted symbols is perfectly random.** An experiment that never turns on some switch cannot notice
the condition on the sum. -/
theorem some_switch_off (proper : S ⊂ W) (δ : A) {E : (V × P → Bool → A) × (V → P) → Prop}
    (sees : ∀ ω ω', (∀ T ⊆ S, hybrid ω T = hybrid ω' T) → E ω → E ω') : (switchCoins P W δ).pr E = (unif _).pr E := by
  obtain ⟨v, on, off⟩ := exists_of_ssubset proper
  refine pr_cond_of_shift (fun a => ?_) δ
  -- Add `a` to the symbol that the switch `v` would plant.
  let e : Equiv.Perm ((V × P → Bool → A) × (V → P)) := .prodCongrLeft fun _ => .addRight fun i b => if i.1 = v ∧ b then a else 0
  have shifted (ω T i) : hybrid (e ω) T i = hybrid ω T i + if i.1 = v ∧ i.1 ∈ T ∧ ω.2 i.1 = i.2 then a else 0 := by
    obtain ⟨Z, π⟩ := ω
    simp [hybrid_apply, e]
  refine ⟨e, fun ω => ⟨?_, ?_⟩⟩
  · simp [plantedSum, shifted, sum_add_distrib, ite_and, on, show (e ω).2 = ω.2 from rfl]
  · have same (T) (sub : T ⊆ S) : hybrid (e ω) T = hybrid ω T := funext fun i => by rw [shifted, ite_eq_right (by grind), add_zero]
    exact ⟨sees _ _ same, sees _ _ fun T sub => (same T sub).symm⟩

/-- **A test that notices the planted sum is affected by all the switches.** Take the alternating sum of its answers over all the
settings. Its mean is the advantage of the test, since every other setting gives a uniform string. -/
theorem advantage_le_fullySensitive (g : (V × P → A) → Bool) (W : Finset V) (δ : A) :
    |(planted V P δ).pr (g · = true) - (unif _).pr (g · = true)| ≤
      2 ^ #W * (switchCoins P W δ).pr fun ω => FullySensitive (fun T => g (hybrid ω T)) W := by
  classical
  let usual := (unif _).pr (g · = true)
  let excess (b : Bool) : ℝ := (if b = true then 1 else 0) - usual
  have mean (T : Finset V) : ((switchCoins P W δ).ex fun ω => excess (g (hybrid ω T))) =
      ((switchCoins P W δ).pr fun ω => g (hybrid ω T) = true) - usual := by rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq]
  have uniform (T : Finset V) (proper : T ⊂ W) : ((switchCoins P W δ).pr fun ω => g (hybrid ω T) = true) = usual :=
    (some_switch_off proper δ fun _ _ same h => same T subset_rfl ▸ h).trans
      ((pr_unif_comp (law_hybrid T) (g ·.1 = true)).trans (pr_unif_fst (g · = true)))
  have bounded (b : Bool) : |excess b| ≤ 1 := by simpa only [Law.pr_pure, pr_law] using close_one (.pure b) (law g) (· = true)
  calc _ = |(switchCoins P W δ).ex fun ω => ∑ T ∈ W.powerset, (-1) ^ #T * excess (g (hybrid ω T))| := by
        simp only [Law.ex_sum, Law.ex_const_mul, mean]
        rw [sum_eq_single_of_mem W (mem_powerset_self W) fun T sub ne => by
          rw [uniform T ((mem_powerset.1 sub).ssubset_of_ne ne), sub_self, mul_zero]]
        simp [← all_switches_on W, usual]
    _ ≤ (switchCoins P W δ).ex fun ω => if FullySensitive (fun T => g (hybrid ω T)) W then 2 ^ #W else 0 := by
        refine (Law.abs_ex_le ..).trans (Law.ex_mono _ fun ω => ?_)
        split_ifs with sensitive
        · exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 1) fun T _ => by simpa using bounded _).trans (by simp))
        · obtain ⟨v, mem, idle⟩ : ∃ v ∈ W, ∀ T ⊆ W, g (hybrid ω (T.erase v)) = g (hybrid ω T) := by
            simpa [FullySensitive] using sensitive
          rw [alternating_sum_eq_zero mem fun T sub => by rw [idle T sub], abs_zero]
    _ = _ := by rw [Law.ex_ite]; ring

end ConstantDepthEncryption
