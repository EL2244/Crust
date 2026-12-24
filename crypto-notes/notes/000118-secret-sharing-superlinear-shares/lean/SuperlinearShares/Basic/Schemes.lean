import Shared.Probability.Independence
import SuperlinearShares.Basic.Polymatroid
import SuperlinearShares.SideStatements

/-!
# Perfect schemes, dealers, and long secrets

The definitions of a scheme agree with one another, every access structure has a scheme, and a scheme for a long
secret contains a scheme for one bit (Remark 11.2).
-/

noncomputable section

namespace SuperlinearShares

open Finset

variable {P K V : Type} {Γ : AccessStructure P}

namespace Scheme

variable (σ : Scheme P K) (A : Finset P)

theorem shareEntropy_le_shareSize (v : P) : σ.shareEntropy v ≤ σ.shareSize v := Law.entropy_le_logb_card_support _

theorem shareEntropy_nonneg (v : P) : 0 ≤ σ.shareEntropy v := Law.entropy_nonneg _

theorem shareSize_le {v : P} (D : Finset σ.Share) (h : ∀ ω ∈ σ.law.support, σ.share v ω ∈ D) :
    σ.shareSize v ≤ log₂ #D := by
  refine Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (Law.support_nonempty _).card_pos)
    (Nat.cast_le.2 (card_le_card fun x hx => ?_))
  obtain ⟨ω, hω, rfl⟩ := Law.mem_support_map.1 hx
  exact h ω hω

/-- `H(S | X_A) = 0` says that the secret is a function of the shares. -/
theorem condEntropy_eq_zero_iff : σ.law.condEntropy σ.secret (σ.view A) = 0 ↔
    ∃ g : (A → σ.Share) → K, ∀ ω ∈ σ.law.support, g (σ.view A ω) = σ.secret ω := by
  rw [Law.condEntropy_eq_zero_iff]
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ ω hω ω' hω' same => by rw [← hg ω hω, same, hg ω' hω']⟩
  have := σ.law.nonempty
  exact ⟨σ.secret ∘ (σ.view A).invFunOn σ.law.support, fun ω hω =>
    h _ (Function.invFunOn_apply_mem (mem_coe.2 hω)) ω hω (Function.invFunOn_apply_eq (mem_coe.2 hω))⟩

/-- `I(S ; X_A) = 0` says that the shares have the same distribution under every secret. -/
theorem mutualInfo_eq_zero_iff : σ.law.mutualInfo σ.secret (σ.view A) = 0 ↔
    ∃ ν, ∀ s ∈ (σ.law.map σ.secret).support, σ.viewGiven A s = ν := by
  rw [Law.mutualInfo_eq_zero_iff]
  refine ⟨fun h => ⟨_, fun s _ => h.symm.map_cond (· = s)⟩, fun ⟨ν, h⟩ => ?_⟩
  have joint : (σ.law.map fun ω => (σ.secret ω, σ.view A ω)) = (σ.law.map σ.secret).prod ν := by
    ext φ
    rw [Law.ex_map, ← σ.law.ex_ex_cond σ.secret fun s ω => φ (s, σ.view A ω), Law.ex_prod]
    exact Law.ex_congr_support _ fun s hs => by rw [← h s hs]; rfl
  have marginal : σ.law.map (σ.view A) = ν := (congrArg (Law.map · Prod.snd) joint).trans (Law.prod_map_snd _ _)
  rw [Law.Indep, joint, marginal]

theorem secretEntropy_pos [Finite K] [Nontrivial K] (uniform : σ.law.map σ.secret = unif K) : 0 < σ.secretEntropy := by
  have := Fintype.ofFinite K
  rw [secretEntropy, uniform, Law.entropy_unif]
  exact Real.logb_pos one_lt_two (Nat.one_lt_cast.2 Fintype.one_lt_card)

end Scheme

theorem perfect_iff_no_errors : PerfectIffNoErrors := by
  intro P Γ σ
  have correct (A) : σ.law.condEntropy σ.secret (σ.view A) = 0 ↔
      ∃ g : (A → σ.Share) → Bool, (σ.law.pr fun ω => g (σ.view A ω) ≠ σ.secret ω) ≤ 0 := by
    simp only [σ.condEntropy_eq_zero_iff, (Law.pr_nonneg _ _).ge_iff_eq', Law.pr_eq_zero_iff, not_not]
  have hidden (uniform : σ.law.map σ.secret = unif Bool) (A) : σ.law.mutualInfo σ.secret (σ.view A) = 0 ↔
      statDist (σ.viewGiven A false) (σ.viewGiven A true) ≤ 0 := by
    simp [σ.mutualInfo_eq_zero_iff, uniform, statDist_le_iff, close_zero_iff, eq_comm]
  exact ⟨fun h => ⟨h.uniform, σ.secretEntropy_pos h.uniform, fun A hA => (correct A).2 (h.correctness A hA),
      fun A hA => (hidden h.uniform A).2 (h.privacy A hA)⟩,
    fun ⟨uniform, h⟩ => ⟨uniform, fun A hA => (correct A).1 (h.correctness A hA),
      fun A hA => (hidden uniform A).1 (h.privacy A hA)⟩⟩

/-! ## Dealers -/

section

variable [Finite K] [Nonempty K] (deal : K → Law (P → V))

theorem Scheme.ofDealer_uniform : (ofDealer deal).law.map (ofDealer deal).secret = unif K := by
  ext φ
  exact (unif K).ex_congr fun s => (deal s).ex_const (φ s)

theorem Scheme.ofDealer_viewGiven (A : Finset P) (s : K) :
    (ofDealer deal).viewGiven A s = (deal s).map fun x (v : A) => x v := by
  classical
  have mass : (ofDealer deal).law.pr ((ofDealer deal).secret · = s) = (unif K).mass s :=
    congrArg (Law.mass · s) (ofDealer_uniform deal)
  have pos := Law.mass_pos (mem_support_unif s)
  ext φ
  rw [viewGiven, Law.ex_map, Law.ex_cond (mass ▸ pos), mass, div_eq_iff pos.ne', Law.mass_def, Law.pr_eq,
    ← Law.ex_const_mul]
  refine (unif K).ex_congr fun t => ?_
  show ((deal t).ex fun x => if t = s then φ (fun v => x v) else 0) = _
  split_ifs with same
  · rw [same, mul_one]; rfl
  · simp

theorem Scheme.mem_support_ofDealer {ω : K × (P → V)} (h : ω ∈ (ofDealer deal).law.support) :
    ω.2 ∈ (deal ω.1).support := by
  obtain ⟨s, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 h
  exact hx

end

theorem dealers_give_schemes : DealersGiveSchemes := by
  refine fun P V Γ deal δ ε correct hidden => ⟨Scheme.ofDealer_uniform deal, fun A hA => ?_, fun A hA => ?_⟩
  · obtain ⟨g, errs⟩ := correct A hA
    exact ⟨g, (unif Bool).ex_le_const errs⟩
  · rw [Scheme.ofDealer_viewGiven, Scheme.ofDealer_viewGiven]
    exact hidden A hA

theorem dealers_give_perfect_schemes : DealersGivePerfectSchemes := by
  refine fun P V K _ _ Γ deal correct hidden =>
    ⟨Scheme.secretEntropy_pos _ (Scheme.ofDealer_uniform deal), fun A hA => ?_, fun A hA => ?_⟩
  · obtain ⟨g, recovers⟩ := correct A hA
    exact (Scheme.condEntropy_eq_zero_iff _ A).2 ⟨g, fun ω hω => recovers _ _ (Scheme.mem_support_ofDealer deal hω)⟩
  · exact (Scheme.mutualInfo_eq_zero_iff _ A).2
      ⟨_, fun s _ => (Scheme.ofDealer_viewGiven deal A s).trans (hidden A hA s (Classical.arbitrary K))⟩

theorem dealers_keep_sizes : DealersKeepSizes := fun _ _ _ _ _ deal _ D h =>
  (Scheme.ofDealer deal).shareSize_le D fun _ hω => h _ _ (Scheme.mem_support_ofDealer deal hω)

/-- A dealer that uses uniform pads hides the secret from `A` if a shift of the pads makes up for a change of secret. -/
theorem view_eq_of_shift {R : Type} [AddGroup R] [Finite R] {x x' : R → P → V} {A : Finset P} (shift : R)
    (h : ∀ r, ∀ v ∈ A, x (r + shift) v = x' r v) :
    ((law x).map fun x (v : A) => x v) = (law x').map fun x (v : A) => x v := by
  rw [← law_comp (law_add_right shift) x, law_map, law_map]
  exact law_congr fun r => funext fun v => h r v v.2

/-- Such a dealer is perfect if, in addition, the shares of an authorized set are consistent with only one secret. -/
theorem perfect_of_pads {R : Type} [AddGroup R] [Finite R] [Finite K] [Nontrivial K] (share : K → R → P → V)
    (correct : ∀ A, Γ.Authorized A → ∀ s t r r', (∀ v ∈ A, share s r v = share t r' v) → s = t)
    (hidden : ∀ A, ¬Γ.Authorized A → ∀ s t, ∃ shift, ∀ r, ∀ v ∈ A, share s (r + shift) v = share t r v) :
    (Scheme.ofDealer fun s => law (share s)).IsPerfectFor Γ := by
  refine dealers_give_perfect_schemes _ _ _ Γ _ (fun A hA => ?_) fun A hA s t =>
    (hidden A hA s t).elim view_eq_of_shift
  refine ⟨fun x => Classical.epsilon fun s => ∃ r, ∀ v : A, share s r v = x v, fun t x hx => ?_⟩
  obtain ⟨r', rfl⟩ := mem_support_law.1 hx
  obtain ⟨r, same⟩ :=
    Classical.epsilon_spec (p := fun s => ∃ r, ∀ v : A, share s r v = share t r' v) ⟨t, r', fun _ => rfl⟩
  exact correct A hA _ t r r' fun v hv => same ⟨v, hv⟩

/-- A bit as an element of a ring. -/
def bit {F : Type} [Ring F] (s : Bool) : F := s.toNat

theorem bit_injective {F : Type} [Ring F] [Nontrivial F] : (bit (F := F)).Injective := by
  rintro (_ | _) (_ | _) <;> simp [bit]

/-- The scheme of Ito, Saito and Nishizeki. There is a pad for each unauthorized set, which is given to the parties
outside that set, and everyone gets the secret plus all the pads. -/
theorem schemes_exist : SchemesExist := by
  classical
  intro P _ Γ
  let Pads := {U : Finset P // ¬Γ.Authorized U} → ZMod 2
  let share (s : Bool) (r : Pads) (v : P) : ZMod 2 × Pads := (bit s + ∑ U, r U, fun U => if v ∈ U.val then 0 else r U)
  have perfect : (Scheme.ofDealer fun s => law (share s)).IsPerfectFor Γ := by
    refine dealers_give_perfect_schemes _ _ _ Γ _ (fun A hA => ?_) fun A hA s t => ?_
    · choose outsider mem out using fun U : {U : Finset P // ¬Γ.Authorized U} =>
        not_subset.1 fun sub => U.2 (Γ.mono sub hA)
      refine ⟨fun x => (x ⟨_, mem ⟨∅, Γ.not_empty⟩⟩).1 ≠ ∑ U, (x ⟨_, mem U⟩).2 U, fun s x hx => ?_⟩
      obtain ⟨r, rfl⟩ := mem_support_law.1 hx
      cases s <;> simp [share, bit, out]
    · refine view_eq_of_shift (R := Pads) (fun U => if U = ⟨A, hA⟩ then bit t - bit s else 0) fun r v hv =>
        Prod.ext ?_ (funext fun U => ?_)
      · show bit s + ∑ U, (r U + _) = bit t + ∑ U, r U
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
        ring
      · show (if _ then 0 else r U + _) = if _ then 0 else r U
        by_cases same : U = ⟨A, hA⟩ <;> simp [same, hv]
  exact ⟨_, perfect, (perfect_iff_no_errors P Γ _).2 ⟨Scheme.ofDealer_uniform _, perfect⟩⟩

/-! ## Long secrets -/

/-- **Remark 11.2.** A perfect scheme, restricted to two of its secrets, shares one bit with shares that are no
larger. -/
theorem Scheme.IsPerfectFor.exists_one_bit {σ : Scheme P K} (h : σ.IsPerfectFor Γ) :
    ∃ σ' : Scheme P Bool, σ'.Realizes Γ 0 0 ∧ ∀ v, σ'.shareSize v ≤ σ.shareSize v := by
  classical
  obtain ⟨s₀, h₀, s₁, h₁, ne⟩ := (one_lt_card (s := (σ.law.map σ.secret).support)).1 <| not_le.1 fun small =>
    h.uncertain.not_ge <| (Law.entropy_le_logb_card_support _).trans <|
      Real.logb_nonpos one_lt_two (Nat.cast_nonneg _) (Nat.cast_le_one.2 small)
  let secret (b : Bool) : K := if b then s₁ else s₀
  have possible (b) : secret b ∈ (σ.law.map σ.secret).support := by cases b <;> assumption
  let deal (b : Bool) : Law (P → σ.Share) := (σ.law.cond (σ.secret · = secret b)).map fun ω v => σ.share v ω
  have dealt {b x} (hx : x ∈ (deal b).support) :
      ∃ ω, (ω ∈ σ.law.support ∧ σ.secret ω = secret b) ∧ (σ.share · ω) = x :=
    (Law.mem_support_map.1 hx).imp fun ω =>
      And.imp_left (Law.mem_support_cond (μ := σ.law) (E := (σ.secret · = secret b)) (Law.mass_pos (possible b))).1
  have perfect : (ofDealer deal).IsPerfectFor Γ := by
    refine dealers_give_perfect_schemes _ _ _ Γ deal (fun A hA => ?_) fun A hA b b' => ?_
    · obtain ⟨g, recovers⟩ := (σ.condEntropy_eq_zero_iff A).1 (h.correctness A hA)
      refine ⟨fun x => g x = s₁, fun b x hx => ?_⟩
      obtain ⟨ω, ⟨hω, value⟩, rfl⟩ := dealt hx
      show decide (g (σ.view A ω) = s₁) = b
      cases b <;> simp [recovers ω hω, value, secret, ne]
    · obtain ⟨ν, same⟩ := (σ.mutualInfo_eq_zero_iff A).1 (h.privacy A hA)
      exact (same _ (possible b)).trans (same _ (possible b')).symm
  refine ⟨_, (perfect_iff_no_errors P Γ _).2 ⟨ofDealer_uniform _, perfect⟩, fun v =>
    dealers_keep_sizes _ _ _ deal v _ fun b x hx => ?_⟩
  obtain ⟨ω, ⟨hω, -⟩, rfl⟩ := dealt hx
  exact Law.mem_support_map.2 ⟨ω, hω, rfl⟩

/-- So a lower bound for one-bit secrets holds for every perfect scheme. -/
theorem NeedsInTotal.le_totalSize {n : ℕ} {Γ : AccessStructure (Fin n)} {size : ℝ} (needs : NeedsInTotal Γ 1 size)
    {σ : Scheme (Fin n) K} (perfect : σ.IsPerfectFor Γ) : size ≤ σ.totalSize :=
  have ⟨σ', realizes, smaller⟩ := perfect.exists_one_bit
  (needs 0 0 le_rfl le_rfl (by norm_num) σ' realizes).trans
    (sum_le_sum fun v _ => (σ'.shareEntropy_le_shareSize v).trans (smaller v))

/-! ## Information ratios -/

/-- If the shares of some parties always add up to `c` secrets, then the total information ratio is at least `c`, and
one of those parties bears its part. -/
theorem AccessStructure.le_ratios [Fintype P] {R : Type} [Fintype R] [Nonempty R] (e : R ↪ P) {c : ℝ}
    (h : ∀ (K : Type) (σ : Scheme P K), σ.IsPerfectFor Γ → c * σ.secretEntropy ≤ ∑ v, σ.shareEntropy (e v)) :
    c ≤ Γ.totalInformationRatio ∧ c / Fintype.card R ≤ Γ.informationRatio := by
  obtain ⟨σ₀, perfect₀, -⟩ := schemes_exist P Γ
  have ratio {K} {σ : Scheme P K} (perfect : σ.IsPerfectFor Γ) : c ≤ ∑ v, σ.shareEntropy (e v) / σ.secretEntropy := by
    rw [← sum_div, le_div_iff₀ perfect.uncertain]
    exact h K σ perfect
  constructor <;> refine le_csInf ⟨_, _, σ₀, perfect₀, rfl⟩ ?_ <;> rintro _ ⟨K, σ, perfect, rfl⟩
  · refine (ratio perfect).trans ((sum_map univ e fun v => σ.shareEntropy v / σ.secretEntropy).ge.trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      div_nonneg (σ.shareEntropy_nonneg v) perfect.uncertain.le
  · rw [div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos), ← nsmul_eq_mul]
    exact (ratio perfect).trans <| sum_le_card_nsmul _ _ _ fun v _ =>
      le_ciSup (f := fun v => σ.shareEntropy v / σ.secretEntropy) (Set.finite_range _).bddAbove (e v)

end SuperlinearShares
