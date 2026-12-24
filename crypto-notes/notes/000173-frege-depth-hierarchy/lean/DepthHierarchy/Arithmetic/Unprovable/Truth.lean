import DepthHierarchy.Arithmetic.Unprovable.Limit
import DepthHierarchy.Arithmetic.Standard
/-!
# The limit is a model of induction

A Σᵇ formula of level `d + 1` is true in the limit exactly if almost all attempts confirm it. So the answer to the request for the
largest confirmed `x` is the largest `x` for which the formula is true, and this gives induction.
-/
namespace DepthHierarchy.Arithmetic.Unprovable.Limit
open Filter FirstOrder Language
variable {d n : ℕ} (W : Limit d)

/-- Almost all attempts confirm that `φ` has the value `b`. -/
def Forced (φ : Formula n) (v : Fin n → Name) (b : Bool) : Prop := ∀ᶠ i in W.U, Forces (W.ℓ i) (W.L i) φ (W.val i ∘ v) b

/-- In almost all attempts, `x` is at most the value of `t`. -/
abbrev AtMost (x : Name) (t : Term n) (v : Fin n → Name) : Prop := ∀ᶠ i in W.U, W.val i x ≤ eval (W.val i ∘ v) t

/-! ## Quantifiers

Each of the three ways to confirm the value of a quantifier has its own request. -/

theorem realize_all {φ ψ : Formula (n + 1)} (e : ∀' φ = allLE (bound φ) ψ) (v : Fin n → Name) :
    (∀' φ).Realize Empty.elim (W.elem ∘ v) ↔ ∀ x, W.AtMost x (bound φ) v → φ.Realize Empty.elim (W.elem ∘ Fin.snoc v x) := by
  simp only [realize_all_bound e, W.elem_surjective.forall, realize_elem, elem_le_iff, Fin.comp_snoc]
  exact forall_congr' fun x => imp_congr_left (eventually_congr ((W.val_value (bound φ) v).mono fun _ e => by rw [e]))

theorem exists_witness (φ : Formula (n + 1)) (b : Bool) (top : Name) (v : Fin n → Name) : ∃ x, ∀ᶠ i in W.U,
    W.val i x ≤ W.val i top ∧ ∀ z ≤ W.val i top, Forces (W.ℓ i) (W.L i) φ (Fin.snoc (W.val i ∘ v) z) b →
      z ≤ W.val i x ∧ Forces (W.ℓ i) (W.L i) φ (Fin.snoc (W.val i ∘ v) (W.val i x)) b :=
  ⟨_, W.met (.answer (.witness φ b) (Fin.cons top v))⟩

theorem forced_all_false (φ : Formula (n + 1)) (v : Fin n → Name) :
    W.Forced (∀' φ) v false ↔ ∃ x, W.AtMost x (bound φ) v ∧ W.Forced φ (Fin.snoc v x) false := by
  simp only [Forced, Forces, Fin.comp_snoc, ← eventually_and]
  refine ⟨fun h => ?_, fun ⟨x, h⟩ => h.mono fun _ h => ⟨_, h⟩⟩
  obtain ⟨x, best⟩ := W.exists_witness φ false (.answer (.value (bound φ)) v) v
  refine ⟨x, ?_⟩
  filter_upwards [h, best, W.val_value (bound φ) v] with i ⟨z, hz, forces⟩ best e
  rw [e] at best
  exact ⟨best.1, (best.2 z hz forces).2⟩

theorem forced_sharp_true {φ : Formula (n + 1)} (sharp : Sharp φ) (v : Fin n → Name) :
    W.Forced (∀' φ) v true ↔ ∀ x, W.AtMost x (bound φ) v → W.Forced φ (Fin.snoc v x) true := by
  simp only [Forced, Forces, ite_eq_left sharp, Fin.comp_snoc]
  refine ⟨fun h x le => (h.and le).mono fun _ h => h.1.2 _ h.2, fun h => ?_⟩
  obtain ⟨t, ht⟩ := sharp
  have met := W.met (.answer (.unconfirmed φ) (Fin.cons (.answer (.value (bound φ)) v) v))
  have top := W.val_value (bound φ) v
  simp only [Name.Met, Meets, Fin.comp_cons, Fin.cons_zero, Fin.tail_cons] at met
  filter_upwards [h _ ((met.and top).mono fun _ h => h.1.1.trans_eq h.2), met, top, W.val_value t v] with i h met top e
  have few : eval (W.val i ∘ v) (bound φ) ≤ W.ℓ i := by rw [ht, eval_len, ← e]; exact W.short i _
  rw [top] at met
  exact ⟨few, met.2 few h⟩

theorem forced_all_true {φ : Formula (n + 1)} (long : ¬Sharp φ) (low : rank φ false < d) (v : Fin n → Name) :
    W.Forced (∀' φ) v true ↔ ¬W.Forced (∀' φ) v false := by
  refine (eventually_congr ?_).trans Ultrafilter.eventually_not
  filter_upwards [W.met (.answer (.gate (∀' φ)) v)] with i decided
  rw [← decided (by simpa only [rank] using low) fun _ => W.short i _]
  simp [Forces, long]

/-- **Truth equals forcing.** -/
theorem forced_iff {φ : Formula n} (bounded : IsBounded φ) (v : Fin n → Name) (b : Bool) (low : rank φ b ≤ d) :
    W.Forced φ v b ↔ (φ.Realize Empty.elim (W.elem ∘ v) ↔ b) := by
  induction bounded generalizing b with
  | falsum => simp [Forced, Forces, BoundedFormula.Realize]
  | equal s t =>
    rw [W.realize_open (φ := .equal s t) (.of_isAtomic (.equal s t))]
    cases b <;> simp [Forced, Forces, sat_equal]
  | le ts =>
    rw [W.realize_open (φ := .rel .le ts) (Relations.isQF _ _)]
    cases b <;> simp [Forced, Forces, sat_le]
  | oracle ts =>
    rw [W.realize_open (φ := .rel .oracle ts) (Relations.isQF _ _)]
    cases b <;> simp only [Forced, Forces, sat_oracle, oracle, Bool.false_eq_true, iff_false, iff_true]
    refine (eventually_congr ?_).trans Ultrafilter.eventually_not
    filter_upwards [W.val_value (ts 0) v, W.met (.answer .bit ![.answer (.value (ts 0)) v])] with i e decided
    rwa [← e]
  | imp _ _ ih ih' =>
    simp only [rank, max_le_iff] at low
    have left := ih v _ low.1
    have right := ih' v b low.2
    cases b <;> simp only [Forced, Forces, Bool.not_true, Bool.not_false] at left right ⊢
    · rw [eventually_and, left, right]; simp
    · rw [Ultrafilter.eventually_or, left, right]; simp [imp_iff_not_or]
  | all φ ψ e _ ih =>
    rw [W.realize_all e]
    cases b <;> simp only [rank] at low
    · simp [forced_all_false, ih _ false low]
    split_ifs at low with sharp
    · simp [W.forced_sharp_true sharp, ih _ true low]
    · simp [W.forced_all_true sharp low, forced_all_false, ih _ false (by omega)]

theorem realize_iff_forced {φ : Formula n} (hφ : IsSigma (d + 1) φ) (v : Fin n → Name) :
    φ.Realize Empty.elim (W.elem ∘ v) ↔ W.Forced φ v true := by
  simp [W.forced_iff (isBounded_of_inClass hφ) v true (rank_le_of_isSigma hφ)]

/-- Induction for what is forced: the largest witness up to `x` can only be `x` itself. -/
theorem forced_induction (φ : Formula (n + 1)) (v : Fin n → Name) (zero : W.Forced φ (Fin.snoc v (.answer (.value 0) ![])) true)
    (step : ∀ x, W.Forced φ (Fin.snoc v x) true → W.Forced φ (Fin.snoc v (.answer (.value (.S &0)) ![x])) true) (x : Name) :
    W.Forced φ (Fin.snoc v x) true := by
  simp only [Forced, Fin.comp_snoc] at zero step ⊢
  obtain ⟨w, largest⟩ := W.exists_witness φ true x v
  have at_w : ∀ᶠ i in W.U, Forces (W.ℓ i) (W.L i) φ (Fin.snoc (W.val i ∘ v) (W.val i w)) true := by
    filter_upwards [W.val_value 0 ![], zero, largest] with i e zero largest
    exact (largest.2 _ (e.trans_le (Nat.zero_le _)) zero).2
  filter_upwards [W.val_value (.S &0) ![w], at_w, step w at_w, largest] with i (succ : _ = W.val i w + 1) at_w next ⟨le, largest⟩
  obtain same | lt := le.eq_or_lt
  · rwa [← same]
  · exact absurd (largest _ (by omega) next).1 (by omega)

instance isModel : W.model ⊨ T₂ (d + 1) := by
  refine model_T₂_iff.2 ⟨fun φ hφ => ?_, fun n φ hφ => ?_⟩ <;> rw [W.elem_surjective.comp_left.forall] <;> intro v
  · exact (W.realize_open (basic_isQF φ hφ) v).2 (.of_forall fun i => holds_iff_sat.1 (basic_standard _ _ φ hφ))
  have zero := W.realize_elem 0 ![]
  have succ (x) := W.realize_elem (.S &0) ![x]
  simp only [realize_zero, realize_S, Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at zero succ
  simpa only [realize_inductionAxiom, W.elem_surjective.forall, zero, succ, ← Fin.comp_snoc, W.realize_iff_forced hφ]
    using! W.forced_induction φ v

end DepthHierarchy.Arithmetic.Unprovable.Limit
