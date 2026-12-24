import EKEX.Run.Verdicts

/-! # The runs of eKEX, as the direct product theorem sees them -/

noncomputable section
namespace EKEX.Parameters
open Run Finset Function
variable (P : Parameters)

/-- The parameters are in the range of the proof. -/
structure Valid : Prop where
  schedule : P.schedule.Valid
  rounds : 0 < P.last
  low : P.excess 0 < 0
  high : 2 ≤ P.excess P.last
  samples : P.samples ≤ 2 ^ 17
  short : P.n P.last ≤ 3600
  even : P.V % 2 = 0
  few : P.V ≤ 304
  same : ∀ r, P.degree (r + 1) = P.degree 1

/-- Run `i` of half-batch `g`. -/
def run (g : Fin 2) (i : Fin P.V) : Fin (P.V * 2) := finProdFinEquiv (i, g)

/-- Interleaves the two half-batches. -/
def interleave {X : Type} (half : Fin 2 → Fin P.V → X) (k : Fin (P.V * 2)) : X := half k.modNat k.divNat

@[simp] theorem modNat_run (g i) : (P.run g i).modNat = g := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, g))
@[simp] theorem divNat_run (g i) : (P.run g i).divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, g))
@[simp] theorem run_parts (k : Fin (P.V * 2)) : P.run k.modNat k.divNat = k := finProdFinEquiv.apply_symm_apply k
@[simp] theorem run_inj {g g' i i'} : P.run g i = P.run g' i' ↔ i = i' ∧ g = g' := finProdFinEquiv.injective.eq_iff.trans Prod.ext_iff

@[simp] theorem interleave_run {X : Type} (half : Fin 2 → Fin P.V → X) (g i) : P.interleave half (P.run g i) = half g i := by
  rw [interleave, modNat_run, divNat_run]

theorem pi_runs {X : Type} (μ : Fin (P.V * 2) → Law X) : Law.pi μ = (Law.pi fun g => Law.pi fun i => μ (P.run g i)).map P.interleave := by
  have := Law.pi_map_comp (fun y : Fin 2 × Fin P.V => μ (P.run y.1 y.2)) (e := fun k : Fin (P.V * 2) => (k.modNat, k.divNat))
    (LeftInverse.injective (g := fun y : Fin 2 × Fin P.V => P.run y.1 y.2) P.run_parts)
  simp only [run_parts] at this
  rw [← this, Law.pi_uncurry]; rfl

theorem card_half (g : Fin 2) (Q : Fin (P.V * 2) → Prop) [DecidablePred Q] :
    #{k : Fin (P.V * 2) | finTwoEquiv k.modNat = finTwoEquiv g ∧ Q k} = #{i | Q (P.run g i)} := by
  refine (card_bij (fun i _ => P.run g i) (by simp) (by simp) fun k hk => ?_).symm
  obtain ⟨e, h⟩ := (mem_filter.1 hk).2
  obtain rfl := finTwoEquiv.injective e
  exact ⟨k.divNat, by simpa using h, by simp⟩

theorem size_half (g : Fin 2) : #{k : Fin (P.V * 2) | finTwoEquiv k.modNat = finTwoEquiv g} = P.V := by
  simpa using P.card_half g fun _ => True

def layout : Layout (P.V * 2) where
  half k := finTwoEquiv k.modNat
  size := P.V
  card_half i := P.size_half i.modNat
  most := P.V / 2 + P.imbalance
  firstDegree := P.degree 0
  degree := P.degree 1

def assemble (d : Fin (P.V * 2) → P.Plan ⊕ P.View) : Law (Fin (P.V * 2) → P.View) :=
  (Law.pi fun g => P.assembleHalf fun i => d (P.run g i)).map P.interleave

variable {P}

def Plan.Fits (x : P.Plan) (a : Bool) : Prop := ∀ r, x.scripts.1.relays r → (P.last - r) % 2 ≠ a.toNat

def Plan.keyBit (swap : Bool) (k : Fin (P.V * 2)) (x : P.Plan) : Bool := x.keep && if swap ∧ k.modNat = 1 then x.alice.1 else x.bob.1

theorem of_planLaw {a x} (h : x ∈ (P.planLaw a).support) : ∃ A bob c, x = P.realPlan (a, A) bob c := by
  obtain ⟨A, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨bob, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 h
  exact ⟨_, _, _, rfl⟩

theorem fits_planLaw (a : Bool) (x : P.Plan) (h : x ∈ (P.planLaw a).support) : x.Fits a := fun r => by
  obtain ⟨A, bob, c, rfl⟩ := of_planLaw h; exact (P.relays_iff (a, A) r).1

theorem keyBit_of_hidden (swap : Bool) (i : Fin (P.V * 2)) (a : Bool) (x : P.Plan) (h : x ∈ (P.planLaw a).support) :
    x.verdict = .hidden → x.keyBit swap i = a := by
  obtain rfl : x.alice.1 = a := by obtain ⟨A, bob, c, rfl⟩ := of_planLaw h; rfl
  unfold Plan.verdict Plan.keyBit
  cases x.keep <;> cases x.alice.1 <;> cases x.bob.1 <;> simp

theorem fits_ideal (a : Bool) (x : P.Plan) (h : x ∈ (P.quietLaw.bind P.idealGiven).support) : x.Fits a := fun r => by
  obtain ⟨d, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨N, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨u, -, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨blind, rfl⟩ := mem_support_law.1 h
  exact fun h => absurd h Bool.false_ne_true

variable (valid : P.Valid)
include valid

/-- If the polynomials have room, a run may be played alone first, and its view then put into the batch. -/
theorem Valid.assemble_update (d : Fin (P.V * 2) → P.Plan ⊕ P.View) (fixed a k)
    (plans : ∀ j, j ≠ k → j ∉ fixed → ∃ y, d j = .inl y ∧ y.Fits (a j)) (room : P.layout.Room fixed a k) (x : P.Plan) :
    P.assemble (update d k (.inl x)) = x.alone.bind fun v => P.assemble (update d k (.inr v)) := by
  obtain ⟨-, -, -, -, -, -, -, few, same⟩ := valid
  obtain ⟨g, i, rfl⟩ : ∃ g i, k = P.run g i := ⟨_, _, (P.run_parts k).symm⟩
  have split (y) (φ : (Fin 2 → Fin P.V → P.View) → ℝ) := ex_pi_off (μ := fun g => P.assembleHalf fun j => d (P.run g j))
    (ν := fun g' => P.assembleHalf fun j => update d (P.run g i) y (P.run g' j)) g (fun g' ne => by simp [ne]) φ
  have own (y) : (fun j => update d (P.run g i) y (P.run g j)) = update (fun j => d (P.run g j)) i y := by
    ext1 j; simp [update_apply]
  refine Law.ext' fun φ => ?_
  simp only [assemble, Law.ex_bind, Law.ex_map, split, own]
  rw [P.assembleHalf_update (by omega) _ i x, Law.ex_bind]
  rintro (_ | r)
  · refine ⟨({j | P.run g j ∈ fixed} : Finset _), lt_of_le_of_lt ?_ room.first, fun j ne free =>
      (plans (P.run g j) (by simpa) (by simpa using free)).imp fun _ h => ⟨h.1, .inl rfl⟩⟩
    exact card_le_card_of_injOn (P.run g) (fun j h => by simpa using h) fun _ _ _ _ => by simp
  · let coin : Bool := (P.last - (r + 1)) % 2 = 0
    rw [same]
    refine ⟨({j | j ≠ i ∧ (P.run g j ∈ fixed ∨ a (P.run g j) = coin)} : Finset _), lt_of_le_of_lt ?_ (room.later coin), fun j ne free => ?_⟩
    · exact card_le_card_of_injOn (P.run g) (fun j h => by simpa [layout] using h) fun _ _ _ _ => by simp
    simp only [mem_filter, mem_univ, true_and, ne_eq, ne, not_false_iff, not_or] at free
    refine (plans (P.run g j) (by simpa) free.1).imp fun y h => ⟨h.1, .inr (Bool.eq_false_of_ne_true fun relays => free.2 ?_)⟩
    have := h.2 _ relays
    revert this
    cases a (P.run g j) <;> simp [coin]

theorem Valid.exists_balanced : ∃ a, P.AlmostBalanced a := by
  obtain ⟨s, -, card⟩ := (univ : Finset (Fin P.V)).exists_subset_card_eq (n := P.V / 2) (by simp; omega)
  have := valid.even
  exact ⟨(· ∈ s), by simp [AlmostBalanced, card, abs_le]; omega⟩

theorem Valid.balanced_iff (a) : P.layout.Balanced a ↔ ∀ g, P.AlmostBalanced fun i => a (P.run g i) := by
  refine finTwoEquiv.surjective.forall.trans (forall_congr' fun g => ?_)
  have total := card_filter_add_card_filter_not (s := univ) fun i => a (P.run g i) = true
  have := valid.even
  refine (forall_congr' fun x => (congrArg (· ≤ P.V / 2 + P.imbalance) (P.card_half g (a · = x))).to_iff).trans ?_
  simp only [Bool.forall_bool, AlmostBalanced, abs_le, Bool.not_eq_true, card_univ, Fintype.card_fin] at total ⊢
  omega

theorem Valid.uniformOn_balanced : uniformOn P.layout.Balanced = ((uniformOn P.AlmostBalanced).iid (Fin 2)).map P.interleave := by
  obtain ⟨a₀, h₀⟩ := valid.exists_balanced
  have balanced := valid.balanced_iff
  rw [uniformOn_eq_cond ⟨a₀, h₀⟩, Law.iid, ← Law.pi_cond fun _ => pr_unif_pos ⟨a₀, h₀⟩, ← unif_pi,
    ← uniformOn_eq_cond ⟨fun _ => a₀, fun _ => h₀⟩]
  refine (uniformOn_map ⟨fun _ => a₀, fun _ => h₀⟩ (fun a => (balanced a).trans ⟨fun h => ⟨_, h, ?_⟩, ?_⟩) fun a b _ _ e => ?_).symm
  · ext k; simp [interleave]
  · rintro ⟨b, h, rfl⟩; simpa only [interleave_run] using h
  · ext g i; simpa using congrFun e (P.run g i)

theorem Valid.batch_eq (swap : Bool) :
    ((P.protocol swap).batch.map fun B => (B.messages, B.bobString, B.kept, fun i => B.bobString i != B.aliceString i)) =
      (uniformOn P.layout.Balanced).bind fun a => (Law.pi fun i => P.planLaw (a i)).bind fun x =>
        (P.assemble fun i => .inl (x i)).map fun m => (m, fun i => (x i).keyBit swap i,
          fun i => decide ((x i).verdict ≠ .discarded), fun i => decide ((x i).verdict = .disagreeing)) := by
  refine Law.ext' fun φ => ?_
  simp only [valid.uniformOn_balanced, P.halfBatch_eq valid.rounds valid.exists_balanced, P.pi_runs, assemble, Law.iid, Law.pi_bind,
    Law.pi_map, Law.ex_bind, Law.ex_map, interleave_run]
  refine Law.ex_congr _ fun a => Law.ex_congr _ fun x => Law.ex_congr_support _ fun v hv => congrArg φ ?_
  have kept (g i) : (v g i).kept = (x g i).keep := by
    obtain ⟨s, -, h⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 hv g)
    exact Plan.kept_finish _ (Law.mem_support_pi.1 h i)
  have verdict (y : P.Plan) : decide (y.verdict ≠ .discarded) = y.keep ∧ decide (y.verdict = .disagreeing) = (y.keep && y.alice.1 != y.bob.1) := by
    by_cases h₁ : y.keep <;> by_cases h₂ : y.alice.1 = y.bob.1 <;> by_cases h₃ : P.Quiet y.noise y.bob.1 <;>
      simp only [Plan.verdict, h₃] <;> simp [h₁, h₂]
  simp only [verdict]
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))) <;>
    simp only [Batch.bobString, Batch.aliceString, kept, interleave, Plan.keyBit] <;>
    generalize x k.modNat k.divNat = y <;> cases y.keep <;> cases y.alice.1 <;> cases y.bob.1 <;> split_ifs <;> rfl

/-- The runs of a batch. -/
def Valid.model (swap : Bool) : RunModel (P.protocol swap) where
  toLayout := P.layout
  View := P.View
  Plan := P.Plan
  alone := Plan.alone
  Fits := Plan.Fits
  assemble := P.assemble
  assemble_update d fixed a i plans room x _ _ := valid.assemble_update d fixed a i plans room x
  plan := P.planLaw
  plan_fits := fits_planLaw
  verdict := Plan.verdict
  keyBit := Plan.keyBit swap
  keyBit_hidden := keyBit_of_hidden swap
  ideal := P.quietLaw.bind P.idealGiven
  ideal_fits := fits_ideal
  batch_eq := valid.batch_eq swap

end EKEX.Parameters
