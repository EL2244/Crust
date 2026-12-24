import EKEX.Inverter.BadPairs
import EKEX.Inverter.Rounds

/-! # A coin that is silent at the true image

Turn both codes by one random isometry of the coordinates that are already lined up. Then compare the distinguisher's bias on the
candidate with its bias on a pair that we know to be right. At the true image the two are exactly equal. -/

noncomputable section
namespace EKEX.Inverter
open Geometry Masks Complexity
variable {p N u : ℕ} [Modulus p] {I : Type} [Coordinates I] {G : GateSet} {T y : ℝ} {f : Pointed p I → Pointed p I → ℝ}
  (e : I ≃ Fin (N + 1))

/-- The first `k` coordinates. -/
def known (k : ℕ) : Finset I := Finset.univ.filter fun i => e i < k

theorem mem_known {k : ℕ} {i : I} : i ∈ known e k ↔ e i < k := by simp [known]

/-- The coordinate `i` is a bad candidate for the coordinate `k`: its gap stays small under resampling. -/
def BadFor (f : Pointed p I → Pointed p I → ℝ) (y : ℝ) (Y : Code p (Fin (N + 1))) (k : ℕ) (i : Fin (N + 1)) : Prop :=
  ∃ lt : k < i, averageOn (known e k) (fun U => gap f (e.symm ⟨k, lt.trans i.2⟩) (e.symm i) U ^ 2) (Y.restrict e) < y ^ 2

/-- The two pointed codes that are compared. -/
def turned (x : State p N × Fin (N + 1)) (γ : Isom p I) : Pointed p I × Pointed p I :=
  (⟨γ • x.1.1.1.restrict e, e.symm x.1.2.2⟩, ⟨γ • (x.1.1.2.restrict x.1.2.1).restrict e, e.symm x.2⟩)

theorem cheap_turning (short : N + 1 ≤ 2 ^ 14) :
    Cheap fun x : State p N × Fin (N + 1) => (isometryOn p (known e x.1.2.2)).map (turned e x) := by
  have size : Fintype.card I ≤ 2 ^ 14 := by simpa [Fintype.card_congr e] using short
  cheap [turned]

theorem bias_difference {O : Observers} (bias : O.Bias (fun x : Pointed p I × Pointed p I => f x.1 x.2) T)
    (size : Fintype.card I ≤ 2 ^ 14) : O.Bias (fun x : Pointed p I × Pointed p I => (f x.1 x.1 - f x.1 x.2) / 2) (T + overhead) := by
  convert bias_signed (K := fun x : Pointed p I × Pointed p I => law fun b : Bool => ((x.1, if b then x.2 else x.1), some b)) bias
    (by unfold preparation; circuit) (by unfold preparation; circuit) using 2 with x
  rw [ex_law, ex_unif_bool]; simp [weight, sub_eq_add_neg]

theorem difference_turned {O : Observers} (d : O.Distinguisher T (known e u) f) {Y : Code p (Fin (N + 1))} {π : Equiv.Perm (Fin (N + 1))}
    {k : ℕ} {s : State p N} {j : Fin (N + 1)} (late : u ≤ k) (h : At Y π k s) (ahead : k ≤ j) {γ : Isom p I}
    (within : Fixes (space p (known e k)).dual γ) :
    f (turned e (s, j) γ).1 (turned e (s, j) γ).1 - f (turned e (s, j) γ).1 (turned e (s, j) γ).2 =
      gap f (e.symm s.2.2) (e.symm (π (s.2.1 j))) (γ • Y.restrict e) := by
  let ω : Equiv.Perm I := (e.trans (π * s.2.1)).trans e.symm
  have fix : ∀ i ∈ known e k, ω i = i := fun i m => e.symm_apply_eq.2 (h.right _ ((mem_known e).1 m))
  have second : ((Y.restrict π).restrict s.2.1).restrict e = (Y.restrict e).restrict ω := Submodule.ext fun x => by
    simp only [mem_restrict_equiv]
    exact iff_of_eq (congrArg (· ∈ Y) (funext fun i => by simp [ω, Equiv.Perm.mul_def]))
  simp only [turned, h.codes, second, smul_restrict within fix, gap]
  rw [← d.right ω _ ⟨γ • Y.restrict e, e.symm (π (s.2.1 j))⟩ (fun i m => fix i (by rw [mem_known] at m ⊢; omega)) fun m => ?_]
  · simp [Pointed.permute, ω, Equiv.Perm.mul_def]
  · rw [mem_known, e.apply_symm_apply] at m
    rw [s.2.1.injective (π.injective (h.right _ (m.trans_le late)))] at m
    omega

/-- A distinguisher gives such a coin, at about twice its size. -/
theorem exists_coin_for (d : (observers G).Distinguisher T (known e u) f) (short : N + 1 ≤ 2 ^ 14) (large : 2 ^ 135 ≤ T)
    (small : T ≤ 2 ^ 200) (audible : 1 / 2 ^ 90 ≤ y) (le_two : y ≤ 2) :
    ∃ coin : LongHash → State p N × Fin (N + 1) → Law Bool, Quantum G coin (2.002 * T) ∧
      Mostly fun H => Works (coin H) (0.4999 * y) u (BadFor e f y) := by
  have size : Fintype.card I ≤ 2 ^ 14 := by simpa [Fintype.card_congr e] using short
  obtain ⟨toss, cost, faithful⟩ := exists_coin (bias_difference d.bias size) (by linarith only [large, overhead_nonneg])
  have turning := cheap_turning (p := p) e short
  refine ⟨_, (((turning.samples.quantum turning.short).andThen cost).call (s := preparation) (before := id)
    (after := fun x : (State p N × Fin (N + 1)) × Bool => decide (x.1.2 < x.1.1.2.2) || x.2) (by unfold preparation; circuit [Function.id_def])
    (by unfold preparation; circuit) (by unfold preparation; circuit)).mono ?_, faithful.mono fun H near Y π k s j late h => ?_⟩
  · simp only [preparation, overhead]; push_cast; linarith only [large]
  have count := h.count
  by_cases taken : j < s.2.2
  · refine ⟨fun right => absurd ((h.right j (count ▸ taken)).symm.trans right) taken.ne, fun _ _ => ?_⟩
    simp only [taken, decide_true, Bool.true_or, Law.map_const, Law.mass_pure, ite_true]
    nlinarith only [audible, le_two]
  have error : (T + overhead) / 2 ^ 430 ≤ 1 / 2 ^ 220 := by
    rw [show (2 : ℝ) ^ 430 = 2 ^ 220 * 2 ^ 210 from pow_add 2 220 210, overhead]; linarith only [small]
  have each : ∀ γ ∈ (isometryOn p (known e k)).support, |√((toss H (turned e (s, j) γ)).mass true) -
      abs (gap f (e.symm s.2.2) (e.symm (π (s.2.1 j))) (γ • Y.restrict e) / 2)| ≤ 1 / 2 ^ 220 := fun γ m => by
    rw [← difference_turned e d late h (count ▸ not_lt.1 taken) (mem_support_fixing.1 m)]
    exact (near _).trans error
  simp only [taken, decide_false, Bool.false_or, Law.map_id, id, Law.mass_bind, Law.ex_map, count]
  have floor := pow_le_pow_left₀ (by positivity) audible 2
  refine ⟨fun right => Law.ex_le_const_support _ fun γ m => ?_, fun wrong good => ?_⟩
  · have quiet := (abs_le.1 (each γ m)).2
    rw [right, gap, sub_self, zero_div, abs_zero, sub_zero, Real.sqrt_le_left (by positivity)] at quiet
    linarith only [quiet, floor]
  have later : k < π (s.2.1 j) := by
    refine lt_of_le_of_ne (not_lt.1 fun lt => taken ?_) fun same => wrong (Fin.ext (same.symm.trans count.symm))
    rw [s.2.1.injective (π.injective (h.right _ lt))] at lt
    exact Fin.lt_def.2 (count ▸ lt)
  have loud := not_lt.1 (not_exists.1 good later)
  rw [show (⟨k, later.trans (Fin.is_lt _)⟩ : Fin (N + 1)) = s.2.2 from Fin.ext count.symm] at loud
  refine le_trans ?_ (Law.ex_mono_support _
    (φ := fun γ => gap f (e.symm s.2.2) (e.symm (π (s.2.1 j))) (γ • Y.restrict e) ^ 2 / 4 - 3 / 2 ^ 220) fun γ m => ?_)
  · rw [Law.ex_sub, Law.ex_div_const, Law.ex_const]
    simp only [averageOn, average] at loud
    linarith only [loud, floor]
  · have square := pow_le_pow_left₀ (abs_nonneg _) (sub_le_iff_le_add.1 (abs_sub_le_iff.1 (each γ m)).2) 2
    rw [sq_abs, add_sq, Real.sq_sqrt (Law.mass_nonneg _ _)] at square
    linarith only [square, (Real.sqrt_le_left zero_le_one).2 (((toss H (turned e (s, j) γ)).mass_le_one true).trans_eq (one_pow 2).symm)]

end EKEX.Inverter
