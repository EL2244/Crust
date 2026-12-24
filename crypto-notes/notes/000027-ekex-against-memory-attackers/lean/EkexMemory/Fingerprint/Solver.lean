import EkexMemory.Fingerprint.Chain
import EkexMemory.Fingerprint.Codes
import EKEX.Quantum.Solver
import EKEX.Geometry.Typical

/-! # From a pass to a solver for code equivalence

A pass finds a permutation that leaves the last coordinates in place. The chain extends it to all permutations, which the assumption
forbids. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion EKEX Geometry
open Equiv (Perm)
open Classical
set_option exponentiation.threshold 3000
variable {G : GateSet} {p N k P rows c : ℕ} [Modulus p]

/-- A circuit reads the permutation off its table. -/
theorem exists_reader (short : c ≤ 2 ^ 14) : ∃ read : (Fin c → Fin c → Prop) → Perm (Fin c), HasCirc read (2 ^ 50) ∧ ∀ g, read (graph g) = g := by
  have injective : (graph (c := c)).Injective := fun g h e => Equiv.ext fun i => (congrFun₂ e i (h i)).mpr rfl
  have valid (R : Fin c → Fin c → Prop) : (∃ g, graph g = R) ↔ (∀ i, ∃ j, ∀ j', R i j' ↔ j = j') ∧ ∀ i i' j, R i j → R i' j → i = i' := by
    refine ⟨?_, fun ⟨total, once⟩ => ?_⟩
    · rintro ⟨g, rfl⟩; exact ⟨fun i => ⟨g i, fun _ => Iff.rfl⟩, fun _ _ _ h h' => g.injective (Eq.trans h (Eq.symm h'))⟩
    choose f hf using total
    exact ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun i i' e => once i i' _ ((hf _ _).2 e) ((hf _ _).2 rfl)),
      funext₂ fun i j => propext (hf i j).symm⟩
  let read (R : Fin c → Fin c → Prop) : Perm (Fin c) := if h : ∃ g, graph g = R then h.choose else 1
  have mend : HasCirc (fun R => graph (read R)) (2 ^ 48) := by
    have : HasCirc (fun R : Fin c → Fin c → Prop => if ∃ g, graph g = R then R else graph 1) (2 ^ 48) := by circuit [valid]
    refine this.congr fun R => ?_
    simp only [read]; split_ifs with h; exacts [h.choose_spec, rfl]
  refine ⟨read, ?_, fun g => injective (by simp only [read]; rw [dite_eq_left ⟨g, rfl⟩]; exact Exists.choose_spec (p := (graph · = graph g)) _)⟩
  have convert : @HasCirc (Perm (Fin c)) (Perm (Fin c)) (writtenAs graph) _ id _ :=
    @Circuit.equiv _ (writtenAs graph) _ _ _ _ _ _ <| @Circuit.table _ (writtenAs graph) _ _ _ _ _ _ _ ((Fintype.card_fin c).trans_le short) fun i =>
      @Circuit.of_graph _ (writtenAs graph) _ _ 0 _ _ _ _ ((Fintype.card_fin c).trans_le short) (len_point_le short) fun j =>
        @IsProj.hasCirc _ _ (writtenAs graph) _ _ _ fun b => .inl ⟨⟨i, j, b⟩, rfl⟩
  exact (@HasCirc.comp _ _ _ _ (writtenAs graph) _ _ _ id read convert mend).mono (by decide)

/-- A pass is an inverter that stores nothing but the code. -/
theorem inverter_of_pass [Nonempty (Stored p N rows)] {K : LongHash → Code p (Fin N) × Code p (Fin N) → Law (Fin c → Fin c → Prop)} {R ε : ℝ}
    (runs : Quantum G K R) (small : R ≤ 2 ^ 900) (short : N ≤ 2 ^ 14) (le : c ≤ N) (ε0 : 0 ≤ ε) {good : LongHash → Stored p N rows → Prop}
    (wins : ∀ H Y g, good H Y → (K H (Y.code, Y.code.restrict ⇑(widen le g)⁻¹)).pr (· ≠ graph g) + 1 / 2 ^ 200 ≤ ε ^ 2) :
    letI := longModel G; HasInverter (Stored.action.comp (widen le)) 0 (R + 2 * largeCost) (errorOn good ε) := by
  letI := longModel G
  obtain ⟨gates, q, ⟨raw, gives, close⟩, size⟩ := runs
  obtain ⟨g0, q0⟩ := gives.nonneg
  obtain ⟨pass, cost, law⟩ := gives.program
  obtain ⟨read, reader, reads⟩ := exists_reader (le.trans short)
  have load : Computes largeCost fun x : Stored p N rows × Stored p N rows => bits (x.1.code, x.2.code) :=
    computes_of (hasCirc_bits.2 ((Stored.hasCirc_code.comp Circuit.fst).prodMk (Stored.hasCirc_code.comp Circuit.snd)))
      (by rw [len_fun, card_idx, len_F2, largeCost]; circuit)
  let wire (i j : Fin c) : Idx (Fin c → Fin c → Prop) := ⟨i, j, ()⟩
  have table : HasCirc (fun (r : Raw (Fin c → Fin c → Prop)) (i j : Fin c) => r (wire i j) = 1) 0 :=
    Circuit.recode Circuit.input fun b => ⟨⟨b, ()⟩, fun r => (bit_prop b.2.2 _).trans ((by decide : ∀ x : F2, (if x = 1 then 1 else 0) = x) (r b))⟩
  have unload := computes_of (A := largeCost) (reader.comp table) (by rw [len_fun, card_idx, len_F2, largeCost]; circuit)
  obtain ⟨run, fits, sends⟩ : ∃ run : Program (Stored p N rows × Stored p N rows) (Perm (Fin c)), run.cost ≤ R + 2 * largeCost ∧
      ∀ (H : Oracle) Y g, good H Y → run.Sends H ε (value Y ⊠ value (Stored.action (widen le g) Y)) (value g) := by
    apply Program.exists_of
    · intro H Y g hY
      have finds : pass.Sends H ε (value (bits (Y.code, (Stored.action (widen le g) Y).code))) (value (bits (graph g))) := by
        rw [← state_ket (bits (Y.code, _))]
        refine .of_state ε0 ?_
        rw [(isState_ket _).norm₂_eq, mul_one, norm₂_eq_sqrt, value, not_among, Program.normSq_part_among, law H _ (¬· = bits (graph g))]
        refine Real.sqrt_le_iff.2 ⟨ε0, ((close H _).pr_le _).trans (le_trans (add_le_add (Law.pr_mono (K H _) fun _ => mt (congrArg bits)) ?_) (wins H Y g hY))⟩
        linarith [pow_le_pow_left₀ g0 (by linarith : gates ≤ 2 ^ 900) 2]
      have answer := unload.sends (H := H) (bits (graph g))
      rw [show (fun i j => bits (graph g) (wire i j) = 1) = graph g from funext₂ fun i j => by
        rw [show bits (graph g) (wire i j) = _ from bit_prop () (graph g i j)]; simp, reads] at answer
      steps [load.sends₂ (f := fun Y Z : Stored p N rows => bits (Y.code, Z.code)) Y (Stored.action (widen le g) Y), finds, answer]
      simp
    · count_gates; linarith
  refine ⟨_, _, .wire .refl, run, le_rfl, fits, fun H Y => ⟨ket Y, isState_ket Y, ?_, fun g => ?_⟩⟩ <;> rw [state_ket]
  · exact Program.sends_wire _ fun _ _ => rfl
  · unfold errorOn; split_ifs with hY; exacts [sends H Y g hY, run.sends_one]

/-- A code as the search stores it. In the rare case that it is not typical, any stored code stands in for it. -/
def store [Nonempty (Stored p N rows)] (Y : Code p (Fin N)) : Law (Stored p N rows) := if h : IsTypical rows Y then .pure ⟨Y, h⟩ else unif _

theorem store_uniform [Nonempty (Stored p N rows)] (π : Perm (Fin N)) :
    ((randomCode p (Fin N) k).bind store).map (Stored.action (rows := rows) π) = (randomCode p (Fin N) k).bind store := by
  conv_rhs => rw [← randomCode_restrict π⁻¹, Law.map_bind]
  refine (Law.bind_map _ _ _).trans (Law.bind_congr _ fun Y => ?_)
  by_cases h : IsTypical rows Y
  · rw [store, store, dite_eq_left h, dite_eq_left (h.restrict π⁻¹)]; rfl
  · rw [store, store, dite_eq_right h, dite_eq_right fun h' => h (by simpa only [Masks.restrict_mul, inv_mul_cancel, Masks.restrict_one] using h'.restrict π)]
    exact law_bijective (Equiv.bijective _)

theorem pr_store_le [Nonempty (Stored p N rows)] (μ : Law (Code p (Fin N))) (good : Code p (Fin N) → Prop) :
    ((μ.bind store).pr fun Y : Stored p N rows => ¬good Y.code) ≤ μ.pr (¬good ·) + μ.pr (¬IsTypical rows ·) := by
  refine le_trans (Law.ex_mono μ fun Y => ?_) (Law.pr_or_le _ _ _)
  split_ifs with bad
  · exact Law.pr_le_one (store Y) _
  · rw [not_or, not_not, not_not] at bad; simp [store, bad.1, bad.2, Law.ex_pure]

/-- An inverter for all permutations solves code equivalence. -/
theorem not_PCE_of_inverter [Nonempty (Stored p N rows)] {A B : ℝ} {error : LongHash → Stored p N rows → ℝ}
    (inverter : letI := longModel G; HasInverter Stored.action A B error) (fits : A + B + 2 * largeCost ≤ 2 ^ P) (short : N ≤ 2 ^ 14) (small : P ≤ 2000)
    (typical : (randomCode p (Fin N) k).pr (¬IsTypical rows ·) ≤ 0.00001)
    (wins : Mostly fun H => ((randomCode p (Fin N) k).bind store).ex (error H · ^ 2) ≤ 0.4999) : ¬PCE G p N k P := by
  letI := longModel G
  have : Nonempty {Y : Code p (Fin N) // IsTypical rows Y} := ‹Nonempty (Stored p N rows)›.map fun Y => ⟨Y.1, Y.2⟩
  letI := Fintype.ofFinite (Code p (Fin N))
  letI : Register {Y : Code p (Fin N) // IsTypical rows Y} := {}
  obtain ⟨S, _, pre, run, preCost, runCost, spec⟩ := inverter
  have load : Computes largeCost fun Y : {Y : Code p (Fin N) // IsTypical rows Y} => (⟨Y.1, Y.2⟩ : Stored p N rows) :=
    computes_of (Stored.hasCirc_of_code Circuit.val) (by unfold largeCost; circuit)
  obtain ⟨solve, cost, sends⟩ : ∃ solve : Program ({Y // IsTypical rows Y} × {Y // IsTypical rows Y}) (Perm (Fin N)), solve.cost ≤ 2 ^ P ∧
      ∀ H (Y : Code p (Fin N)) (h : IsTypical rows Y) (π : Perm (Fin N)),
        solve.Sends H (error H ⟨_, h.restrict π⟩) (value ⟨Y, h⟩ ⊠ value ⟨_, h.restrict π⟩) (value π) := by
    apply Program.exists_of
    · intro H Y h π
      obtain ⟨ψ, -, stores, finds⟩ := spec H ⟨_, h.restrict π⟩
      have finds := finds π
      rw [show Stored.action π ⟨_, h.restrict π⟩ = ⟨Y, h⟩ from (Stored.action π).apply_symm_apply ⟨Y, h⟩] at finds
      steps [load.sends ⟨Y, h⟩, load.sends ⟨_, h.restrict π⟩, stores, finds]
      simp
    · count_gates; linarith
  refine not_PCE_of_program solve (.refl _) (.refl _) cost small
    (chance := fun H Y π => 1 - (if ¬IsTypical rows Y then 1 else 0) - (store (Y.restrict π)).ex (error H · ^ 2))
    (wins.mono fun H win => ?_) fun H Y π pos => ?_
  · have : ((randomCode p (Fin N) k).ex fun Y => (unif (Perm (Fin N))).ex fun π => (store (Y.restrict π)).ex (error H · ^ 2)) ≤ 0.4999 :=
      (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun π => by rwa [← randomCode_restrict π] at win)
    simp only [Law.ex_sub, Law.ex_const, ← Law.pr_eq]
    linarith
  have h : IsTypical rows Y := by_contra fun h => by
    rw [ite_eq_left h] at pos; linarith [Law.ex_nonneg (store (Y.restrict π)) (error H · ^ 2) fun _ => sq_nonneg _]
  have sends := sends H Y h π
  rw [← value_pair, ← state_ket (_, _)] at sends
  have failure := sends.outcomeProb_le (isState_ket _)
  rw [((solve.runs.isIsometry H).isState_mulVec (isState_ket _)).outcomeProb_not, sub_le_comm] at failure
  refine ⟨(⟨Y, h⟩, ⟨_, h.restrict π⟩), by rintro (_ | _) <;> rfl, le_trans ?_ (failure.trans (outcomeProb_mono _ fun y e => ⟨π, fun _ => e ▸ rfl, rfl⟩))⟩
  simp [store, h, h.restrict π, Law.ex_pure]

/-- What the search needs of the sizes. -/
def Storable (p N k P rows c : ℕ) : Prop :=
  (1000 ≤ N ∧ N ≤ 2 ^ 14 ∧ 305 ≤ k ∧ 2 * k ≤ N ∧ P ≤ 2000 ∧ 32 ≤ rows ∧ rows ≤ c ∧ N ≤ c + 256) ∧
    tailFits N rows (1 / p) (2 * p ^ (k + 1) * 2 ^ 20 : ℕ)

theorem Storable.typical (sizes : Storable p N k P rows c) (le : c ≤ N) : (randomCode p (Fin N) k).pr (¬IsTypical rows ·) ≤ 0.00001 := by
  obtain ⟨⟨long, short, large, even, -, many, early, -⟩, distance⟩ := sizes
  have rigid := pr_automorphism (p := p) (I := Fin N) (h := k) (by simpa) (by simpa) (by simpa using short) large
  have spread := pr_not_fewZeros (p := p) (H := k) (B := (.univ : Finset (Fin N))) (k := rows) (M := 2 ^ 20) (by simpa) (by simp; omega)
    (by rwa [Finset.card_univ, Fintype.card_fin])
  refine ((Law.pr_mono _ fun Y h => ?_).trans (Law.pr_or_le _ _ _)).trans ((add_le_add rigid spread).trans (by norm_num [negligible]))
  exact or_iff_not_imp_left.2 fun none spread => h ⟨fun π e => by_contra fun ne => none ⟨π, ne, e⟩, spread⟩

/-- **The contradiction.** The pass finds every permutation of the first `c` coordinates at the good codes, except with probability about
`ε²`. The good codes form a symmetric set that misses a share `ς` of all codes. -/
theorem not_PCE_of_pass {K : LongHash → Code p (Fin N) × Code p (Fin N) → Law (Fin c → Fin c → Prop)} {R ε ς : ℚ} {good : Code p (Fin N) → Prop}
    {chain : List Step} (sizes : Storable p N k P rows c) (le : c ≤ N) (runs : Quantum G K R) (small : (R : ℝ) ≤ 2 ^ 900) (ε0 : 0 ≤ (ε : ℝ))
    (symmetric : ∀ (π : Perm (Fin N)) (g : Perm (Fin c)) Y, (∀ i, π (i.castLE le) = (g i).castLE le) → good Y → good (Y.restrict π))
    (rare : (randomCode p (Fin N) k).pr (¬good ·) + 0.00001 ≤ ς)
    (wins : Mostly fun H => ∀ Y g, good Y → (K H (Y, Y.restrict ⇑(widen le g)⁻¹)).pr (· ≠ graph g) + 1 / 2 ^ 200 ≤ (ε : ℝ) ^ 2)
    (checked : climbs N rows ((2 ^ P : ℕ) - 2 * largeCost) chain c ⟨0, R + 2 * largeCost, ε⟩ ς) : ¬PCE G p N k P := by
  letI := longModel G
  have typical := sizes.typical le
  obtain ⟨⟨long, short, large, even, smallP, many, early, few⟩, distance⟩ := sizes
  have : Nonempty (Stored p N rows) :=
    let ⟨Y, _, h⟩ := Law.exists_not_of_pr_lt_one _ (typical.trans_lt (by norm_num)); ⟨Y, not_not.1 h⟩
  generalize usual' : (fun H : LongHash => ∀ Y g, good Y → _) = usual at wins
  have inverter := inverter_of_pass (rows := rows) runs small short le ε0 (good := fun H Y => usual H ∧ good Y.code)
    (by subst usual'; exact fun H Y g h => h.1 Y.code g h.2)
  obtain ⟨A, B, error, fits, inverter, mean⟩ := climb (u := N - c) (usual := usual) (good := fun H Y => usual H ∧ good Y.code)
    (Stored.tower short (by omega) (by omega) many) (store_uniform (p := p) (k := k)) checked le (by omega)
    ⟨ε0, HasInverter.mono inverter (by simp) (by simp) fun _ _ => min_le_left _ _⟩
    ⟨fun H Y g h => ⟨h.1, symmetric (widen le g)⁻¹ g⁻¹ _ (widen_low le g⁻¹) h.2⟩,
      fun H Y π fixes h => ⟨h.1, symmetric π⁻¹ 1 _ (fun i => π.symm_apply_eq.2 (fixes _ i.2).symm) h.2⟩⟩
    fun H h => (Law.pr_mono _ fun _ => mt (And.intro h)).trans ((pr_store_le _ good).trans ((add_le_add le_rfl typical).trans rare))
  exact not_PCE_of_inverter inverter (by push_cast at fits; linarith) short smallP typical (wins.mono mean)

end EkexMemory
