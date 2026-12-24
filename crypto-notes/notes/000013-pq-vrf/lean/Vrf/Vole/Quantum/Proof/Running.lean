import Vrf.Vole.Quantum.Proof.Trace
import Vrf.Vole.Count.Proof.Random
import Vrf.Vole.Count.Proof.Writes
import Vrf.Qrom.Plant
/-! # Adaptive soundness with a running transcript -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function
open Quantum (Tabled Still)
open scoped ENNReal
variable {Ω Z G K Y α : Type} {V : Z → Type} {RG : G → Type} {τ : PMF Ω} {tab : Ω → Table V} {ν : (z : Z) → PMF (V z)}
  {E : Env G RG} {a : G → Bool} {o m m' : Z → Bool} {ε ε' δ δ' : ℝ} {q d h : ℕ}

theorem withTable_ne {σ} {H : (x : G) → σ → PMF (RG x × σ)} {g g' : Table V} {c s} (e : withTable H g c s ≠ withTable H g' c s) :
    ∃ z, c = .inl z ∧ g z ≠ g' z := by
  cases c with
  | inl z => exact ⟨z, rfl, fun k => e (by simp only [withTable, k])⟩
  | inr x => exact (e rfl).elim
/-- Planting beside a side world. -/
theorem plant_beside {P : Planting Ω α} {win} (s : Serves P τ tab win m ε ε') (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (mo : ∀ z, m z → o z)
    (t : Tabled E a) {p : Prog (Z ⊕ G) (Two V RG) α} (pl : Player a o q d h p) :
    mean τ (fun w => mean (E.law (given (tab w) p)) fun y => ind (win w y)) ≤ .ofReal ((√(ε' + h * ε) + 2 * √(q * d * ε)) ^ 2) := by
  refine mixed_le t τ _ (fun w y => ind (win w y)) fun σ H u still => ?_
  have c := covered s.1 (fun w => (lawWith (withTable H (tab w)) p u).map Prod.fst) fun _ => 1
  simp only [mul_one, Common.mean_map] at c
  simp only [law_given]
  refine c.trans (mean_le τ fun w _ => ?_)
  let T i := if P.weight w i = 0 then tab w else tab (P.altered w i)
  have st (g : Table V) : Still (Sum.elim Qrom.all a) (withTable H g) := fun
    | .inl z, _, _ => ⟨g z, rfl⟩
    | .inr x, u, hx => still x u hx
  have ld (x u) : ∑' i, P.weight w i * ind (withTable H (T i) x u ≠ withTable H (tab w) x u) ≤
      (x.elim (P.load tab w) fun _ => 0) := by
    cases x with
    | inr x => simp [withTable]
    | inl z =>
      refine ENNReal.tsum_le_tsum fun i => ?_
      by_cases e : P.weight w i = 0
      · simp [e]
      · refine mul_le_mul_right (ind_mono fun k => ?_) _
        obtain ⟨_, ⟨⟩, k⟩ := withTable_ne k
        simpa only [T, if_neg e] using k
  have := family _ α σ P.ι _ (withTable H (tab w)) (fun i => withTable H (T i)) (P.weight w) (fun i y => ind (P.outputs w i y.1))
    p u _ _ 1 q d h ε ε' h0 h0' pl (st _) (fun _ => st _) (fun i x u hx => by_contra fun k => ?_)
    (fun x u => (ld x u).trans (by cases x <;> [exact s.2.2.1 w _; exact zero_le])) (fun _ _ => ind_le_one _) fun y => s.2.2.2 w y.1
  · rw [Nat.cast_one, one_mul] at this
    refine le_trans (le_of_eq (tsum_congr fun i => ?_)) this
    by_cases e : P.weight w i = 0 <;> simp [T, e]
  · obtain ⟨z, rfl, k'⟩ := withTable_ne k
    have z0 := (ENNReal.le_tsum i).trans ((ld (.inl z) u).trans (s.2.1 w z fun k => hx (mo z k)).le)
    rw [ind_pos k, mul_one, nonpos_iff_eq_zero] at z0
    exact k' (by simp only [T, if_pos z0])
/-- The same on random oracles with any domain. -/
theorem serve_le {p : Prog (Z ⊕ G) (Two V RG) α} {test} {win : Table V → α → Prop} (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (t : Tabled E a)
    (pl : Player a o q d h p) (imp : Implies ν E p test win) (need : α → List Z)
    (plant : ∀ l : List Z, ∃ P m, (∀ z, m z → o z) ∧ Serves P (drawOn ν l) id (fun g y => win g y ∧ ∀ z ∈ need y, z ∈ l) m ε ε') :
    passes ν E p test ≤ .ofReal ((√(ε' + h * ε) + 2 * √(q * d * ε)) ^ 2) := by
  rw [passes, law_map, ← mean_ind_true, Common.mean_map]
  refine beside_le ν E p _ need fun l => ?_
  obtain ⟨P, m, mo, s⟩ := plant l
  refine le_trans (mean_mono _ fun g hg => mean_mono _ fun y hy => ?_) (plant_beside s h0 h0' mo t pl)
  rw [← ind_and]
  exact ind_mono fun k => ⟨imp g (drawOn_fits ν l g hg) y hy k.1, k.2⟩

theorem _root_.Vrf.Vole.Count.Serves.join {P P' : Planting Ω α} {win win'} (s : Serves P τ tab win m ε ε')
    (s' : Serves P' τ tab win' m' δ δ') (h0 : 0 ≤ ε') (h0' : 0 ≤ δ') (apart : ∀ z, m z → ¬ m' z) :
    Serves (P.join P') τ tab (fun w y => win w y ∨ win' w y) (fun z => m z || m' z) (max ε δ) (ε' + δ') := by
  obtain ⟨cov, j⟩ := joins Ω Z α V τ tab P P' win win'
  refine ⟨cov s.1 s'.1, fun w z hz => ?_, fun w z => ?_, fun w y => ?_⟩
  · simp only [Bool.or_eq_true, not_or] at hz
    rw [(j w).1, s.2.1 w z hz.1, s'.2.1 w z hz.2, add_zero]
  · rw [(j w).1]
    by_cases e : m z
    · rw [s'.2.1 w z (apart z e), add_zero]; exact (s.2.2.1 w z).trans (ENNReal.ofReal_le_ofReal (le_max_left ..))
    · rw [s.2.1 w z e, zero_add]; exact (s'.2.2.1 w z).trans (ENNReal.ofReal_le_ofReal (le_max_right ..))
  · rw [(j w).2.1, ENNReal.ofReal_add h0 h0']; exact add_le_add (s.2.2.2 w y) (s'.2.2.2 w y)
theorem _root_.Vrf.Vole.Count.Serves.weaken {P : Planting Ω α} {win win'} (s : Serves P τ tab win m ε ε') (k : ∀ w y, win' w y → win w y) :
    Serves P τ tab win' m ε ε' := ⟨fun w y u => s.1 w y (k w y u), s.2⟩
/-- A planting for outputs that may be missing. -/
theorem _root_.Vrf.Vole.Count.Serves.opt {P : Planting Ω Y} {win} (s : Serves P τ tab win m ε ε') :
    ∃ P' : Planting Ω (Option Y), Serves P' τ tab (fun w y => ∃ v, y = some v ∧ win w v) m ε ε' := by
  refine ⟨⟨P.ι, P.weight, P.altered, fun w i y => ∃ v, y = some v ∧ P.outputs w i v⟩, ?_, s.2.1, s.2.2.1, fun w y => ?_⟩
  · rintro w _ ⟨v, rfl, u⟩; simpa using s.1 w v u
  · cases y with
    | none => simp [Planting.heap]
    | some v => simpa [Planting.heap] using s.2.2.2 w v
/-- A planting that is ready once the table holds the marked points. -/
theorem Planted.on {win : Table V → Y → Prop} (h : Planted ν m win ε ε') (l : List Z) : ∃ P : Planting (Table V) Y,
    Serves P (drawOn ν l) id (fun g y => win g y ∧ ∀ z ∈ h.1.toFinset.toList, z ∈ l) m ε ε' := by
  by_cases e : ∀ z ∈ h.1.toFinset.toList, z ∈ l
  · obtain ⟨P, s⟩ := h.2 _ _ id update m (fresh_drawOn ν fun z hz => e z (by simpa using hz)) fun _ => id
    exact ⟨P, s.weaken fun _ _ u => u.1⟩
  · exact ⟨⟨Empty, nofun, nofun, nofun⟩, fun _ _ u => (e u.2).elim, fun _ _ _ => tsum_empty, fun _ _ => tsum_empty.le.trans zero_le,
      fun _ _ => tsum_empty.le.trans zero_le⟩

/-- The planting for lucky cells. -/
theorem cells_serve [∀ z, Fintype (V z)] (cell : Z → K) [∀ k, Fintype (Fib cell k)] {o : K → Bool} {lucky : Table V → K → Prop}
    (h0 : 0 ≤ ε) (lo : ∀ g k, lucky g k → o k)
    (rare : ∀ g k, mean (cellLaw cell ν k) (fun w => ind (lucky (putCell cell g k w) k)) ≤ .ofReal ε)
    (names : Y → Finset K) {r : ℕ} (few : ∀ y, (names y).card ≤ r) (l : List Z) : ∃ P : Planting (Table V) Y,
    Serves P (drawOn ν l) id (fun g y => ∃ k ∈ names y, lucky g k ∧ ∀ z, cell z = k → z ∈ l) (fun z => o (cell z)) ε (r * ε) := by
  let P : Planting (Table V) Y := ⟨Σ k, Ans cell V k, fun g c => cellLaw cell ν c.1 c.2 * ind (lucky (putCell cell g c.1 c.2) c.1),
    fun g c => putCell cell g c.1 c.2, fun _ c y => c.1 ∈ names y⟩
  have ld (g z) : P.load id g z ≤ mean (cellLaw cell ν (cell z)) fun w => ind (lucky (putCell cell g _ w) (cell z)) := by
    rw [Planting.load, ENNReal.tsum_sigma', tsum_eq_single (cell z) fun k hk => ENNReal.tsum_eq_zero.2 fun w => by
      simp [P, putCell, hk.symm]]
    exact ENNReal.tsum_le_tsum fun w => mul_le_of_le_one_right' (ind_le_one _)
  refine ⟨P, ?_, fun g z hz => le_antisymm ((ld g z).trans ?_) zero_le, fun g z => (ld g z).trans (rare ..), fun g y => ?_⟩
  · rintro g y ⟨k, hk, lk, inside⟩
    rw [← mean_ind_eq, redraw_set ν (cell · = k) inside, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun g' => ?_
    simp only [mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
    refine mul_le_mul_right (le_trans ?_ (ENNReal.le_tsum k)) _
    refine ENNReal.tsum_le_tsum fun w => ?_
    simp only [P, mul_assoc, ← ind_and]
    exact mul_le_mul_right (ind_mono fun e => ⟨(show putCell cell g' k w = g from e) ▸ lk, e, hk⟩) _
  · simp [fun w => ind_neg fun u => hz (lo (putCell cell g _ w) _ u)]
  · rw [Planting.heap, ENNReal.tsum_sigma', tsum_eq_sum (s := names y) fun k hk => by simp [P, ind_neg hk],
      ENNReal.ofReal_mul (Nat.cast_nonneg r), ENNReal.ofReal_natCast]
    refine (Finset.sum_le_card_nsmul _ _ (.ofReal ε) fun k _ => le_trans (ENNReal.tsum_le_tsum fun w => ?_) (rare g k)).trans ?_
    · exact mul_le_of_le_one_right' (ind_le_one _)
    · rw [nsmul_eq_mul]; exact mul_le_mul_left (Nat.cast_le.2 (few y)) _

theorem root_le_work (h0 : 0 ≤ ε) {n : ℝ} (hn : ε' ≤ n * ε) (q d h : ℝ) :
    (√(ε' + h * ε) + 2 * √(q * d * ε)) ^ 2 ≤ Core.work q d (h + n) * ε := by
  rw [work_mul h0]; gcongr; linarith

theorem running_holds : Running := by
  intro Z G K α Y V RG _ ν E a P C _ o m win names p q d h n r r₀ ε ε₀ h0 h0' t ok pt apart few o' pl okP f
  have m0 : 0 ≤ max ε ε₀ := le_max_of_le_left h0
  rw [P.cheats_eq]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg _) m0) ?_
  refine (serve_le (ε' := r₀ * ε₀ + r * ε) m0 (by positivity) t (PublicCoin.play_player ν okP pl) (PublicCoin.play_implies ν okP E p f)
    (fun y => pt.1.toFinset.toList ++ y.elim [] fun y => (names y).toList.flatMap fun k =>
      (Finset.univ.toList (α := C.Cell k)).map Subtype.val) fun l => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨P₀, s₀⟩ := pt.on l
    obtain ⟨P₁, s₁⟩ := cells_serve (ν := ν) C.cell (lucky := fun g k => C.lucky g Fin.elim0 k) h0 (fun g k u => (ok.last g _ k u).1)
      (fun g k => ok.rare g _ k) names few l
    obtain ⟨P', s⟩ := (s₀.join s₁ (by positivity) (by positivity) apart).opt
    refine ⟨P', o', fun _ => id, (max_comm ε ε₀ ▸ s).weaken ?_⟩
    rintro g _ ⟨⟨y, rfl, u⟩, inside⟩
    refine ⟨y, rfl, u.imp (fun u => ⟨u, fun z hz => inside z (List.mem_append_left _ hz)⟩) ?_⟩
    rintro ⟨k, hk, lk⟩
    exact ⟨k, hk, lk, fun z e => inside z (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, Finset.mem_toList.2 hk,
      List.mem_map.2 ⟨⟨z, e⟩, by simp, rfl⟩⟩))⟩
  · refine (root_le_work (n := r + r₀) m0 ?_ ..).trans_eq (by push_cast; rw [add_assoc (h + n : ℝ)])
    rw [add_mul, add_comm]
    gcongr <;> simp
end Vrf.Vole
