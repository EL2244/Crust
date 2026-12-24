import Vrf.Qrom.Counted
import Vrf.Qrom.Proof.Plant.Joins
import Vrf.Qrom.Proof.Plant.Tables
import Vrf.Qrom.Proof.Hide.Unread
import Quantum.Witness.Grover
import Quantum.Textbook.Proof.Basic
/-! # Witnesses and controls for the planting lemma -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open scoped ENNReal

instance {Ω α : Type} : Nonempty (Planting Ω α) := ⟨⟨Empty, fun _ => nofun, fun _ => nofun, fun _ => nofun⟩⟩

/-! ## Four points with values below 16, where 0 is lucky -/
abbrev Hay : Fin 4 → Type := fun _ => Fin 16
def hay (_ : Fin 4) : PMF (Fin 16) := unif _
def needle (g : Table Hay) (z : Fin 4) : Prop := g z = 0
def verify (y : Fin 4) : Prog (Fin 4) Hay Prop := .ask y fun v => .ret (v = 0)
def finds (p : Prog (Fin 4) Hay (Fin 4)) : ℝ := (Env.random hay).Pr (p >>= verify)
def whole : PMF (Table Hay) := Subgaussian.pi hay
def planted : Planting (Table Hay) (Fin 4) := luckyPlanting update hay needle fun y => {y}
def guess : Prog (Fin 4) Hay (Fin 4) := .ret 0
def look : Prog (Fin 4) Hay (Fin 4) := .ask 0 fun v => .ret (if v = 0 then 0 else 1)
def grover : Attacker Unit (Fin 4) Hay (Fin 4) := ⟨Wit.one 4, Wit.first 4, fun _ =>
  .layer {0} (fun x => .ask x fun r => .ret (if r = 0 then 1 else 0)) (.act 3 Wit.reflect .ret)⟩
/-- The premises of Lucky and of Plant hold together at ε = ε' = 1/16, on one game. -/
def Premises : Prop := Rare hay all needle (1 / 16) ∧ (∀ y, Law.Calls all (verify y) 1) ∧
  (∀ g y, ∀ r ∈ (fixed g (logged (verify y))).support, r.1 → ∃ z ∈ r.2, needle g z) ∧
  planted.Covers whole needle ∧ (∀ w, ⨆ z, planted.load id w z ≤ .ofReal (1 / 16)) ∧
  (∀ w, ⨆ y, planted.heap w y ≤ .ofReal (1 / 16)) ∧ ∀ p, wins whole id p needle = finds p
/-- Each term is needed. A guess meets ε' exactly, one classical call passes ε', and one quantum query passes the bound
2/16 for a classical call, under a bound of 9/16. -/
def Terms : Prop := (Counted all all 0 0 0 0 guess ∧ finds guess = 1 / 16) ∧ (Counted all all 0 0 0 1 look ∧ finds look = 31 / 256) ∧
  Counted all all 1 1 1 0 (grover.shadow ()) ∧ finds (grover.shadow ()) = 443 / 2048 ∧ Core.work 1 1 1 * (1 / 16) = 9 / 16
/-- Covers is needed: the empty planting has no load and no heap, and the guess still wins. -/
def NeedsCovers : Prop := ∃ P : Planting (Table Hay) (Fin 4), (∀ w z, P.load id w z = 0) ∧ (∀ w y, P.heap w y = 0) ∧
  0 < wins whole id guess needle
/-- Loads and lucky answers must sit on counted points. If no call counts, look has the counts 0 and passes ε'. -/
def NeedsMarks : Prop := Counted all (fun _ => false) 0 0 0 0 look ∧ (∀ y, Law.Calls (fun _ => false) (verify y) 0) ∧
  1 / 16 < finds look
/-- The share in Rare is needed: if every answer is lucky, a verifier with one call may accept each time. -/
def NeedsShare : Prop := let accept (y : Fin 4) : Prog (Fin 4) Hay Prop := .ask y fun _ => .ret True
  (∀ y, Law.Calls all (accept y) 1) ∧ (∀ g y, ∀ r ∈ (fixed g (logged (accept y))).support, r.1 → ∃ z ∈ r.2, True) ∧
  (Env.random hay).Pr (guess >>= accept) = 1
/-- PlantFrom needs a first vector that the planting keeps. This one is 0 unless the point 0 is lucky: the weighed loads
and heaps fall to 1/256, and the guess keeps 1/16. -/
def NeedsKept : Prop := ∃ (S : Regs) (ψ : Table Hay → S.Basis → ℂ),
  mean whole (fun w => (⨆ z, planted.load id w z) * .ofReal (mass (ψ w))) ≤ .ofReal (1 / 256) ∧
  mean whole (fun w => (⨆ y, planted.heap w y) * .ofReal (mass (ψ w))) ≤ .ofReal (1 / 256) ∧
  mean whole (fun w => mean (fixed w ((Tree.ret 0 : Tree S _ Hay (Fin 4)).shadow (ψ w))) (fun y => ind (needle w y)) *
    .ofReal (mass (ψ w))) = .ofReal (1 / 16)
/-- LuckyBeside: a free oracle tells a drawn value, which is the lucky answer. The bound 1/16 is met. -/
def Beside : Prop :=
  let check (y : Fin 4) : Prog (Fin 4 ⊕ Unit) (Two Hay fun _ => Fin 16) Prop :=
    .ask (.inl y) fun u => .ask (.inr ()) fun v => .ret (u = v)
  (∀ w, Rare hay all (fun g z => g z = w) (1 / 16)) ∧ (∀ y, Law.Calls (Sum.elim all fun _ => false) (check y) 1) ∧
  (Core.beside (.random hay) (Core.table (unif (Fin 16)) fun w _ => w)).Pr (.ret 0 >>= check) = 1 / 16

/-! ## A permutation table, and hosts -/
/-- For each point z, the permutation with z planted as a fixed point. -/
def fixing (X : Type) [Fintype X] [Nonempty X] : Planting (Equiv.Perm X) X :=
  ⟨X, fun _ z => unif X z, fun π z => Equiv.swap (π z) z * π, fun _ z y => y = z⟩
/-- The planting covers "find a fixed point" of a uniform permutation that is called in both directions, with load 2/N
and heap 1/N. A guess meets the heap exactly. -/
def Permuted : Prop := ∀ (X : Type) [Fintype X] [Nonempty X], let N : ℝ≥0∞ := Fintype.card X
  (fixing X).Covers (unif _) (fun π y => π y = y) ∧ (∀ π z, (fixing X).load (V := fun _ => X) Core.both π z ≤ N⁻¹ + N⁻¹) ∧
  (∀ π y, (fixing X).heap π y ≤ N⁻¹) ∧ ∀ x, wins (V := fun _ => X) (unif _) Core.both (.ret x) (fun π y => π y = y) = (N⁻¹).toReal
/-- Family on eight hosts, each with one marked point. One classical call and a guess meet ε' + h ε = 2/8 exactly. -/
def Hosts : Prop := let H (i x : Fin 8) (s : Unit) : PMF (Bool × Unit) := .pure (decide (x = i), s)
  let p : Prog (Fin 8) (fun _ => Bool) (Fin 8) := .ask 0 fun r => .ret (if r then 0 else 1)
  Counted all all 0 0 0 1 p ∧ (∀ i, Still all (H i)) ∧ (∀ x s, ∑' i, unif (Fin 8) i * ind (H i x s ≠ .pure (false, s)) ≤ 8⁻¹) ∧
  (∀ y, ∑' i, unif (Fin 8) i * ind (y = i) ≤ 8⁻¹) ∧
  ∑' i, unif (Fin 8) i * mean (lawWith (H i) p ()) (fun y => ind (y.1 = i)) = 8⁻¹ + 8⁻¹
def PlantClaim : Prop := Premises ∧ Terms ∧ NeedsCovers ∧ NeedsMarks ∧ NeedsShare ∧ NeedsKept ∧ Beside ∧ Permuted ∧ Hosts

theorem sixteenth : ENNReal.ofReal (1 / 16) = 16⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
theorem share (w : Fin 16) : mean (unif (Fin 16)) (fun v => ind (v = w)) = .ofReal (1 / 16) := by
  rw [mean_ind_eq, unif_apply, sixteenth]; simp
theorem rare (w : Fin 16) : Rare hay all (fun g z => g z = w) (1 / 16) :=
  ⟨fun _ _ _ => rfl, fun g z => by simp only [upd_self]; exact (share w).le⟩
theorem finds_eq (p) : finds p = (mean (lazy hay (p.bind verify) fun _ => none) ind).toReal := by
  rw [finds, Env.Pr, Env.law_random, mean_ind_true]; rfl
theorem wins_eq (p) : wins whole id p needle = finds p := by
  rw [finds, Env.Pr, law_random_pi, ← mean_ind_true, mean_bind]
  refine congrArg _ (congrArg _ (funext fun g => .trans ?_ (mean_fixed_bind g p verify ind).symm))
  exact congrArg _ (funext fun y => (mean_pure _ ind).symm)
theorem premises : Premises := by
  obtain ⟨c, l, -, h⟩ := luckyPlants _ _ _ _ whole id update hay all needle (fun y : Fin 4 => {y}) _
    ⟨fun _ _ _ _ => by simp only [id]; congr; exact Subsingleton.elim .., fun w z v _ => by simp, fun w z _ => by simp only [whole, id]; convert pi_fresh hay w z⟩
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) fun w z => by simp only [needle, update_self]; exact (share 0).le
  refine ⟨rare 0, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun g y r hr u => ?_, fun w y u => c w y ⟨y, by simp, u⟩,
    fun w => iSup_le (l w), fun w => iSup_le fun y => (h w y).trans (by simp), wins_eq⟩
  cases (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨y, by simp, u⟩
theorem last (y : Fin 4) {T} (e : T y = none) : mean (lazy hay (verify y) T) ind = .ofReal (1 / 16) := by
  rw [verify, lazy_ask_none _ e, mean_bind]
  exact (congrArg _ (funext fun v => mean_pure _ ind)).trans (share 0)
theorem finds_guess : finds guess = 1 / 16 :=
  (finds_eq _).trans ((congrArg _ (last 0 rfl)).trans (ENNReal.toReal_ofReal (by norm_num)))
theorem finds_look : finds look = 31 / 256 := by
  have e (v : Fin 16) (T : Tab Hay) (h0 : T 0 = some v) (h1 : T 1 = none) :
      mean (lazy hay (verify (if v = 0 then 0 else 1)) T) ind = .ofReal (if v = 0 then 1 else 1 / 16) := by
    split
    · rw [verify, lazy_ask_some _ h0]
      exact (mean_pure _ ind).trans ((ind_pos ‹_›).trans ENNReal.ofReal_one.symm)
    · exact last 1 h1
  rw [finds_eq]
  refine (congrArg (fun p => (mean p ind).toReal) (lazy_ask_none (z := 0) _ rfl)).trans ?_
  rw [mean_bind]
  refine (congrArg (fun f => (mean (unif (Fin 16)) f).toReal) (funext fun v => e v _ (upd_self ..)
    (upd_ne (show (1 : Fin 4) ≠ 0 by decide) ..))).trans ?_
  rw [mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by split <;> norm_num, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => by split <;> norm_num)]
  simp [Fin.sum_univ_succ]; norm_num
/-- After Textbook.Witness.grover_holds of note 000001, at the share 1/16. -/
theorem finds_grover : finds (grover.shadow ()) = 443 / 2048 := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  rw [finds_eq, ← avg_eq_mean, ← Textbook.lazy_rename (R := Hay) hay (Wit.laws 15) .inr (fun _ y => y) Sum.inr_injective
    fun _ => PMF.map_id _, Wit.avg_eq _ _ Wit.four _ (fun v => .ofReal (Wit.hits v)) fun g => ?_, Wit.lazy_four _ fun _ => rfl,
    ← Wit.found_eq, (Wit.finds 15).2.2.2, ENNReal.toReal_ofReal (by norm_num)]
  · norm_num
  rw [Textbook.fixed_via (v := fun x => g (.inr x)) fun _ => rfl]
  refine (Wit.val_every (S := Wit.one 4) (fun p : Prog (Fin 4) Hay (Fin 4) => avg (fixed (fun x => g (.inr x))
    (p.bind verify)) ind) (fun x => g (.inr x)) (fun _ => True) (fun _ _ _ => rfl) id _ (fun _ => trivial) _).trans ?_
  refine (avg_bind (born Wit.reflect (Wit.post 4 fun x => Wit.mark (m := 15) (g (.inr x))))
    (fun i => PMF.pure (g (.inr i) = (0 : Fin 16))) _).trans (Eq.trans ?_ (avg_pure _ _).symm)
  rw [show (![_, _, _, _] : Fin 4 → ZMod 2) = fun x => Wit.mark (m := 15) (g (.inr x)) from funext fun x => by fin_cases x <;> rfl,
    tsum_fintype, Wit.hits, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Wit.weight_nonneg _ i) (by split <;> norm_num)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Wit.born_eq _ _ _ (Wit.mass_shift_first (by norm_num) _) (Wit.mass_reflect _) (Wit.weight_nonneg _) (Wit.sum_weight _),
    ENNReal.ofReal_mul (Wit.weight_nonneg _ i), avg_pure]
  by_cases h : g (.inr i) = (0 : Fin 16) <;> simp [Wit.mark, ind, h, e]
theorem terms : Terms := by
  refine ⟨⟨.classical trivial, finds_guess⟩, ⟨.classical ⟨le_rfl, fun _ => trivial⟩, finds_look⟩,
    counted_tree (t := grover.tree ()) (Wit.mass_first (by norm_num)) ⟨fun x => ⟨rfl, le_rfl, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl,
      Wit.reflect_keeps.trans (Wit.one_any _ _), fun _ => trivial⟩ (.refl _), finds_grover, ?_⟩
  norm_num [Core.work]
theorem needsCovers : NeedsCovers := ⟨⟨Empty, fun _ => nofun, fun _ => nofun, fun _ => nofun⟩, fun _ _ => tsum_empty,
  fun _ _ => tsum_empty, by rw [wins_eq, finds_guess]; norm_num⟩
theorem needsMarks : NeedsMarks :=
  ⟨.classical (calls_none _), fun _ => calls_none _, by rw [finds_look]; norm_num⟩
theorem needsShare : NeedsShare := by
  refine ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun g y r hr _ => ?_, ?_⟩
  · cases (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨y, by simp, trivial⟩
  · rw [Env.Pr, Env.law_random]
    refine (congrArg (fun p : PMF Prop => (p True).toReal) ((lazy_ask_none (ν := hay) (z := 0) (fun _ => .ret True) rfl).trans
      (PMF.bind_const (hay 0) (.pure True)))).trans ?_
    simp
theorem needsKept : NeedsKept := by
  have m (w : Table Hay) : ENNReal.ofReal (mass (S := bare) fun _ => if needle w 0 then 1 else 0) = ind (needle w 0) := by
    by_cases h : needle w 0
    · simp only [h, if_true, mass_bare, ENNReal.ofReal_one, ind_true]
    · simp [h, mass, ind]
  have one : mean whole (fun w => ind (needle w 0)) = .ofReal (1 / 16) := by
    rw [← finds_guess, ← wins_eq, wins, ENNReal.ofReal_toReal (mean_ne_top _ fun _ => mean_ind_le_one _ _)]
    exact congrArg _ (funext fun w => (mean_pure 0 fun y => ind (needle w y)).symm)
  have small {f : Table Hay → ℝ≥0∞} (u : ∀ w, f w ≤ .ofReal (1 / 16)) : mean whole (fun w => f w * ind (needle w 0)) ≤ .ofReal (1 / 256) := by
    refine (mean_mono _ fun w _ => mul_le_mul_left (u w) _).trans (le_of_eq ?_)
    rw [mean_mul, one, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  refine ⟨bare, fun w _ => if needle w 0 then 1 else 0, ?_⟩
  simp only [m]
  refine ⟨small premises.2.2.2.2.1, small premises.2.2.2.2.2.1, .trans (congrArg _ (funext fun w => ?_)) one⟩
  refine (congrArg (· * _) (mean_pure 0 fun y => ind (needle w y))).trans ?_
  rw [← ind_and, and_self]
theorem beside : Beside := by
  refine ⟨rare, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  rw [Env.Pr, law_beside, ← mean_ind_true, mean_bind]
  refine (congrArg _ ((congrArg _ (funext fun w => ?_)).trans (mean_const _ (.ofReal (1 / 16))))).trans
    (ENNReal.toReal_ofReal (by norm_num))
  rw [Env.law_random]
  refine (congrArg (mean · ind) (lazy_ask_none (z := 0) _ rfl)).trans ((mean_bind ..).trans ?_)
  exact (congrArg _ (funext fun v => mean_pure _ ind)).trans (share w)
theorem permuted : Permuted := by
  intro X _ _ N
  have two (a b : X) {E : X → Prop} (u : ∀ z, E z → z = a ∨ z = b) : mean (unif X) (fun z => ind (E z)) ≤ N⁻¹ + N⁻¹ :=
    (mean_ind_mono _ fun z _ => u z).trans ((mean_ind_or_le ..).trans (by simp only [mean_ind_eq, unif_apply]; rfl))
  refine ⟨fun π y u => ?_, fun π z => ?_, fun π y => ?_, fun x => congrArg ENNReal.toReal ?_⟩
  · have at' (v : X) : (Equiv.swap v y * π) y = v := by simp [u]
    refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun v : X => ((Equiv.swap v y * π, y) : _ × (fixing X).ι)) (fun v v' e => ?_) _)
    · refine (mean_const (unif X) _).symm.trans (tsum_congr fun v => ?_)
      show _ = unif _ (Equiv.swap v y * π) * unif X y * ind (Equiv.swap ((Equiv.swap v y * π) y) y * (Equiv.swap v y * π) = π ∧ y = y)
      rw [at', ind_pos ⟨Equiv.swap_mul_self_mul .., rfl⟩, mul_one, mul_comm]
      simp only [unif_apply]
    · exact (at' v).symm.trans ((congrArg (·.1 y) e).trans (at' v'))
  · rcases z with ⟨_ | _, x⟩
    · refine two x (π.symm x) fun z u => ?_
      by_contra! n
      refine u (show π.symm (Equiv.swap (π z) z x) = π.symm x from congrArg _ (Equiv.swap_apply_of_ne_of_ne ?_ n.1.symm))
      rintro rfl; simp at n
    · refine two x (π x) fun z u => ?_
      by_contra! n
      exact u (Equiv.swap_apply_of_ne_of_ne (π.injective.ne n.1.symm) n.2.symm)
  · exact (mean_ind_mono (unif X) fun z _ (u : y = z) => u.symm).trans ((mean_ind_eq ..).trans_le (unif_apply _).le)
  · have all (v : X) : mean (unif (Equiv.Perm X)) (fun π => ind (π x = x)) = mean (unif (Equiv.Perm X)) fun π => ind (v = π x) := by
      rw [← mean_unif_equiv (Equiv.mulLeft (Equiv.swap v x))]
      refine congrArg _ (funext fun π => ind_congr ?_)
      exact Equiv.swap_apply_eq_iff.trans (by rw [Equiv.swap_apply_right, eq_comm])
    refine (congrArg _ (funext fun π : Equiv.Perm X => mean_pure x fun y => ind (π y = y))).trans ?_
    rw [← mean_const (unif X) (mean _ _), funext all, mean_comm]
    simp only [mean_ind_eq, unif_apply, mean_const]; rfl
theorem hosts : Hosts := by
  unfold Hosts
  intro H p
  have one (y : Fin 8) : mean (unif (Fin 8)) (fun i => ind (i = y)) = 8⁻¹ := by rw [mean_ind_eq, unif_apply]; simp
  refine ⟨.classical ⟨le_rfl, fun _ => trivial⟩, fun i x s _ => ⟨_, rfl⟩, fun x s => (mean_ind_mono _ fun i _ u => ?_).trans (one x).le,
    fun y => (mean_ind_mono _ fun i _ u => u.symm).trans (one y).le, ?_⟩
  · by_contra n
    exact u (by simp only [H, decide_eq_false (Ne.symm n)])
  · refine .trans (congrArg (mean (unif (Fin 8))) (funext fun i => ?_)) ((mean_add ..).trans (congrArg₂ _ (one 0) (one 1)))
    simp only [p, H, lawWith, PMF.pure_bind, mean_pure]
    fin_cases i <;> simp [ind]
theorem plantClaim : PlantClaim :=
  ⟨premises, terms, needsCovers, needsMarks, needsShare, needsKept, beside, permuted, hosts⟩
end Vrf.Qrom.Witness
