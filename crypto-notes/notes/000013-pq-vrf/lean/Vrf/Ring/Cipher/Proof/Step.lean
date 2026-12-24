import Vrf.Ring.Cipher.Proof.Desk
/-! # The planting in the cipher

As Vole/Proof/Quantum/CipherStep.lean and CipherGap.lean, for any kernels. -/
noncomputable section
namespace Vrf.Ring.Grid.Kers
open Classical Common Common.Subgaussian Function Vrf.Vole Vrf.Vole.Plant Fintype Late Qrom Nizk
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd instBEqProd
variable {F : Grid} {St O Z P G α : Type} {V : Z → Type} {RG : G → Type} {x : Kers F St O} (side : Table RG) (rep : O → Option P)
  (see : Notes St O → Table V) (p : Asker RG (F.Pts V) St Unit P α)
/-- A desk whose notes carry more than the kernel's output. -/
abbrev desk' {A : Type} (E : F.Cip) (sv : St → Notes St (O × A) → PMF (O × A)) :=
  lawWith (counter side False (fun y => rep y.1) (fun l => look see E (read Prod.fst l)) sv) p []
/-- The desk that the player sees, with the kernel f. -/
def seen (f : F.Cip → St → PMF O) (E : F.Cip) := lawWith (counter side False rep (look see E) fun s _ => f E s) p []
abbrev late (E : F.Cip) := Common.under (rand (F.cells x.μ)) (clerk side False (fun y => rep y.1) (fun l => look see E (read Prod.fst l)) (x.sv E))
theorem late_fresh (E) (φ : α × Notes St x.Nt → ℝ≥0∞) : mean (lawWith (late side rep see E) p ([], fun _ => none)) (fun r => φ (r.1, r.2.1)) =
    mean (desk' side rep see p E (x.fresh E)) φ := by
  have := clerk_fresh (once := False) (rep' := fun y => rep y.1) (side := side) (rep := fun y => rep y.1) (look := fun l => look see E (read Prod.fst l))
    (look' := fun l => look see E (read Prod.fst l)) (sv' := x.fresh E) id
    (F.cells x.μ) (fun _ => rfl) (by simp [Late.read]) inv_start (fun s l T _ => inv_keeps E s l T) (fun s l T _ i ψ => by
      rw [sv_law E s l i, fresh]
      simp [mean_map, Late.read]) p φ
  simpa only [Late.read, Prod.map_id, List.map_id] using this
theorem fresh_sim (E) (φ : α × Notes St O → ℝ≥0∞) : mean (desk' side rep see p E (x.fresh E)) (fun r => φ (r.1, read Prod.fst r.2)) =
    mean (seen side rep see p x.sims E) φ := by
  refine Eq.trans (late_fresh (x := x) side rep see p E fun r => φ (r.1, Late.read Prod.fst r.2)).symm ?_
  exact clerk_fresh (side := side) (once := False) (rep := fun y : x.Nt => rep y.1) (look := fun l => look see E (read Prod.fst l)) (rep' := rep)
    (look' := look see E) (sv := x.sv E) (sv' := fun s _ => x.sims E s)
    (Inv := x.Inv) Prod.fst (F.cells x.μ) (fun _ => rfl) (fun _ => rfl) inv_start (fun s l T _ => inv_keeps E s l T)
    (fun s l T _ i ψ => (sv_law E s l i fun r => ψ r.1.1).trans (by simp only [sims, mean_bind])) p φ
theorem code_law (E s l) (T : Over (F.Cells x.μ)) (i : ∀ k, cnt l k.1 ≤ k.2 → T (.inl k) = none ∧ T (.inr k) = none)
    (ψ : (O × F.B) × Over (F.Cells x.μ) → ℝ≥0∞) : mean (lawWith (rand (F.cells x.μ)) (x.realCode E s l) T) ψ = mean (unif F.B) fun b =>
      (x.seat l b).elim (mean (unif (F.Pl × (F.Coord → F.M))) fun a => mean (x.left s b a.1 a.2 E) fun o => ψ ((o, b), T)) fun k =>
        mean (unif F.Show) fun w => mean (unif (F.Hid → F.M)) fun u => mean (x.left s b w.1 (Sum.elim u w.2) E) fun o =>
          ψ ((o, b), update (update T (.inl k) (some w)) (.inr k) (some u)) := by
  rw [realCode, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun y => ?_)
  rcases e : x.seat l y with _ | k <;> simp only [Option.elim_some, Option.elim_none]
  · simp only [mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_sample]
  · have := i k (seat_some e).2.ge
    erw [LawfulMonad.bind_assoc, rand_new this.1]
    refine congrArg _ (funext fun w => ?_)
    erw [LawfulMonad.bind_assoc, rand_new ((update_of_ne Sum.inr_ne_inl ..).trans this.2)]
    refine congrArg _ (funext fun u => ?_)
    erw [LawfulMonad.pure_bind, mean_lawWith_map, mean_lawWith_sample]
theorem real_mid (E) (φ : α → ℝ≥0∞) : (mean (pi (F.cells x.μ)) fun c =>
    mean (desk' side rep see p E (x.real E (plans c) (seeds c))) fun r => φ r.1) = mean (seen side rep see p x.mids E) fun r => φ r.1 := by
  have e (c) : x.real E (plans c) (seeds c) = fun s l => fixed c (x.realCode E s l) := by
    funext s l
    rw [realCode, fixed_bind, Math.fixed_sample]
    refine congrArg _ (funext fun y => ?_)
    simp only [fixed_bind, Vole.fixed_map, Math.fixed_sample]
    rcases x.seat l y with _ | k
    · simp only [Option.elim_none, Math.fixed_sample, PMF.map_bind]
    · simp only [Option.elim_some, fixed_bind, Math.fixed_call, PMF.pure_bind, Math.fixed_pure]
      rw [show (fun a => seeds c (k, a)) = Sum.elim (c (.inr k)) (c (.inl k)).2 from funext fun a => by cases a <;> rfl]; rfl
  simp only [e]
  rw [eager_clerk (F.cells x.μ) p fun r _ => φ r.1]
  simp only [mean_const]
  refine clerk_fresh (side := side) (once := False) (rep := fun y : O × F.B => rep y.1) (look := fun l => look see E (read Prod.fst l)) (rep' := rep)
    (look' := look see E) (sv := x.realCode E) (sv' := fun s _ => x.mids E s)
    (Inv := fun l T => ∀ k, cnt l k.1 ≤ k.2 → T (.inl k) = none ∧ T (.inr k) = none) Prod.fst (F.cells x.μ)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun s l T _ i r hr => ?_) (fun s l T _ i ψ => ?_) p fun r => φ r.1
  · by_contra n
    have := code_law E s l T i fun a => ind (a = r)
    rw [mean_ind_eq, (mean_congr _ (g' := fun _ => 0) fun y _ => ?_).trans (mean_const ..)] at this
    · exact hr this
    have old (o) : ind ((o, T) = r) = 0 := ind_neg fun e => n fun k h => e ▸ i k ((cnt_le ..).trans h)
    rcases e : x.seat l y with _ | k <;> simp only [Option.elim_some, Option.elim_none, old, mean_const]
    have new (o w u) : ind (((o, y), update (update T (.inl k) (some w)) (.inr k) (some u)) = r) = 0 := ind_neg fun c => n fun k' h => by
      subst c
      have : k' ≠ k := fun c => by
        subst c
        have := cnt_new s o y l
        rw [← (seat_some e).1] at this h
        exact absurd (this.symm.trans_le h) (by have := (seat_some e).2; omega)
      simpa [update_of_ne, this] using i k' ((cnt_le ..).trans h)
    simp only [new, mean_const]
  · refine (code_law E s l T i fun r => ψ r.1.1).trans ?_
    simp only [mids, mean_bind]
    refine congrArg _ (funext fun y => ?_)
    rcases x.seat l y with _ | k
    · rfl
    simp only [Option.elim_some]
    rw [mean_unif_prod, mean_unif_prod]
    refine congrArg _ (funext fun P => ?_)
    rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow F.Hid F.Shw _).symm, mean_unif_prod, mean_comm]
    rfl
theorem planted_law (φ : α → ℝ≥0∞) : (mean (unif F.Cip) fun E => mean (pi (F.cells x.μ)) fun c =>
    mean (desk' side rep see p (planted c E) (x.real (planted c E) (plans c) (seeds c))) fun r => φ r.1) = mean (unif F.Cip) fun E =>
      mean (pi (F.cells x.μ)) fun c => mean (desk' side rep see p E (x.real E (plans c) (seeds c))) fun r => φ r.1 := by
  let Φ (pl) (E : F.Cip) (ω) := mean (desk' side rep see p E (x.real E pl ω)) fun r => φ r.1
  have a := mean_cells (T := fun _ => none) (fun _ => rfl) fun pl ω => mean (unif F.Cip) fun E => Φ pl (run ω (F.tris pl) [] E) ω
  have b := mean_cells (T := fun _ => none) (fun _ => rfl) fun pl ω => mean (unif F.Cip) fun E => Φ pl E ω
  rw [mean_comm, mean_comm (unif F.Cip)]
  refine a.trans (Eq.trans (congrArg _ (funext fun pl => ?_)) b.symm)
  have e : atop' (fixedAt (F := F) (μ := x.μ) fun _ => none) = id := funext₂ fun ω ⟨_, y⟩ => by cases y <;> rfl
  rw [e]
  have := law (F.tris pl) (tris_ord pl).1 (tris_ord pl).2 (Φ pl) fun t m ω y => funext fun E => by
    obtain ⟨k, a, ha, rfl⟩ := mem_tris.1 m
    have this (s b k') : x.left s b (pl k') (fun c => update ω (F.tri k a).oi y (k', c)) = x.left s b (pl k') fun c => ω (k', c) := by
      by_cases e : k' = k
      · subst e
        rw [← x.blind s b _ a ha (fun c => ω (k', c)) y]
        exact congrArg _ (funext fun c => by by_cases n : c = a.2.2 <;> simp [tri, n])
      · exact congrArg _ (funext fun c => update_of_ne (fun n => e (Prod.mk.inj n).1) ..)
    simp only [Φ]; unfold real; simp only [this]
  show (mean _ fun ω => mean _ fun E => Φ pl (run ω (F.tris pl) [] E) ω) = mean _ fun ω => mean _ fun E => Φ pl E ω
  convert this
theorem agree_le (E c s l) (ψ : O × F.B → ℝ≥0∞) : mean (fixed c (x.sv E s l)) (fun y => ψ (x.drop y) *
    ind (¬ (x.Bad ((s, y) :: l) ∨ x.Off E c ((s, y) :: l)))) ≤ mean (x.real (planted c E) (plans c) (seeds c) s (read x.drop l)) ψ := by
  rw [sv, real, fixed_bind, Math.fixed_sample, mean_bind, mean_bind]
  refine mean_mono _ fun b _ => ?_
  simp only [fixed_bind, Vole.fixed_map, Math.fixed_sample, mean_bind, mean_map]
  rcases e : x.seat (read x.drop l) b with _ | k
  · refine le_of_eq_of_le ((mean_congr _ fun w _ => (mean_congr _ fun o _ => ?_).trans (mean_const _ 0)).trans (mean_const ..)) zero_le
    have n : ¬ _ := fun h => by rw [seat, dif_pos h] at e; cases e
    rw [ind_neg (not_not.2 (.inl (.inr (.inl ⟨b, (Nat.lt_succ_of_le (not_lt.1 n)).trans_eq (cnt_new s o b (read x.drop l)).symm⟩)))), mul_zero]
  simp only [Option.elim_some, Math.fixed_call, mean_pure]
  by_cases off : x.OffAt E c k (c (.inl k))
  · refine le_of_eq_of_le ((mean_congr _ fun o _ => ?_).trans (mean_const _ 0)) zero_le
    rw [ind_neg (not_not.2 ((Classical.em _).imp (fun m => .inr (.inr m)) fun m => .inr ⟨m, _, rfl, off⟩)), mul_zero]
  by_cases f : x.stuck (plans c k)
  · refine le_of_eq_of_le ((mean_congr _ fun o ho => ?_).trans (mean_const _ 0)) zero_le
    rw [ind_neg (not_not.2 (.inl (.inl ⟨_, List.mem_cons_self, f⟩))), mul_zero]
  refine (mean_mono _ fun o _ => mul_le_of_le_one_right' (ind_le_one _)).trans_eq ?_
  obtain ⟨n1, n2⟩ := not_or.1 off
  obtain rfl := (seat_some e).1
  rw [x.agree s k.1 _ (fun a => seeds c (k, a)) E (planted c E) f (fun a ha => holds n1 E ha) fun z m => not_not.1 fun n => n2 ⟨z, m, n⟩]
  rfl
variable {p} {n : ℕ} (hn : Law.Calls proves p n)
include hn
theorem off_le (E) : (mean (pi (F.cells x.μ)) fun c => mean (desk' side rep see p E fun s l => fixed c (x.sv E s l))
    fun r => ind (x.Off E c r.2)) ≤ n * .ofReal x.clash := by
  rw [eager_clerk (F.cells x.μ) p fun r c => ind (x.Off E c r.2)]
  simpa [Off] using mean_lawWith_le_calls (h := late side rep see E) (Ψ := fun u => mean (pi (F.cells x.μ)) fun c => ind (x.Off E (Late.fill u.2 c) u.1))
    (Inv := fun _ u => x.Inv u.1 u.2) (fun y u _ _ i r hr => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact clerk_keeps _ (fun s l T _ => inv_keeps E s l T) y _ _ i a ha) (fun y u _ _ i => by
      refine (mean_map ..).trans_le ?_
      cases y with
      | prove s _ =>
        simp only [clerk]
        generalize List.find? _ u.1 = o
        cases o with
        | some y => exact (mean_pure ..).trans_le le_self_add
        | none => simpa only [Option.elim_none, mean_lawWith_map, Bool.toNat_true, Nat.cast_one, one_mul] using off_step E s u.1 u.2 i
      | _ => exact (mean_pure ..).trans_le le_self_add) hn hn (s := ([], fun _ => none)) inv_start
omit hn in
theorem cnt_eq (l : Notes St x.Nt) (d) : cnt (read x.drop l) d = (l.flatMap fun y => [y.2.2.1]).count d := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [cnt, Late.read, List.map_cons, List.countP_cons, List.flatMap_cons, List.count_append] at ih ⊢
    rw [ih]; simp [drop, List.count_cons, add_comm]; exact if_congr decide_eq_true_iff rfl rfl
theorem bad_le (E) : mean (desk' side rep see p E (x.fresh E)) (fun r => ind (x.Bad r.2)) ≤
    n * mean (unif F.Pl) (fun P => ind (x.stuck P)) + (n.choose (x.μ + 1) * (card F.B : ℝ≥0∞)⁻¹ ^ x.μ +
      (F.h * n).choose (x.μ + 1) * (card F.M : ℝ≥0∞)⁻¹ ^ x.μ) := by
  refine (mean_ind_or_le ..).trans (add_le_add (mark_rare (fun y : x.Nt => x.stuck y.2.2.2.1) (fun s l => ?_) hn)
    ((mean_ind_or_le ..).trans (add_le_add (le_trans (mean_ind_mono _ fun r _ ⟨d, h⟩ => ⟨d, h.trans_eq (cnt_eq r.2 d)⟩) ((many_rare
      (fun y : x.Nt => [y.2.1]) 1 x.μ (fun s l y c m k => ?_) (fun _ _ => rfl) hn).trans_eq (by rw [one_mul])))
      (many_rare (fun y : x.Nt => vals y.2.2.2) F.h x.μ (fun s l y c m k => ?_) (fun _ _ => rfl) hn)))) <;>
    simp only [fresh, mean_bind, mean_map, mean_const]
  · rw [mean_unif_prod]; simp only [mean_const, le_refl]
  · have := sets_places (I := Unit) (l := [()]) (by simp) y c m k
    rwa [mean_unif_any _ inferInstance, ← mean_unif_congr (Equiv.funUnique Unit _).symm] at this
  · rw [mean_unif_prod]
    exact mean_le _ fun P _ => (sets_places (outs_ok P).1 y c m k).trans (sets_mono _ _ _ (Nat.add_le_add_left (outs_ok P).2 _))
omit hn
variable {p : Asker RG (F.Pts V) St Unit P Prop} {j q d h : ℕ} (hp : Vole.Plays j q d h n p)
include hp
theorem step_le (out : Prop → Prop) : (mean (unif F.Cip) fun E => mean (seen side rep see p x.sims E) fun r => ind (out r.1)) ≤
    (mean (unif F.Cip) fun E => mean (seen side rep see p x.mids E) fun r => ind (out r.1)) + (.ofReal √(Core.work (j * q) d h * F.load x.μ) +
      n * (.ofReal x.clash + mean (unif F.Pl) fun P => ind (x.stuck P)) + (F.h * n).choose (x.μ + 1) * (card F.M : ℝ≥0∞)⁻¹ ^ x.μ +
      n.choose (x.μ + 1) * (card F.B : ℝ≥0∞)⁻¹ ^ x.μ) := by
  have hn := (plays hp).2
  simp only [← real_mid side rep see p _ fun a => ind (out a), ← planted_law side rep see p fun a => ind (out a)]
  rw [← mean_add_const]
  refine mean_mono _ fun E _ => ?_
  have fr (φ : Prop × Notes St x.Nt → ℝ≥0∞) : mean (desk' side rep see p E (x.fresh E)) φ =
      mean (pi (F.cells x.μ)) fun c => mean (desk' side rep see p E fun s l => fixed c (x.sv E s l)) φ := by
    rw [eager_clerk (F.cells x.μ) p fun r _ => φ r, ← late_fresh]; simp only [mean_const]
  have a := clerk_late' (side := side) (once := False) (rep := fun y : x.Nt => rep y.1) (look := fun l => look see E (read Prod.fst l)) (F.cells x.μ)
    (fun l c => look see (planted c E) (read Prod.fst l)) (bad := x.Bad) (ε := F.load x.μ) (by unfold load; positivity) inv_start
    (fun s l T _ => inv_keeps E s l T) bad_stays (rare see E) p (plays hp).1 fun c y l => out y ∧ ¬ x.Off E c l
  have b (c) := counter_below (side := side) (once := False) (rep := fun y : x.Nt => rep y.1) (look := fun l => look see (planted c E) (read Prod.fst l))
    (rep' := fun y : O × F.B => rep y.1) (look' := fun l => look see (planted c E) (read Prod.fst l)) x.drop (sv := fun s l => fixed c (x.sv E s l))
    (sv' := x.real (planted c E) (plans c) (seeds c)) (bad := fun l => x.Bad l ∨ x.Off E c l) (fun _ => rfl)
    (fun l => by simp only [Late.read, List.map_map]; rfl) (fun y l => .imp (bad_stays y l) .inl) (fun s l _ => agree_le E c s l) p out
  have e := bad_le (x := x) side rep see hn E
  rw [← fresh_sim side rep see p E fun r => ind (out r.1), fr]
  rw [fr] at e
  refine le_trans ?_ ((add_le_add (a.trans (add_le_add (mean_mono _ fun c _ => le_trans (mean_ind_mono _ fun r _ h =>
    ⟨h.1.1, not_or.2 ⟨h.2, h.1.2⟩⟩) (b c)) le_rfl)) (add_le_add (off_le side rep see hn E) e)).trans_eq (by ring))
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun c _ => ?_
  rw [← mean_add, ← mean_add]
  exact mean_mono _ fun r _ => (ind_mono (p' := ((out r.1 ∧ ¬ x.Off E c r.2) ∧ ¬ x.Bad r.2) ∨ x.Off E c r.2 ∨ x.Bad r.2)
    fun o : out r.1 => (Classical.em _).elim (.inr ∘ .inl) fun a => (Classical.em _).elim (.inr ∘ .inr) fun b => .inl ⟨⟨o, a⟩, b⟩).trans
      ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..)))
/-- **The planting.** -/
theorem planting : let μ' (f) := (mean (unif F.Cip) fun E => mean (seen side rep see p f E) fun r => ind r.1).toReal
    |μ' x.mids - μ' x.sims| ≤ √(Core.work (j * q) d h * F.load x.μ) + n * (x.clash + (mean (unif F.Pl) fun P => ind (x.stuck P)).toReal) +
      (F.h * n).choose (x.μ + 1) / card F.M ^ x.μ + n.choose (x.μ + 1) / card F.B ^ x.μ := by
  intro μ'
  have c0 : 0 ≤ x.clash := by unfold clash near load; positivity
  have ne := mean_ind_ne_top (unif F.Pl) x.stuck
  have := gap_le ((unif F.Cip).bind (seen side rep see p x.mids)) ((unif F.Cip).bind (seen side rep see p x.sims)) ?_
    fun out => by simpa only [mean_bind] using step_le (x := x) side rep see hp out
  swap
  · finiteness
  simp only [mean_bind] at this
  refine this.trans_eq ?_
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal c0, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), inv_pow, div_eq_mul_inv]
end Vrf.Ring.Grid.Kers
