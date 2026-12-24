import Vrf.Vole.Proof.Quantum.CipherKit
/-! # The desks of step 2 on the cipher -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Qrom Late Nizk Fintype
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
attribute [local implicit_reducible] hashed hashedFaker
namespace CipherTree
/-- A prover with proofs in P: what a request picks, the simulated proof for the cells of a slot, and the prover with a plan. -/
structure Kers (F : CipherTree) [F.Way] (P : Type) where
  (N : Type) (pick : F.R.St → PMF (Option (F.z.Salt × N)))
  both : F.z.Salt → N → F.R.St → F.kit.Drawn × F.kit.T.Tops × Kit.Tapes1 F.S → F.Tb → PMF (Option P × Ov (S := F.S) F.X F.R)
  left : F.z.Salt → N → F.R.St → F.Plan × F.Seed × F.Seed → F.Tb → PMF (Option P × Ov (S := F.S) F.X F.R)
/-- On a table that holds the hidden entries the prover sends the simulated proof. -/
def Kers.Agree {F : CipherTree} [F.Way] {P : Type} (k : Kers F P) : Prop := ∀ s σ r, some (σ, r) ∈ (k.pick s).support → ∀ P i c y,
  (P, some (i, c, y)) ∈ F.kit.drawn.support → ∀ u a t g g', Late.fill (F.paths.hid σ c y u t) g = g → (∀ z ∈ reads g' σ c y, g z = g' z) →
  (∀ z, ¬ F.isTree z → g z = g' z) → k.left σ r s (P, F.paths.base c y u) g = k.both σ r s ((P, some (i, c, y)), a, t) g'
/-- All that is fixed in step 2. -/
structure Fix (F : CipherTree) [F.Way] (P : Type) where (μ : ℕ) (D : F.Salts) (g : F.Tb) (k : Kers F P)
abbrev Out' (F : CipherTree) (P : Type) := Out F.Ans P F.z.Salt
variable {F : CipherTree} [F.Way] {P : Type} (x : Fix F P)
def outs (P : F.Plan) : List F.Shown := (F.arcs' P).filterMap (·.2.2.getRight?)
def vals (w : F.Show) : List F.Seed := (outs w.1).map w.2
theorem outs_ok (P : F.Plan) : (outs P).Nodup ∧ (outs P).length ≤ F.h :=
  ⟨List.pairwise_filterMap.2 ((arcs_pair P).1.imp fun h a ha b hb e => h.1 (by
    rw [Sum.getRight?_eq_some_iff.1 ha, Sum.getRight?_eq_some_iff.1 hb, e])), (List.length_filterMap_le ..).trans (length_arcs P)⟩
namespace Fix
abbrev Nt := F.Out' P × Option (F.z.Salt × Option (F.Seat x.μ) × F.Show)
abbrev Nt' (F : CipherTree) (P : Type) := F.Out' P × Option F.z.Salt
def drop (y : x.Nt) : Nt' F P := (y.1, y.2.map (·.1))
def cnt (l : Notes F.R.St (Nt' F P)) (d : F.A × F.B) : ℕ := l.countP fun y => ∃ σ ∈ y.2.2, F.sh x.D σ = d
def seat (l : Notes F.R.St (Nt' F P)) (σ : F.z.Salt) : Option (F.Seat x.μ) :=
  if h : x.cnt l (F.sh x.D σ) < x.μ then some (F.sh x.D σ, ⟨_, h⟩) else none
def none' : F.Out' P := ⟨none, none, fun _ => none, False⟩
def both (E : F.Cip) (s : F.R.St) (σ : F.z.Salt) (r : x.k.N) (w : F.Show) : PMF (F.Out' P) :=
  (x.k.both σ r s (F.conv w) (F.at' (F.sh x.D σ) E x.g)).map fun y => ⟨y.1, some σ, y.2, (F.conv w).1.2 = none⟩
def mid (E : F.Cip) (s : F.R.St) (σ : F.z.Salt) (r : x.k.N) (a : F.Plan × F.Seed × F.Seed) : PMF (F.Out' P) :=
  (x.k.left σ r s a (F.at' (F.sh x.D σ) E x.g)).map fun y => ⟨y.1, some σ, y.2, False⟩
variable [Fintype F.P]
abbrev shows (F : CipherTree) [Fintype F.P] : PMF F.Show := unif _
/-- The two desks. -/
def sims (E : F.Cip) (s : F.R.St) : PMF (F.Out' P) := (x.k.pick s).bind fun y => y.elim (.pure none') fun y => (unif F.Show).bind (x.both E s y.1 y.2)
def mids (E : F.Cip) (s : F.R.St) : PMF (F.Out' P) := (x.k.pick s).bind fun y => y.elim (.pure none') fun y => (unif _).bind (x.mid E s y.1 y.2)
/-- The simulator's side: a request opens the shown cell of its slot. -/
def sv (E : F.Cip) (s : F.R.St) (l : Notes F.R.St x.Nt) : Prog _ (F.Cells x.μ) x.Nt :=
  sample (x.k.pick s) >>= fun y => y.elim (pure (none', none)) fun y =>
    (x.seat (read x.drop l) y.1).elim (sample (unif F.Show)) (fun k => call (R := F.Cells x.μ) (.inl k)) >>= fun w =>
      (·, some (y.1, x.seat (read x.drop l) y.1, w)) <$> sample (x.both E s y.1 y.2 w)
def fresh (E : F.Cip) (s : F.R.St) (l : Notes F.R.St x.Nt) : PMF x.Nt :=
  (x.k.pick s).bind fun y => y.elim (.pure (none', none)) fun y => (unif F.Show).bind fun w =>
    (x.both E s y.1 y.2 w).map (·, some (y.1, x.seat (read x.drop l) y.1, w))
/-- The prover's side: plan and tops come from the slot. -/
def real (E : F.Cip) (pl : F.Seat x.μ → F.Plan) (ω : F.Place x.μ → F.Seed) (s : F.R.St) (l : Notes F.R.St (Nt' F P)) : PMF (Nt' F P) :=
  (x.k.pick s).bind fun y => y.elim (.pure (none', none)) fun y =>
    ((x.seat l y.1).elim (unif _) fun k => .pure (pl k, F.tops (pl k) fun a => ω (k, a))).bind fun a =>
      (x.mid E s y.1 y.2 a).map (·, some y.1)
def realCode (E : F.Cip) (s : F.R.St) (l : Notes F.R.St (Nt' F P)) : Prog _ (F.Cells x.μ) (Nt' F P) :=
  sample (x.k.pick s) >>= fun y => y.elim (pure (none', none)) fun y =>
    (x.seat l y.1).elim (sample (unif _)) (fun k => call (R := F.Cells x.μ) (.inl k) >>= fun w => call (R := F.Cells x.μ) (.inr k) >>= fun u =>
      pure (w.1, F.tops w.1 (Sum.elim u w.2))) >>= fun a => (·, some y.1) <$> sample (x.mid E s y.1 y.2 a)
def look {A : Type} (E : F.Cip) (l : Notes F.R.St (F.Out' P × A)) := F.look x.D E (view (read Prod.fst l) x.g)
def shown (l : Notes F.R.St x.Nt) : List F.Seed := l.flatMap fun y => y.2.2.elim [] fun a => vals a.2.2
def Many (l : Notes F.R.St x.Nt) : Prop := ∃ y, x.μ < (x.shown l).count y
def Crowd (l : Notes F.R.St x.Nt) : Prop := ∃ d, x.μ < x.cnt (read x.drop l) d
def Bad (l : Notes F.R.St x.Nt) : Prop := (∃ y ∈ l, y.2.1.flag) ∨ x.Crowd l ∨ x.Many l
def OffAt (E : F.Cip) (c : Table (F.Cells x.μ)) (σ : F.z.Salt) (k : F.Seat x.μ) (w : F.Show) : Prop :=
  Clashes (plans c) (seeds c) k ∨ ∃ a ∈ (F.conv w).1.2, ∃ z ∈ reads (F.at' (F.sh x.D σ) E x.g) σ a.2.1 a.2.2,
    F.at' (F.sh x.D σ) (planted c E) x.g z ≠ F.at' (F.sh x.D σ) E x.g z
def Off (E : F.Cip) (c : Table (F.Cells x.μ)) : Notes F.R.St x.Nt → Prop
  | [] => False
  | y :: l => Off E c l ∨ ¬ x.Many (y :: l) ∧ ∃ σ k w, y.2.2 = some (σ, some k, w) ∧ x.OffAt E c σ k w
def Inv (l : Notes F.R.St x.Nt) (T : Over (F.Cells x.μ)) : Prop :=
  (∀ k, T (.inr k) = none) ∧ (∀ k, x.cnt (read x.drop l) k.1 ≤ k.2 → T (.inl k) = none) ∧
    ∀ y, ∑ k, (T (.inl k)).elim 0 (fun w => (vals w).count y) ≤ (x.shown l).count y
variable {x}
theorem cnt_le (y) (l : Notes F.R.St (Nt' F P)) (d) : x.cnt l d ≤ x.cnt (y :: l) d := (List.sublist_cons_self ..).countP_le
theorem cnt_new (s o σ) (l : Notes F.R.St (Nt' F P)) : x.cnt ((s, o, some σ) :: l) (F.sh x.D σ) = x.cnt l (F.sh x.D σ) + 1 :=
  List.countP_cons_of_pos (by simp)
theorem seat_some {l σ k} (h : x.seat l σ = some k) : k.1 = F.sh x.D σ ∧ (k.2 : ℕ) = x.cnt l k.1 := by
  unfold seat at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
theorem many_stays (y l) (h : x.Many l) : x.Many (y :: l) := h.imp fun _ h => h.trans_le (by simp [shown])
theorem bad_stays (y l) (h : x.Bad l) : x.Bad (y :: l) :=
  h.imp (fun ⟨a, m, f⟩ => ⟨a, List.mem_cons_of_mem _ m, f⟩) (.imp (.imp fun _ h => h.trans_le (cnt_le ..)) (many_stays y l))
theorem sv_law (E s l) {T} (i : x.Inv l T) (ψ : x.Nt × Over (F.Cells x.μ) → ℝ≥0∞) : mean (lawWith (rand (F.cells x.μ)) (x.sv E s l) T) ψ =
    mean (x.k.pick s) fun y => y.elim (ψ ((none', none), T)) fun y => mean (unif F.Show) fun w => mean (x.both E s y.1 y.2 w) fun o =>
      ψ ((o, some (y.1, x.seat (read x.drop l) y.1, w)), (x.seat (read x.drop l) y.1).elim T fun k => update T (.inl k) (some w)) := by
  rw [sv, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | y
  · exact mean_pure ..
  · rcases e : x.seat (read x.drop l) y.1 with _ | k <;> simp only [Option.elim_some, Option.elim_none, e]
    · simp only [mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_sample]
    · rw [mean_lawWith_call_seq]
      simp only [rand, Env.random, i.2.1 k (seat_some e).2.ge, mean_map, mean_lawWith_map, mean_lawWith_sample]; rfl
theorem mem_sv {E s l T} (i : x.Inv l T) {r} (hr : r ∈ (lawWith (rand (F.cells x.μ)) (x.sv E s l) T).support) :
    r = ((none', none), T) ∨ ∃ o σ w, r = ((o, some (σ, x.seat (read x.drop l) σ, w)),
      (x.seat (read x.drop l) σ).elim T fun k => update T (.inl k) (some w)) := by
  by_contra n
  have := sv_law E s l i fun a => ind (a = r)
  rw [mean_ind_eq, (mean_congr _ (g' := fun _ => 0) fun y _ => ?_).trans (mean_const ..)] at this
  · exact hr this
  · rcases y with _ | y
    · exact ind_neg fun e => n (.inl e.symm)
    · exact (mean_congr _ fun w _ => (mean_congr _ fun o _ => ind_neg fun e => n (.inr ⟨_, _, _, e.symm⟩)).trans (mean_const ..)).trans
        (mean_const ..)
theorem inv_new {l T} (i : x.Inv l T) (s o σ w k) (e : x.seat (read x.drop l) σ = some k) :
    x.Inv ((s, o, some (σ, some k, w)) :: l) (update T (.inl k) (some w)) := by
  obtain ⟨a, b⟩ := seat_some e
  refine ⟨fun k' => (update_of_ne (by simp) ..).trans (i.1 k'), fun k' h => ?_, fun v => ?_⟩
  · have : k' ≠ k := fun c => by
      subst c
      have := cnt_new (x := x) s o σ (read x.drop l)
      rw [← a] at this
      exact absurd (this.symm.trans_le h) (by omega)
    exact (update_of_ne (by simpa using this) ..).trans (i.2.1 k' ((cnt_le ..).trans h))
  · have := i.2.2 v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at this ⊢
    rw [Finset.sum_congr rfl fun k' m => by rw [update_of_ne (by simpa using Finset.ne_of_mem_erase m)]]
    simp only [Option.elim_some, update_self, shown, List.flatMap_cons, List.count_append] at this ⊢
    omega
theorem inv_keeps (E s l T) (i : x.Inv l T) : ∀ r ∈ (lawWith (rand (F.cells x.μ)) (x.sv E s l) T).support, x.Inv ((s, r.1) :: l) r.2 := by
  intro r hr
  have up (y) : x.Inv (y :: l) T := ⟨i.1, fun k h => i.2.1 k ((cnt_le ..).trans h), fun v => (i.2.2 v).trans (by simp [shown])⟩
  rcases mem_sv i hr with rfl | ⟨o, σ, w, rfl⟩
  · exact up _
  rcases e : x.seat (read x.drop l) σ with _ | k
  · exact up _
  exact inv_new i _ _ _ _ _ e
theorem inv_start : x.Inv [] fun _ => none := ⟨fun _ => rfl, fun _ _ => rfl, by simp⟩
theorem touched {l T} (i : x.Inv l T) (m : ¬ x.Many l) (k z y) :
    mean (pi (F.cells x.μ)) (fun c => ind (Touched (plans (Late.fill T c)) (seeds (Late.fill T c)) k z y)) ≤ .ofReal (F.load x.μ) := by
  rw [mean_cells i.1 fun pl ω => ind (Touched pl ω k z y)]
  refine mean_le _ fun pl _ => touched_le _ (fun _ _ => rfl) _ _ _ _ (le_trans ?_ ((i.2.2 y).trans (not_lt.1 fun h => m ⟨y, h⟩)))
  rw [count_tris]
  refine Finset.sum_le_sum fun k _ => ?_
  rcases e : T (.inl k) with _ | w
  · refine (List.countP_eq_zero.2 fun a _ h => ?_).le
    obtain ⟨_, _, _ | _⟩ := a <;> simp [tri, fixedAt, e] at h
  · simp only [plansAt, e, Option.elim_some, vals, outs, List.count, List.countP_map, List.countP_filterMap]
    refine (List.countP_congr fun a _ => ?_).le
    obtain ⟨_, _, _ | _⟩ := a <;> simp [tri, fixedAt, e]
theorem rare (E) (z l T) (i : x.Inv l T) (b : ¬ x.Bad l) :
    mean (pi (F.cells x.μ)) (fun c => ind (x.look (planted (Late.fill T c) E) l z ≠ x.look E l z)) ≤ .ofReal (F.load x.μ) := by
  rcases z with z | z | ⟨k, y⟩
  · simp [look, CipherTree.look]
  · simp [look, CipherTree.look, extra, Math.join]
  · refine le_trans (mean_ind_mono _ fun c _ h => ?_) (touched i (fun m => b (.inr (.inr m))) k
      (if y.1 then y.2 else (E k).symm y.2) (E k (if y.1 then y.2 else (E k).symm y.2)))
    obtain ⟨_, rfl, h⟩ := touched_both h; exact h
theorem touch_le (E σ d) {l T} (i : x.Inv l T) (m : ¬ x.Many l) {z : F.Pts} (hz : (∃ p s, z = .node σ p s) ∨ ∃ i j s, z = .leaf σ i j s) :
    mean (pi (F.cells x.μ)) (fun c => ind (F.at' d (planted (Late.fill T c) E) x.g z ≠ F.at' d E x.g z)) ≤ cost z * .ofReal (F.load x.μ) := by
  have one (s y) : mean (pi (F.cells x.μ)) (fun c => ind (F.out (planted (Late.fill T c) E) d s y ≠ F.out E d s y)) ≤ .ofReal (F.load x.μ) :=
    (mean_ind_mono _ fun c _ h => touched_fwd h).trans (touched i m ..)
  rcases hz with ⟨p, s, rfl⟩ | ⟨a, j, s, rfl⟩
  · refine le_trans (mean_ind_mono _ fun c _ h => ?_) ((mean_some_le _ fun b : Bool => one s (.inl (p, b))).trans_eq (by simp [cost]))
    by_contra n; push Not at n
    exact h (Prod.ext (n _) (n _))
  · refine le_trans (mean_ind_mono _ fun c _ h => ?_) ((mean_some_le _ fun n : Fin F.nb => one s (.inr (⟨a, j⟩, n))).trans_eq (by simp [cost]))
    by_contra n; push Not at n
    exact h (congrArg (F.cut a) (funext n))
theorem open_eq {T : Over (F.Cells x.μ)} {k} (h : T k = none) (φ : Table (F.Cells x.μ) → ℝ≥0∞) :
    (mean (F.cells x.μ k) fun w => mean (pi (F.cells x.μ)) fun c => φ (Late.fill (update T k (some w)) c)) =
      mean (pi (F.cells x.μ)) fun c => φ (Late.fill T c) := by
  rw [Tape.pi_update (F.cells x.μ) k]
  refine congrArg _ (funext fun w => congrArg _ (funext fun c => congrArg φ (funext fun y => ?_)))
  by_cases e : y = k
  · subst e; simp [Late.fill, h]
  · simp [Late.fill, update_of_ne e]
theorem off_step (E s l T) (i : x.Inv l T) : mean (lawWith (rand (F.cells x.μ)) (x.sv E s l) T) (fun r =>
    mean (pi (F.cells x.μ)) fun c => ind (x.Off E (Late.fill r.2 c) ((s, r.1) :: l))) ≤
      mean (pi (F.cells x.μ)) (fun c => ind (x.Off E (Late.fill T c) l)) + .ofReal (F.clash x.μ) := by
  rw [sv_law E s l i]
  refine mean_le _ fun y _ => ?_
  rcases y with _ | ⟨σ, r⟩
  · simp [Off]
  rcases e : x.seat (read x.drop l) σ with _ | k <;> simp only [Option.elim_some, Option.elim_none, e]
  · simp [Off]
  have hT := i.2.1 k (seat_some e).2.ge
  rw [← open_eq hT fun c => ind (x.Off E c l), clash_eq, ← add_assoc]
  refine le_trans (mean_mono _ (g' := fun w => (mean (pi (F.cells x.μ)) (fun c => ind (x.Off E (Late.fill (update T (.inl k) (some w)) c) l)) +
    mean (pi (F.cells x.μ)) fun c => ind (Clashes (plans (Late.fill (update T (.inl k) (some w)) c)) (seeds (Late.fill (update T (.inl k) (some w)) c)) k)) +
      F.blocks * .ofReal (F.load x.μ)) fun w _ => mean_le _ fun o _ => ?_) ?_
  · by_cases m : x.Many ((s, o, some (σ, some k, w)) :: l)
    · exact le_add_right (le_add_right (mean_ind_mono _ fun c _ h => h.resolve_right fun h => h.1 m))
    simp only [Off, OffAt, m, Option.some.injEq, Prod.mk.injEq, not_false_iff, true_and, and_assoc, exists_and_left, exists_eq_left', ← or_assoc]
    refine (mean_ind_or_le ..).trans (add_le_add (mean_ind_or_le ..) ?_)
    rcases (F.conv w).1.2 with _ | a
    · simp
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    obtain ⟨a1, a2⟩ := reads_few (F.at' (F.sh x.D σ) E x.g) σ a.2.1 a.2.2
    refine (mean_list_le _ _ _ _ fun z hz => touch_le E σ _ (inv_new i s o σ w k e) m (a2 z hz)).trans ?_
    rw [List.sum_map_mul_right]
    gcongr
    exact_mod_cast (show ((List.map (fun z => (cost z : ℝ≥0∞)) _).sum) = ((List.map cost _).sum : ℕ) by simp [comp_def]).trans_le (Nat.cast_le.2 a1)
  · rw [mean_add_const, mean_add]
    gcongr
    · rfl
    erw [open_eq hT fun c => ind (Clashes (plans c) (seeds c) k), mean_cells i.1 fun pl ω => ind (Clashes pl ω k)]
    exact mean_le _ fun pl _ => clashes_le _ _ _ fun y => by cases y <;> simp [fixedAt, hT]
end Fix
end CipherTree
end Vrf.Vole
