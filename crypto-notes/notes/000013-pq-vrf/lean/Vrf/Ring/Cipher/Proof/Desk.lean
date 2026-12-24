import Vrf.Ring.Cipher.Proof.Seats
/-! # The desks of the planting

As Vole/Proof/Quantum/CipherDesk.lean, for any kernels. A request draws the part b of its salt and takes a seat of b. -/
noncomputable section
namespace Vrf.Ring
open Classical Common Common.Subgaussian Function Vrf.Vole Vrf.Vole.Plant Fintype Late Qrom Nizk
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace Grid
/-- The simulator's kernel reads the shown places, and the prover's the places that are no output. They agree on a cipher that
holds the arcs and keeps the pairs that the simulator reads. -/
structure Kers (F : Grid) (St O : Type) where
  (μ blocks : ℕ) (both : St → F.B → F.Show → F.Cip → PMF O) (left : St → F.B → F.Pl → (F.Coord → F.M) → F.Cip → PMF O)
  (stuck : F.Pl → Prop) (reads : F.B → F.Show → F.Cip → List (F.M × F.M))
  short : ∀ b w E, (reads b w E).length ≤ blocks
  blind : ∀ s b P, ∀ x ∈ F.arcs P, ∀ ω y, left s b P (update ω x.2.2 y) = left s b P ω
  agree : ∀ s b P ω E E', ¬ stuck P → (∀ x ∈ F.arcs P, E' (ω (.inl x.1), ()) (F.blk (b, x.2.1)) = ω x.2.2) →
    (∀ z ∈ reads b (P, fun y => ω (.inr y)) E, E' (z.1, ()) z.2 = E (z.1, ()) z.2) → left s b P ω E' = both s b (P, fun y => ω (.inr y)) E
variable {F : Grid} {St O Z : Type} {V : Z → Type} (x : Kers F St O)
def outs (P : F.Pl) : List F.Shw := (F.arcs P).filterMap (·.2.2.getRight?)
def vals (w : F.Show) : List F.M := (outs w.1).map w.2
theorem outs_ok (P : F.Pl) : (outs P).Nodup ∧ (outs P).length ≤ F.h :=
  ⟨List.pairwise_filterMap.2 ((F.pair P).imp fun h a ha b hb e => h.1 (by
    rw [Sum.getRight?_eq_some_iff.1 ha, Sum.getRight?_eq_some_iff.1 hb, e])), (List.length_filterMap_le ..).trans (F.few P)⟩
/-- The player's points: any others, and the cipher in both directions. -/
abbrev Pts (F : Grid) (V : Z → Type) : Z ⊕ F.M × Bool × F.M → Type := Two V fun _ => F.M
def look (see : Notes St O → Table V) (E : F.Cip) (l : Notes St O) : Table (F.Pts V) := Math.join (see l) fun z => Core.both (E (z.1, ())) z.2
namespace Kers
abbrev Nt := O × F.B × Option (F.Seat x.μ) × F.Show
def drop (y : x.Nt) : O × F.B := (y.1, y.2.1)
def cnt (l : Notes St (O × F.B)) (d : F.B) : ℕ := l.countP fun y => y.2.2 = d
def seat (l : Notes St (O × F.B)) (b : F.B) : Option (F.Seat x.μ) := if h : cnt l b < x.μ then some (b, ⟨_, h⟩) else none
/-- The two desks. -/
def sims (E : F.Cip) (s : St) : PMF O := (unif F.B).bind fun b => (unif F.Show).bind fun w => x.both s b w E
def mids (E : F.Cip) (s : St) : PMF O := (unif F.B).bind fun b => (unif (F.Pl × (F.Coord → F.M))).bind fun a => x.left s b a.1 a.2 E
/-- The simulator's side: a request opens the shown cell of its seat. -/
def sv (E : F.Cip) (s : St) (l : Notes St x.Nt) : Prog _ (F.Cells x.μ) x.Nt :=
  sample (unif F.B) >>= fun b => (x.seat (read x.drop l) b).elim (sample (unif F.Show)) (fun k => call (R := F.Cells x.μ) (.inl k)) >>= fun w =>
    (·, b, x.seat (read x.drop l) b, w) <$> sample (x.both s b w E)
def fresh (E : F.Cip) (s : St) (l : Notes St x.Nt) : PMF x.Nt :=
  (unif F.B).bind fun b => (unif F.Show).bind fun w => (x.both s b w E).map (·, b, x.seat (read x.drop l) b, w)
/-- The prover's side: plan and places come from the seat. -/
def real (E : F.Cip) (pl : F.Seat x.μ → F.Pl) (ω : F.Place x.μ → F.M) (s : St) (l : Notes St (O × F.B)) : PMF (O × F.B) :=
  (unif F.B).bind fun b => ((x.seat l b).elim ((unif (F.Pl × (F.Coord → F.M))).bind fun a => x.left s b a.1 a.2 E)
    fun k => x.left s b (pl k) (fun a => ω (k, a)) E).map (·, b)
def realCode (E : F.Cip) (s : St) (l : Notes St (O × F.B)) : Prog _ (F.Cells x.μ) (O × F.B) :=
  sample (unif F.B) >>= fun b => (x.seat l b).elim (sample (unif _)) (fun k => call (R := F.Cells x.μ) (.inl k) >>= fun w =>
    call (R := F.Cells x.μ) (.inr k) >>= fun u => pure (w.1, Sum.elim u w.2)) >>= fun a => (·, b) <$> sample (x.left s b a.1 a.2 E)
def shown (l : Notes St x.Nt) : List F.M := l.flatMap fun y => vals y.2.2.2.2
def Many (l : Notes St x.Nt) : Prop := ∃ y, x.μ < (x.shown l).count y
def Crowd (l : Notes St x.Nt) : Prop := ∃ d, x.μ < cnt (read x.drop l) d
def Bad (l : Notes St x.Nt) : Prop := (∃ y ∈ l, x.stuck y.2.2.2.2.1) ∨ x.Crowd l ∨ x.Many l
def OffAt (E : F.Cip) (c : Table (F.Cells x.μ)) (k : F.Seat x.μ) (w : F.Show) : Prop :=
  Clashes (plans c) (seeds c) k ∨ ∃ z ∈ x.reads k.1 w E, planted c E (z.1, ()) z.2 ≠ E (z.1, ()) z.2
def Off (E : F.Cip) (c : Table (F.Cells x.μ)) : Notes St x.Nt → Prop
  | [] => False
  | y :: l => Off E c l ∨ ¬ x.Many (y :: l) ∧ ∃ k, y.2.2.2.1 = some k ∧ x.OffAt E c k y.2.2.2.2
def Inv (l : Notes St x.Nt) (T : Over (F.Cells x.μ)) : Prop :=
  (∀ k, T (.inr k) = none) ∧ (∀ k, cnt (read x.drop l) k.1 ≤ k.2 → T (.inl k) = none) ∧
    ∀ y, ∑ k, (T (.inl k)).elim 0 (fun w => (vals w).count y) ≤ (x.shown l).count y
def clash : ℝ := F.near x.μ + x.blocks * F.load x.μ
variable {x}
theorem cnt_le (y) (l : Notes St (O × F.B)) (d) : cnt l d ≤ cnt (y :: l) d := (List.sublist_cons_self ..).countP_le
theorem cnt_new (s o b) (l : Notes St (O × F.B)) : cnt ((s, o, b) :: l) b = cnt l b + 1 := List.countP_cons_of_pos (by simp)
theorem seat_some {l b k} (h : x.seat l b = some k) : k.1 = b ∧ (k.2 : ℕ) = cnt l k.1 := by
  unfold seat at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
theorem many_stays (y l) (h : x.Many l) : x.Many (y :: l) := h.imp fun _ h => h.trans_le (by simp [shown])
theorem bad_stays (y l) (h : x.Bad l) : x.Bad (y :: l) :=
  h.imp (fun ⟨a, m, f⟩ => ⟨a, List.mem_cons_of_mem _ m, f⟩) (.imp (.imp fun _ h => h.trans_le (cnt_le ..)) (many_stays y l))
theorem sv_law (E s l) {T} (i : x.Inv l T) (ψ : x.Nt × Over (F.Cells x.μ) → ℝ≥0∞) : mean (lawWith (rand (F.cells x.μ)) (x.sv E s l) T) ψ =
    mean (unif F.B) fun b => mean (unif F.Show) fun w => mean (x.both s b w E) fun o =>
      ψ ((o, b, x.seat (read x.drop l) b, w), (x.seat (read x.drop l) b).elim T fun k => update T (.inl k) (some w)) := by
  rw [sv, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun y => ?_)
  rcases e : x.seat (read x.drop l) y with _ | k <;> simp only [Option.elim_some, Option.elim_none]
  · simp only [mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_sample]
  · rw [mean_lawWith_call_seq]
    simp only [rand, Env.random, i.2.1 k (seat_some e).2.ge, mean_map, mean_lawWith_map, mean_lawWith_sample]; rfl
theorem mem_sv {E s l T} (i : x.Inv l T) {r} (hr : r ∈ (lawWith (rand (F.cells x.μ)) (x.sv E s l) T).support) :
    ∃ o b w, r = ((o, b, x.seat (read x.drop l) b, w), (x.seat (read x.drop l) b).elim T fun k => update T (.inl k) (some w)) := by
  by_contra n
  have := sv_law E s l i fun a => ind (a = r)
  rw [mean_ind_eq, (mean_congr _ (g' := fun _ => 0) fun y _ => ?_).trans (mean_const ..)] at this
  · exact hr this
  · exact (mean_congr _ fun w _ => (mean_congr _ fun o _ => ind_neg fun e => n ⟨_, _, _, e.symm⟩).trans (mean_const ..)).trans (mean_const ..)
theorem inv_new {l T} (i : x.Inv l T) (s o b w k) (e : x.seat (read x.drop l) b = some k) :
    x.Inv ((s, o, b, some k, w) :: l) (update T (.inl k) (some w)) := by
  obtain ⟨a, c⟩ := seat_some e
  refine ⟨fun k' => (update_of_ne (by simp) ..).trans (i.1 k'), fun k' h => ?_, fun v => ?_⟩
  · have : k' ≠ k := fun c => by
      subst c
      subst a
      have := cnt_new s o k'.1 (read x.drop l)
      exact absurd (this.symm.trans_le h) (by omega)
    exact (update_of_ne (by simpa using this) ..).trans (i.2.1 k' ((cnt_le ..).trans h))
  · have := i.2.2 v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at this ⊢
    rw [Finset.sum_congr rfl fun k' m => by rw [update_of_ne (by simpa using Finset.ne_of_mem_erase m)]]
    simp only [Option.elim_some, update_self, shown, List.flatMap_cons, List.count_append] at this ⊢
    omega
theorem inv_keeps (E s l T) (i : x.Inv l T) : ∀ r ∈ (lawWith (rand (F.cells x.μ)) (x.sv E s l) T).support, x.Inv ((s, r.1) :: l) r.2 := by
  intro r hr
  obtain ⟨o, b, w, rfl⟩ := mem_sv i hr
  rcases e : x.seat (read x.drop l) b with _ | k
  · exact ⟨i.1, fun k h => i.2.1 k ((cnt_le ..).trans h), fun v => (i.2.2 v).trans (by simp [shown])⟩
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
theorem rare (see : Notes St O → Table V) (E) (z l T) (i : x.Inv l T) (b : ¬ x.Bad l) : mean (pi (F.cells x.μ))
    (fun c => ind (look see (planted (Late.fill T c) E) (read Prod.fst l) z ≠ look see E (read Prod.fst l) z)) ≤ .ofReal (F.load x.μ) := by
  rcases z with z | ⟨k, y⟩
  · simp [look, Math.join]
  · refine le_trans (mean_ind_mono _ fun c _ h => ?_) (touched i (fun m => b (.inr (.inr m))) (k, ())
      (if y.1 then y.2 else (E (k, ())).symm y.2) (E (k, ()) (if y.1 then y.2 else (E (k, ())).symm y.2)))
    obtain ⟨_, rfl, h⟩ := touched_both h; exact h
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
      mean (pi (F.cells x.μ)) (fun c => ind (x.Off E (Late.fill T c) l)) + .ofReal x.clash := by
  rw [sv_law E s l i]
  refine mean_le _ fun b _ => ?_
  rcases e : x.seat (read x.drop l) b with _ | k <;> simp only [Option.elim_some, Option.elim_none]
  · simp [Off]
  have hT := i.2.1 k (seat_some e).2.ge
  have l0 : 0 ≤ F.load x.μ := by unfold load; positivity
  rw [← open_eq hT fun c => ind (x.Off E c l), clash, ENNReal.ofReal_add (by unfold near; positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← add_assoc]
  refine le_trans (mean_mono _ (g' := fun w => (mean (pi (F.cells x.μ)) (fun c => ind (x.Off E (Late.fill (update T (.inl k) (some w)) c) l)) +
    mean (pi (F.cells x.μ)) fun c => ind (Clashes (plans (Late.fill (update T (.inl k) (some w)) c)) (seeds (Late.fill (update T (.inl k) (some w)) c)) k)) +
      x.blocks * .ofReal (F.load x.μ)) fun w _ => mean_le _ fun o _ => ?_) ?_
  · by_cases m : x.Many ((s, o, b, some k, w) :: l)
    · exact le_add_right (le_add_right (mean_ind_mono _ fun c _ h => h.resolve_right fun h => h.1 m))
    simp only [Off, OffAt, m, Option.some.injEq, not_false_iff, true_and, exists_eq_left', ← or_assoc]
    refine (mean_ind_or_le ..).trans (add_le_add (mean_ind_or_le ..) ?_)
    refine (Vrf.Vole.CipherTree.mean_list_le _ _ _ (fun _ => .ofReal (F.load x.μ)) fun z _ =>
      (mean_ind_mono _ fun c _ h => touched_fwd h).trans (touched (inv_new i s o b w k e) m ..)).trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    gcongr; exact x.short ..
  · rw [mean_add_const, mean_add]
    gcongr
    · rfl
    erw [open_eq hT fun c => ind (Clashes (plans c) (seeds c) k), mean_cells i.1 fun pl ω => ind (Clashes pl ω k)]
    exact mean_le _ fun pl _ => clashes_le _ _ _ fun y => by cases y <;> simp [fixedAt, hT]
end Kers
end Grid
end Vrf.Ring
