import Vrf.Select.Proof.TieTree
import Vrf.Select.Statement.After
import Vrf.Qrom.Proof.Plant.Lucky
import Vrf.Qrom.Proof.Plant.Tables
/-! # From games to tables on finitely many cells -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
variable {Z G K Ω ι α σ : Type} {V : Z → Type} {RG : G → Type}
attribute [-instance] Subtype.instDecidableEq

/-! ## The side world -/
/-- The side calls answered by draws. -/
def drawn (H : (x : G) → σ → PMF (RG x × σ)) : Prog (Z ⊕ G) (Two V RG) α → σ → Prog Z V α
  | .ret y, _ => .ret y
  | .draw p k, s => .draw p fun b => drawn H (k b) s
  | .ask (.inl z) k, s => .ask z fun v => drawn H (k v) s
  | .ask (.inr x) k, s => .draw (H x s) fun r => drawn H (k r.1) r.2
theorem fixed_drawn (H : (x : G) → σ → PMF (RG x × σ)) (g : Table V) (p : Prog (Z ⊕ G) (Two V RG) α) (s) :
    fixed g (drawn H p s) = (lawWith H (given g p) s).map Prod.fst := by
  induction p generalizing s with
  | ret y => exact (PMF.pure_map Prod.fst (y, s)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    cases x with
    | inl z => exact ih _ s
    | inr x => exact (congrArg (H x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm
theorem law_drawn (E₀ : Env Z V) (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α) :
    (Core.beside E₀ E).law p = E₀.law (.draw E.start (drawn E.answer p)) := by
  have one (t s) : (lawWith (Core.beside E₀ E).answer p (t, s)).map Prod.fst =
      (lawWith E₀.answer (drawn E.answer p s) t).map Prod.fst := by
    induction p generalizing t s with
    | ret a => simp only [lawWith, drawn, PMF.pure_map]
    | draw p k ih => simp only [lawWith, drawn, PMF.map_bind, ih]
    | ask x k ih =>
      cases x <;> simp only [lawWith, drawn, Core.beside, PMF.map_bind, PMF.bind_map] <;>
        exact congrArg _ (funext fun r => ih ..)
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun t => (PMF.bind_map ..).trans ?_))
  exact (congrArg _ (funext fun s => one t s)).trans (PMF.map_bind ..).symm
theorem beside_le (ν : (z : Z) → PMF (V z)) (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α) (φ : α → ℝ≥0∞) (need : α → List Z)
    {c : ℝ≥0∞} (h : ∀ l : List Z, mean (drawOn ν l) (fun g => mean (E.law (given g p)) fun y =>
      φ y * ind (∀ z ∈ need y, z ∈ l)) ≤ c) : mean ((Core.beside (.random ν) E).law p) φ ≤ c := by
  rw [law_drawn]
  refine random_le ν _ φ need fun l => le_trans (le_of_eq ?_) (h l)
  simp only [fixed, fixed_drawn, Env.law]
theorem mixed_le {E : Env G RG} {a} (tab : Tabled E a) (μ : PMF Ω) (p : Ω → Prog G RG α) (φ : Ω → α → ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ (σ : Type) (H : (x : G) → σ → PMF (RG x × σ)) s, Still a H →
      mean μ (fun w => mean (lawWith H (p w) s) fun r => φ w r.1) ≤ c) : mean μ (fun w => mean (E.law (p w)) (φ w)) ≤ c := by
  obtain ⟨M⟩ := tab
  have e (E : Env G RG) : mean (E.law (.draw μ fun w => (w, ·) <$> p w)) (fun r => φ r.1 r.2) =
      mean E.start fun s => mean μ fun w => mean (lawWith E.answer (p w) s) fun r => φ w r.1 := by
    simp only [Env.law, lawWith, Common.mean_bind, Common.mean_map, Form.law_map]
  have := M.mean _ (.draw μ fun w => (w, ·) <$> p w) fun r => φ r.1 r.2
  have e' := e E
  rw [mean_comm] at e'
  refine le_trans (le_of_eq ?_) (this.le.trans ((MeasureTheory.lintegral_mono (g := fun _ => c) fun ω =>
    (e _).le.trans (Common.mean_le _ fun s _ => h _ _ s (M.still ω))).trans (by simp)))
  refine Eq.trans ?_ e'.symm
  simp only [Env.law, Common.mean_bind, Common.mean_map]
/-- The side host with the table g. -/
def withTable (H : (x : G) → σ → PMF (RG x × σ)) (g : Table V) : (c : Z ⊕ G) → σ → PMF (Two V RG c × σ)
  | .inl z, s => .pure (g z, s)
  | .inr x, s => H x s
theorem law_given (H : (x : G) → σ → PMF (RG x × σ)) (g : Table V) (p : Prog (Z ⊕ G) (Two V RG) α) (s) :
    lawWith H (given g p) s = lawWith (withTable H g) p s := by
  induction p generalizing s with
  | ret y => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih =>
    cases x with
    | inl z => exact (ih _ s).trans (PMF.pure_bind (g z, s) fun r => lawWith (withTable H g) (k r.1) r.2).symm
    | inr x => exact congrArg (H x s).bind (funext fun r => ih r.1 r.2)

/-! ## Tables drawn again -/
section
variable [Fintype ι] {W : ι → Type} [∀ i, Fintype (W i)] (ρ : (i : ι) → PMF (W i))
theorem tables_at (u : Table W) : tables ρ u = ∏ i, ρ i (u i) := rfl
theorem tables_redraw (i : ι) (F : Table W → ℝ≥0∞) :
    mean (tables ρ) F = mean (tables ρ) fun u => mean (ρ i) fun v => F (update u i v) := by
  have fresh (u : Table W) : tables ρ u = ρ i (u i) * ∑' v, tables ρ (update u i v) := pi_fresh ρ u i
  let e : Table W × W i ≃ Table W × W i := ⟨fun c => (update c.1 i c.2, c.1 i), fun c => (update c.1 i c.2, c.1 i),
    fun c => by simp, fun c => by simp⟩
  have (u : Table W) (v : W i) : tables ρ (update u i v) * ρ i (u i) = tables ρ u * ρ i v := by
    rw [fresh (update u i v), fresh u]; simp only [update_self, update_idem]; ring
  simp only [Common.mean, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod, ← e.tsum_eq]
  simp only [e, Equiv.coe_fn_mk, update_self, update_idem, update_eq_self, ← mul_assoc, this]
  rw [ENNReal.tsum_prod (f := fun u v => tables ρ u * ρ i v * F u)]
  simp only [mul_right_comm _ (ρ i _), ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem tables_eval (i : ι) : (tables ρ).map (· i) = ρ i := ext_mean fun F => by
  rw [Common.mean_map, tables_redraw ρ i]; simp only [update_self, Common.mean_const]
theorem glue_redraw (μ : PMF Ω) (put : Ω → (i : ι) → W i → Ω) (glue : Finset ι → Ω → Table W → Ω)
    (fresh : ∀ i F, mean μ F = mean μ fun w => mean (ρ i) fun v => F (put w i v)) (none : ∀ w u, glue ∅ w u = w)
    (step : ∀ s i, i ∉ s → ∀ w u v, glue (insert i s) w (update u i v) = put (glue s w u) i v) (s : Finset ι) (F : Ω → ℝ≥0∞) :
    mean μ F = mean μ fun w => mean (tables ρ) fun u => F (glue s w u) := by
  induction s using Finset.induction generalizing F with
  | empty => simp only [none, Common.mean_const]
  | insert i s hi ih =>
    rw [fresh i, ih]
    refine congrArg _ (funext fun w => ?_)
    rw [tables_redraw ρ i fun u => F (glue (insert i s) w u)]
    simp only [step s i hi]
end

/-! ## Cells -/
variable (cell : Z → K)
abbrev Fib (k : K) := {z // cell z = k}
/-- The answers of a cell. -/
abbrev Ans (V : Z → Type) (k : K) := (z : Fib cell k) → V z
def putCell (g : Table V) (k : K) (w : Ans cell V k) : Table V := fun z => if e : cell z = k then w ⟨z, e⟩ else g z
/-- The table with the answers u in the cells of ks. -/
def glue (ks : Finset K) (g : Table V) (u : Table fun k : ks => Ans cell V k) : Table V :=
  fun z => if e : cell z ∈ ks then u ⟨_, e⟩ ⟨z, rfl⟩ else g z
theorem glue_update (ks : Finset K) (g : Table V) (u) (k : ks) (w) :
    glue cell ks g (update u k w) = putCell cell (glue cell ks g u) k w := funext fun z => by
  obtain ⟨k, hk⟩ := k
  by_cases e : cell z = k
  · subst e; simp [glue, putCell, hk]
  · by_cases m : cell z ∈ ks
    · simp only [glue, putCell, dif_pos m, dif_neg e]; rw [update_of_ne fun n => e (congrArg Subtype.val n)]
    · simp only [glue, putCell, dif_neg m, dif_neg e]
theorem glue_at {ks : Finset K} (g : Table V) (u) (k : ks) (z : Fib cell k) : glue cell ks g u z = u k z := by
  obtain ⟨k, hk⟩ := k; obtain ⟨z, e⟩ := z; change cell z = k at e; subst e; exact dif_pos hk
variable [∀ z, Fintype (V z)] [∀ k, Fintype (Fib cell k)] (ν : (z : Z) → PMF (V z))
/-- The law of a cell. -/
abbrev cellLaw (k : K) : PMF (Ans cell V k) := tables fun z : Fib cell k => ν z
omit [∀ k, Fintype (Fib cell k)] in
theorem redraw_set {l : List Z} (P : Z → Prop) [DecidablePred P] [Fintype {z // P z}] (hk : ∀ z, P z → z ∈ l)
    (F : Table V → ℝ≥0∞) : mean (drawOn ν l) F = mean (drawOn ν l) fun g => mean (tables fun z : {z // P z} => ν z) fun w =>
      F fun z => if e : P z then w ⟨z, e⟩ else g z := by
  refine (glue_redraw (fun z : {z // P z} => ν z) _ (fun g z v => update g z.1 v)
    (fun s g w z => if e : ∃ e : P z, ⟨z, e⟩ ∈ s then w ⟨z, e.1⟩ else g z)
    (fun z F => redraw ν (hk z z.2) F) (fun _ _ => by simp) (fun s i hi g w v => funext fun z => ?_) Finset.univ F).trans ?_
  · by_cases e : z = i.1
    · subst e; simp [i.2]
    · rw [update_of_ne e]
      by_cases m : ∃ e : P z, ⟨z, e⟩ ∈ s
      · rw [dif_pos m, dif_pos ⟨m.1, Finset.mem_insert_of_mem m.2⟩, update_of_ne fun n => e (congrArg Subtype.val n)]
      · rw [dif_neg m, dif_neg fun ⟨a, b⟩ => m ⟨a, (Finset.mem_insert.1 b).resolve_left fun n => e (congrArg Subtype.val n)⟩]
  · refine congrArg _ (funext fun g => congrArg _ (funext fun w => congrArg F (funext fun z => ?_)))
    by_cases e : P z <;> simp [e]
theorem redraw_cells {l : List Z} {ks : Finset K} (hk : ∀ z, cell z ∈ ks → z ∈ l) (F : Table V → ℝ≥0∞) :
    mean (drawOn ν l) F = mean (drawOn ν l) fun g => mean (tables fun k : ks => cellLaw cell ν k) fun u =>
      F (glue cell ks g u) := by
  refine (glue_redraw (fun k : ks => cellLaw cell ν k) _ (fun g k w => putCell cell g k w)
    (fun s g u z => if e : ∃ e : cell z ∈ ks, ⟨_, e⟩ ∈ s then u ⟨_, e.1⟩ ⟨z, rfl⟩ else g z)
    (fun k F => redraw_set ν (cell · = k) (fun z e => hk z (e ▸ k.2)) F) (fun _ _ => by simp)
    (fun s ⟨k, hk⟩ hi g u w => funext fun z => ?_) Finset.univ F).trans ?_
  · by_cases e : cell z = k
    · subst e; simp [putCell, hk]
    · rw [putCell, dif_neg e]
      by_cases m : ∃ e : cell z ∈ ks, ⟨_, e⟩ ∈ s
      · rw [dif_pos m, dif_pos ⟨m.1, Finset.mem_insert_of_mem m.2⟩, update_of_ne fun n => e (congrArg Subtype.val n)]
      · rw [dif_neg m, dif_neg fun ⟨a, b⟩ => m ⟨a, (Finset.mem_insert.1 b).resolve_left fun n => e (congrArg Subtype.val n)⟩]
  · refine congrArg _ (funext fun g => congrArg _ (funext fun w => congrArg F (funext fun z => ?_)))
    by_cases e : cell z ∈ ks <;> simp [glue, e]

/-- A bound for each side host and each finite set of counted cells bounds the game. -/
theorem reduce_host {E : Env G RG} {a} (tab : Tabled E a) (o : K → Bool) {p : Prog (Z ⊕ G) (Two V RG) α} {test} {win : Table V → α → Prop}
    {F : Finset Z} {bad : ((z : F) → V z) → Prop} {β : ℝ≥0∞} (hβ : mean (tables fun z : F => ν z) (fun w => ind (bad w)) ≤ β)
    (imp : Implies ν E p test fun g y => bad (fun z => g z) ∨ win g y) (need : α → List K) {c : ℝ≥0∞}
    (h : ∀ (ks : Finset K) (g : Table V) (σ : Type) (H : (x : G) → σ → PMF (RG x × σ)) s, (∀ k ∈ ks, o k) → Still a H →
      mean (tables fun k : ks => cellLaw cell ν k) (fun u => mean (lawWith (withTable H (glue cell ks g u)) p s) fun r =>
        ind (win (glue cell ks g u) r.1 ∧ ∀ k ∈ need r.1, o k → k ∈ ks)) ≤ c) :
    passes ν E p test ≤ c + β := by
  rw [passes, ← mean_ind_true, law_map, Common.mean_map]
  rw [Common.mean, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let ks := (S.biUnion fun y => (need y).toFinset).filter (o ·)
  refine le_trans (le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => by rw [ind_congr (and_iff_left hy)]))
    (ENNReal.sum_le_tsum (f := fun y => _ * ind (test y ∧ y ∈ S)) S)) (beside_le ν E p _
      (fun _ => F.toList ++ ks.toList.flatMap fun k => (Finset.univ : Finset (Fib cell k)).toList.map (·.1)) fun l => ?_)
  by_cases hl : (∀ z ∈ F, z ∈ l) ∧ ∀ z, cell z ∈ ks → z ∈ l
  swap
  · rw [ind_neg fun u => hl ⟨fun z hz => u z (by simp [hz]), fun z hz => u z (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, Finset.mem_toList.2 hz, List.mem_map.2 ⟨⟨z, rfl⟩, by simp, rfl⟩⟩))⟩]
    simp
  refine (Common.mean_mono (g' := fun g => mean (E.law (given g p)) (fun y =>
    ind (win g y ∧ ∀ k ∈ need y, o k → k ∈ ks)) + ind (bad fun z => g z)) _ fun g hg =>
      (Common.mean_mono _ fun y hy => ?_).trans (mean_add_const ..).le).trans ((Common.mean_add ..).le.trans (add_le_add ?_ ?_))
  · rw [← ind_and]
    exact (ind_mono fun u => (imp g (drawOn_fits ν l g hg) y hy u.1.1).symm.imp_left fun w => ⟨w, fun k hk ho =>
      Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, u.1.2, List.mem_toFinset.2 hk⟩, ho⟩⟩).trans (ind_or_le ..)
  · refine mixed_le tab _ _ _ fun σ H s still => ?_
    rw [redraw_cells cell ν hl.2]
    simp only [law_given]
    exact Common.mean_le _ fun g _ => h ks g σ H s (fun k hk => (Finset.mem_filter.1 hk).2) still
  · rw [redraw_set ν (· ∈ F) hl.1]
    exact Common.mean_le _ fun g _ => le_trans (le_of_eq (by simp)) hβ
/-- A bound on processes bounds a quantum player under each side host. -/
theorem host_le {a} {o : K → Bool} {p : Prog (Z ⊕ G) (Two V RG) α} {q d h} (pl : Player a (o ∘ cell) q d h p) {ks : Finset K}
    (g : Table V) {H : (x : G) → σ → PMF (RG x × σ)} (s) (ho : ∀ k ∈ ks, o k) (still : Still a H)
    (φ : Table (fun k : ks => Ans cell V k) → α → ℝ≥0∞) {c : ℝ≥0∞}
    (core : ∀ (B : Type) [Fintype B] (T : Skel ks α) (P : T.Ops _ B) ψ,
      T.Caps q d h → T.Ok P → nsq ψ ≤ 1 → T.score (fun k : ks => cellLaw cell ν k) P ψ φ ≤ c) :
    mean (tables fun k : ks => cellLaw cell ν k) (fun u => mean (lawWith (withTable H (glue cell ks g u)) p s) fun r =>
      φ u r.1) ≤ c := by
  obtain ⟨B, hB, same⟩ := pl
  have F : Follows (fun u => withTable H (glue cell ks g u))
      (Sum.elim (fun z => if e : cell z ∈ ks then some (⟨_, e⟩ : ks) else none) fun _ => none) (Sum.elim all a)
      (Sum.elim (o ∘ cell) fun _ => false) := by
    refine ⟨fun u x s hx => ?_, fun x k e => ?_, fun x e u u' s => ?_⟩ <;> rcases x with z | x
    · exact ⟨_, rfl⟩
    · exact still x s hx
    · by_cases m : cell z ∈ ks
      · obtain rfl : (⟨_, m⟩ : ks) = k := by simpa [m] using e
        exact ⟨ho _ m, fun w => w ⟨z, rfl⟩, fun u s => by simp only [withTable, glue, dif_pos m]⟩
      · simp [m] at e
    · cases e
    · have m : cell z ∉ ks := fun m => by simp [m] at e
      simp only [withTable, glue, dif_neg m]
    · rfl
  obtain ⟨T, P, c', ok, w⟩ := plays F (hB.2 ()) s
  refine le_trans (le_of_eq (congrArg _ (funext fun u => ?_)))
    (core _ T P B.start c' ok (by rw [nsq_mass, hB.1, ENNReal.ofReal_one]))
  refine Eq.trans ?_ (w u _ (φ u))
  rw [same]
  exact mean_eq_form _ _ _ (hB.2 ()) (fun f s u' => law_reads (F.still u) u' s) hB.1 s
/-- So it bounds the game, also when a verifier with calls that do not count runs after the player. -/
theorem reduce {β : Type} {E : Env G RG} {a} (tab : Tabled E a) (o : K → Bool) {p : Prog (Z ⊕ G) (Two V RG) α}
    {verify : α → Prog (Z ⊕ G) (Two V RG) β} {test} {win : Table V → α → Prop} {q d h} (pl : Player a (o ∘ cell) q d h p)
    {F : Finset Z} {bad : ((z : F) → V z) → Prop} {b : ℝ≥0∞} (hβ : mean (tables fun z : F => ν z) (fun w => ind (bad w)) ≤ b)
    (imp : Implies ν E (checked p verify) test fun g y => bad (fun z => g z) ∨ win g y.1) (need : α → List K) {c : ℝ≥0∞}
    (core : ∀ (ks : Finset K) (g : Table V) (B : Type) [Fintype B] (T : Skel ks α) (P : T.Ops _ B) ψ, (∀ k ∈ ks, o k) →
      T.Caps q d h → T.Ok P → nsq ψ ≤ 1 → T.score (fun k : ks => cellLaw cell ν k) P ψ (fun u y =>
        ind (win (glue cell ks g u) y ∧ ∀ k ∈ need y, o k → k ∈ ks)) ≤ c) :
    passes ν E (checked p verify) test ≤ c + b := by
  refine reduce_host cell ν tab o hβ imp (fun y => need y.1) fun ks g σ H s ho still => ?_
  refine le_trans (le_of_eq ?_) (host_le cell ν pl g s ho still _ fun B _ T P ψ => core ks g B T P ψ ho)
  simp only [checked, Form.law_bind, Form.law_map, Common.mean_bind, Common.mean_map, Common.mean_const]
omit [∀ z, Fintype (V z)] in
/-- A game with no verifier. -/
theorem unchecked {E : Env G RG} {p : Prog (Z ⊕ G) (Two V RG) α} {test win} (imp : Implies ν E p test win) :
    passes ν E p test = passes ν E (checked p fun _ => pure ()) (fun y => test y.1) ∧
      Implies ν E (checked p fun _ => pure ()) (fun y => test y.1) fun g y => win g y.1 := by
  have e : checked p (fun _ => pure ()) = (·, ()) <$> p := rfl
  refine ⟨by rw [passes, passes, e, Functor.map_map], fun g f y hy t => ?_⟩
  have : given g ((·, ()) <$> p) = (·, ()) <$> given g p := by
    clear imp e hy
    induction p with
    | ret => rfl
    | draw _ _ ih => exact congrArg _ (funext ih)
    | ask x k ih => cases x <;> [exact ih _; exact congrArg _ (funext ih)]
  rw [e, this, law_map] at hy
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact imp g f x hx t
end Vrf.Select
