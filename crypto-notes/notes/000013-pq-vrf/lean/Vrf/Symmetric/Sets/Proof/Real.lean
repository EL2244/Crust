import Vrf.Symmetric.Sets.Proof.Weigh
import Vrf.Symmetric.Sets.Proof.Games
/-! # The simulated run, weighted by its hidden cells, is below the real run -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {G α σ : Type} {RG : G → Type} {E : Env G RG} {t : ℕ} {ω : Ω F} {κ v : ℕ} {ρ : ℝ}

theorem weight_hiddenAll (l : List (Item F)) : mean (hiddenAll l) (weight · ω) = (l.map (W · ω)).prod := by
  have app (a b : List (Cell F)) : weight (a ++ b) ω = weight a ω * weight b ω := by
    simp only [weight, List.map_append, List.prod_append, Nat.cast_mul, List.forall_mem_append, ind_and]; ac_rfl
  induction l with
  | nil => simp [hiddenAll, weight]
  | cons m l ih => simp only [hiddenAll, mean_bind, mean_map, app, mean_mul, ih, mean_mul_const, List.map_cons, List.prod_cons, W]
theorem mem_items {l : Lot F} {x : Item F} : x ∈ l.items ↔ ⟨x.1, some x.2⟩ ∈ l := by
  rw [Lot.items, List.mem_reverse, List.mem_filterMap]
  exact ⟨fun ⟨⟨a, o⟩, h, e⟩ => by cases o <;> cases e; exact h, fun h => ⟨_, h, rfl⟩⟩
def Lot.W (l : Lot F) (ω : Ω F) : ℝ≥0∞ := ind (¬ ∃ x ∈ l, x.2 = none) * (l.items.map (Sets.W · ω)).prod
def State.W (u : State F σ) (ω : Ω F) : ℝ≥0∞ := ind (¬ u.Stuck) * (u.ms.map (Sets.W · ω)).prod
theorem State.W_add (u : State F σ) (s l) : (u.add s l).W ω = l.W ω * u.W ω := by
  simp only [State.W, Lot.W, State.Stuck, State.ms, State.add, List.flatMap_cons, List.map_append, List.prod_append,
    List.exists_mem_cons_iff, not_or, ind_and]; ac_rfl
/-- Each proof of the lot was made on these tables, for the sets in l. -/
def Lot.From (y : Lot F) (ω : Ω F) (s : F.St) (w : F.Wit) (l : List F.I) : Prop := y.map (·.1) = l ∧ ∀ x ∈ y.items,
  ∃ (a : F.I) (d : Draw a) (i : Fin (2 ^ 32)) (c : (F.P a).G.Chal), (faker _).found d.cut.1 = some (i, c) ∧ x = item ω s w d i c
def State.From (u : State F σ) (ω : Ω F) : Prop :=
  ∀ y ∈ u.made, ∃ w, (y.1, w) ∈ u.b.L ∧ (∀ a, (F.P a).R.Holds (say y.1) w) ∧ y.2.From ω y.1 w univ.toList
theorem held_of {l : List (Item F)} {c} (h : c * (l.map (W · ω)).prod ≠ 0) : ∀ x ∈ l, Held x ω := fun x hx =>
  by_contra fun n => (mul_ne_zero_iff.1 h).2 (List.prod_eq_zero (List.mem_map.2 ⟨x, hx, W_eq_zero n⟩))
theorem set_some {u : State F σ} {z y} (e : u.set z = some y) : ∃ x ∈ u.ms, install (plain x.2) z = some y := by
  obtain ⟨_, hy, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨⟨s, l⟩, hm, rfl⟩ := List.mem_map.1 hy
  obtain ⟨_, hy, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨⟨a, _ | m⟩, hx, rfl⟩ := List.mem_map.1 hy
  · cases e
  · exact ⟨⟨a, m⟩, List.mem_flatMap.2 ⟨_, hm, mem_items.2 hx⟩, e⟩
theorem State.patched_eq {u : State F σ} (h : u.W ω ≠ 0) (z) : fixed (tab ω) (u.patched z) = .pure (tab ω z) := by
  unfold State.patched
  rcases e : u.set z with _ | y
  · rfl
  obtain ⟨x, hx, e⟩ := set_some e
  obtain ⟨k, r, hh⟩ := held_of h x hx
  obtain ⟨-, a, -, -, b⟩ := (cells_hold ω).1 hh
  refine congrArg PMF.pure ?_
  rcases z with z | z | ⟨k, x⟩
  · cases z <;> first | cases e | skip
    simp only [install, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; exact (b _).symm
  · cases e
  · simp only [install, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; exact congrArg (Core.both · x) a.symm
theorem State.audit_mem {u : State F σ} {g s w π r} (h : r ∈ (fixed g (u.audit s w π)).support) :
    r.1 = some π ∧ r.2.b = u.b.served s w ∧ r.2.made = u.made := by
  rw [State.audit, fixed_map] at h
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨rfl, rfl, rfl⟩
theorem mean_fakes (s w a l) (φ : Lot F → ℝ≥0∞) : mean (fixed (tab ω) (fakes s w (a :: l))) φ = mean (unif (Draw a)) fun x =>
    mean (fixed (tab ω) (fakes s w l)) fun y => φ (⟨a, ((faker _).found x.cut.1).map fun c => (item ω s w x c.1 c.2).2⟩ :: y) := by
  simp only [fakes, List.mapM_cons, Math.fixed_seq, Math.fixed_map, mean_bind, mean_map, Math.fixed_pure, mean_pure]
  rw [mean_fixed _ _ [], run_fake]
  exact mean_congr _ fun x _ => by cases (faker (F.P a)).found x.cut.1 <;> rfl
variable (ok : F.Ok κ v ρ)
include ok
theorem Lot.From.proofs {y : Lot F} {s w} (h : y.From ω s w univ.toList) (rel : ∀ a, (F.P a).R.Holds (say s) w)
    (whole : ¬ ∃ x ∈ y, x.2 = none) (hd : ∀ x ∈ y.items, Held x ω) : y.batch.proofs = honest (tab ω) s w := funext fun a => by
  have : a ∈ y.batch.keys := by
    rw [List.keys, Lot.batch, List.map_map]; exact (show y.map (·.1) = _ from h.1) ▸ mem_toList.2 (mem_univ a)
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (List.dlookup_isSome.2 this)
  obtain ⟨⟨a', m⟩, hm, e'⟩ := List.mem_map.1 (List.of_mem_dlookup e)
  obtain rfl : a = a' := (congrArg Sigma.fst e').symm
  cases e'
  rcases m with _ | m
  · exact (whole ⟨_, hm, rfl⟩).elim
  obtain ⟨_, d, i, c, f, q⟩ := h.2 ⟨a, m⟩ (mem_items.2 hm)
  cases q
  obtain ⟨k, r, hh⟩ := hd ⟨a, _⟩ (mem_items.2 hm)
  rw [Batch.proofs, e, honest, val_on, view_tab, held (ok.ok a) (ok.exact a) (ok.graded a) (rel a) f hh]; rfl
theorem weigh_all {s w} (rel : ∀ a, (F.P a).R.Holds (say s) w) (l) (φ : Lot F → ℝ≥0∞) (c) (h : ∀ y, y.From ω s w l → φ y ≤ y.W ω * c) :
    mean (fixed (tab ω) (fakes s w l)) φ ≤ c := by
  induction l generalizing φ c with
  | nil => exact (mean_pure ([] : Lot F) φ).trans_le ((h _ ⟨rfl, by simp [Lot.items]⟩).trans (by simp [Lot.W, Lot.items]))
  | cons a l ih =>
    rw [mean_fakes]
    refine (mean_mono _ fun x _ => ih _ ((((faker _).found x.cut.1).elim 0 fun y => W (item ω s w x y.1 y.2) ω) * c) fun y hy => ?_).trans
      ((mean_mul_const ..).trans_le (mul_le_of_le_one_left' (weigh (ok.ok a) (ok.exact a) (ok.graded a) (rel a))))
    rcases f : (faker (F.P a)).found x.cut.1 with _ | b
    · refine (h (⟨a, none⟩ :: y) ⟨congrArg (a :: ·) hy.1, hy.2⟩).trans ?_
      rw [Lot.W, ind_neg (not_not.2 ⟨_, .head _, rfl⟩), zero_mul, zero_mul]; exact zero_le
    · have e : Lot.items (⟨a, some (item ω s w x b.1 b.2).2⟩ :: y) = y.items ++ [item ω s w x b.1 b.2] := List.reverse_cons
      refine (h _ ⟨congrArg _ hy.1, fun z hz => ?_⟩).trans (le_of_eq ?_)
      · rcases List.mem_append.1 (e ▸ hz) with hz | hz
        exacts [hy.2 z hz, List.mem_singleton.1 hz ▸ ⟨a, x, b.1, b.2, f, rfl⟩]
      · simp only [Lot.W, Option.map_some, e, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.exists_mem_cons_iff, reduceCtorEq, false_or, Option.elim_some, mul_one]
        ac_rfl
theorem step_le (c : Call F G) {u : State F E.σ} (fr : u.From ω) (Φ : Reply F RG c × State F E.σ → ℝ≥0∞)
    (ψ : Reply F RG c × Both F E.σ → ℝ≥0∞) (hF : ∀ r, r.2.From ω → Φ r ≤ r.2.W ω * ψ (r.1, r.2.b)) :
    mean (fixed (tab ω) (step E c u)) Φ ≤ u.W ω * mean (realStep E (tab ω) c u.b) ψ := by
  cases c with
  | other x =>
    simp only [step, realStep, fixed_map, Math.fixed_sample, mean_map, ← mean_mul]
    exact mean_mono _ fun r _ => hF _ fr
  | hash z =>
    simp only [step, realStep, fixed_map, mean_map, mean_pure]
    by_cases h : u.W ω = 0
    · exact mean_le _ fun v _ => (hF _ fr).trans (mul_eq_zero_of_left h _).le |>.trans zero_le
    · rw [State.patched_eq h, mean_pure]; exact hF _ fr
  | prove s w =>
    have chk (u' : State F E.σ) (π) (fr : State.From { u' with b := u'.b.served s w } ω) :
        mean (fixed (tab ω) (u'.audit s w π)) Φ ≤ u'.W ω * ψ (some π, u'.b.served s w) := mean_le _ fun r hr => by
      obtain ⟨a, b, c⟩ := State.audit_mem hr
      refine (hF r fun y hy => by rw [b]; exact fr y (c ▸ hy)).trans_eq ?_
      rw [a, b]; simp only [State.W, State.ms, State.Stuck, c]
    have old : ∀ y ∈ u.made, ∃ w', (y.1, w') ∈ (s, w) :: u.b.L ∧ _ := fun y hy => (fr y hy).imp fun _ h => ⟨.tail _ h.1, h.2⟩
    simp only [step, realStep, mean_pure]
    split
    swap
    · exact (mean_pure _ _).trans_le (hF _ fr)
    rename_i ad
    split
    · rename_i y hy
      refine (chk u _ old).trans ?_
      by_cases h : u.W ω = 0
      · rw [h, zero_mul, zero_mul]
      obtain rfl : y.1 = s := of_decide_eq_true (List.find?_some (p := fun y : F.St × Lot F => decide (y.1 = s)) hy)
      have hm := List.mem_of_find?_eq_some hy
      obtain ⟨w', a, b, c⟩ := fr _ hm
      obtain rfl : w' = w := congrArg Prod.snd (ad.2 trivial _ a rfl)
      rw [c.proofs ok b (fun n => (mul_ne_zero_iff.1 h).1 (ind_neg (not_not.2 ⟨y, hm, n⟩))) fun x hx => held_of h x (List.mem_flatMap.2 ⟨y, hm, hx⟩)]
    · rw [fixed_bind, mean_bind]
      refine weigh_all ok ad.1 _ _ _ fun y hy => (chk (u.add s y) _ (List.forall_mem_cons.2 ⟨⟨w, .head _, ad.1, hy⟩, old⟩)).trans ?_
      rw [State.W_add, mul_assoc]
      by_cases h : y.W ω = 0
      · rw [h, zero_mul, zero_mul]
      rw [hy.proofs ok ad.1 (fun n => (mul_ne_zero_iff.1 h).1 (ind_neg (not_not.2 n))) (held_of h)]; rfl
theorem run_le (B : Asker RG (V F) F.St F.Wit F.Proofs α) {u : State F E.σ} (fr : u.From ω) (φ : α × Both F E.σ → ℝ≥0∞) :
    mean (fixed (tab ω) (B.serve (step E) u)) (fun r => r.2.W ω * φ (r.1, r.2.b)) ≤ u.W ω * mean (lawWith (realStep E (tab ω)) B u.b) φ := by
  induction B generalizing u with
  | ret a => exact (mean_pure _ _).trans_le (by simp [lawWith])
  | draw l k ih =>
    refine (mean_bind ..).trans_le ?_
    rw [lawWith, mean_bind, ← mean_mul]
    exact mean_mono _ fun b _ => ih b fr
  | ask c k ih =>
    refine ((congrArg (mean · _) (fixed_bind _ (step E c u) _)).trans (mean_bind ..)).trans_le ?_
    rw [lawWith, mean_bind]
    exact step_le ok c fr _ _ fun r fr' => ih r.1 fr'

/-- **The slack is at most the mean loss of the simulated run.** -/
theorem gap [Fintype (Pt F)] (B : Asker RG (V F) F.St F.Wit F.Proofs Prop) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ e, (mean (μ F) fun ω => mean (run (tab ω) (B.serve (step E) (start e)) []) fun r => loss t r.1.2 r.2) ≤ .ofReal ε) :
    (F.system t).slack (Core.beside E (ideal F)) (F.wary.run B) ≤ ε := by
  unfold System.slack
  rw [sub_le_iff_le_add']
  refine (Env.pr_le_of_law _ _ zero_le_one h0 ?_).trans_eq (by rw [one_mul])
  rw [ENNReal.ofReal_one, one_mul, ← mean_ind_true, ← mean_ind_true, bridge, bridge]
  simp only [ideal_eq]
  rw [mean_comm, mean_comm (μ F), ← mean_add_const]
  refine mean_mono _ fun e _ => (mean_congr _ fun ω _ => real_eq E t (tab ω) B e).trans_le (.trans ?_ (add_le_add_right (h e) _))
  let rej := mean (μ F) fun ω => mean (lawWith (realStep E (tab ω)) B (start e).b) fun r => ind (¬ (r.1 ∨ r.2.stale))
  have fin : rej ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one _ _
  have a : (mean (μ F) fun ω => mean (run (tab ω) (B.serve (step E) (start e)) []) fun r => ind (¬ r.1.2.Stuck) *
      mean (hiddenAll r.1.2.ms) (fun l => ind (Apart r.2 l)) * ind (¬ (r.1.1 ∨ r.1.2.b.stale))) ≤ rej := by
    rw [← upon_nil (g := tab)]
    refine (upon_run _ [] (F' := fun r ω => r.1.2.W ω * ind (¬ (r.1.1 ∨ r.1.2.b.stale))) fun r _ _ _ => ?_).trans ?_
    · simp only [State.W, ← weight_hiddenAll, mul_right_comm _ _ (ind (¬ (r.1.1 ∨ _))), upon_mul]
      refine mul_le_mul_right ?_ _
      rw [upon_mean _ r.2 fun l _ => ind (Apart r.2 l), upon_mean _ r.2 fun l ω => weight l ω]
      refine mean_mono _ fun l _ => ?_
      by_cases h : Apart r.2 l
      · rw [ind_pos h]; exact plant h
      · rw [ind_neg h]; simp [upon]
    rw [upon_nil]
    refine mean_mono _ fun ω _ => ?_
    have := run_le (ω := ω) ok B (u := start e) (fun _ h => nomatch h) fun r => ind (¬ (r.1 ∨ r.2.stale))
    rw [mean_fixed _ _ []] at this
    refine this.trans (mul_le_of_le_one_left' ?_)
    simpa [State.W, State.ms, start] using ind_le_one _
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  rw [← mean_add]
  simp only [mean_ind_add_not, mean_const]
  refine le_trans ?_ (add_le_add_right a _)
  simp only [← mean_add]
  refine le_mean _ fun ω _ => le_mean _ fun ⟨⟨a, u⟩, D⟩ _ => ?_
  dsimp only
  by_cases h : a ∨ u.b.stale
  · exact le_add_right (le_add_right (le_mean _ fun ps _ => (ind_pos (h.imp_right .inl)).ge))
  rw [ind_pos h, mul_one, loss, if_neg fun x => h (.inr x)]
  refine le_trans ?_ (add_le_add_left ((le_add_tsub (b := mean (padLaw F u.made.length) fun ps => ind (u.Guessed t ps))).trans
    (add_le_add_left (mean_ind_mono _ fun _ _ x => .inr (.inr x)) _)) _)
  split
  · exact le_self_add
  · rw [ind_pos ‹_›, one_mul, add_comm, mean_ind_add_not]
end Vrf.Symmetric.Sets
