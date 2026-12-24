import Common.Tools.Product
import Common.Tools.Given
import Quantum.Textbook.Proof.Basic
import Vrf.Hash.Lottery.Proof.Fresh
import Vrf.Hash.Lottery.Statement.Simulator
/-! # Cells, and what the candidates say of them -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function Common.Subgaussian Quantum.Textbook
variable {α β γ κ : Type}
theorem resample (p : PMF α) (f : α → β) (F : β → α → PMF γ) :
    (p.bind fun u => (given p (f · = f u)).bind (F (f u))) = p.bind fun u => F (f u) u := by
  refine ext_mean fun φ => ?_
  have e (v : β) : p.map f v * mean (given p (f · = v)) (fun x => mean (F v x) φ) =
      mean p fun y => if f y = v then mean (F v y) φ else 0 := by
    have := mul_mean_given p (f · = v) (fun x => mean (F v x) φ)
    convert this using 2
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean_bind, mean_bind]; simp only [mean_bind]
  rw [← mean_map p f fun v => mean (given p (f · = v)) fun x => mean (F v x) φ, mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f y) fun v hv => if_neg hv.symm, if_pos rfl]
theorem pi_update [Fintype κ] [DecidableEq κ] (P : κ → PMF β) (j : κ) (Q : PMF β) :
    pi (update P j Q) = Q.bind fun b => (pi P).map (update · j b) := by
  have one (y : κ → β) : pi (update (fun k => PMF.pure (y k)) j Q) = Q.map (update y j) := by
    ext z
    rw [pi_apply, PMF.map_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self,
      Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)], tsum_eq_single (z j)]
    · split_ifs with c
      · rw [Finset.prod_eq_one, mul_one]
        intro k hk; rw [c, update_of_ne (Finset.ne_of_mem_erase hk)]; simp
      · obtain ⟨k, hk⟩ := not_forall.1 (mt funext c)
        have kj : k ≠ j := by rintro rfl; simp at hk
        rw [update_of_ne kj] at hk
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨kj, Finset.mem_univ _⟩) (by simp [hk]), mul_zero]
    · intro b hb; exact if_neg fun e => hb (by rw [e]; simp)
  have := pi_bind P fun k b => if k = j then Q else PMF.pure b
  rw [show (fun k => (P k).bind fun b => if k = j then Q else PMF.pure b) = update P j Q from funext fun k => by
    by_cases c : k = j
    · subst c; simp
    · simp [c]] at this
  rw [this, show (fun b => (pi P).map (update · j b)) = fun b => (pi P).bind fun y => .pure (update y j b) from rfl, PMF.bind_comm]
  refine congrArg _ (funext fun y => Eq.trans (congrArg pi (funext fun k => ?_)) (one y))
  by_cases c : k = j
  · subst c; simp
  · simp [c]
theorem pi_unif [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β] : pi (fun _ : κ => unif β) = unif (κ → β) := by
  ext y; simp [pi_apply, ENNReal.inv_pow]
theorem unif_comp {ι : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype β] [Nonempty β] {s : ι → κ} (hs : Injective s) :
    (unif (κ → β)).map (· ∘ s) = unif (ι → β) := ext_mean fun φ => by rw [mean_map]; convert Bias.mean_comp hs φ
/-- Equality of plain values. -/
def Sim.same : Sim Id Id := ⟨Eq, fun _ => rfl, fun h k => by cases h; exact k _⟩
namespace Terms
variable (T : Terms) {s : State}
theorem runI_congr {skip skip' value value' stop} (I : State → Prop) (hI : ∀ s g, I s → I (T.next s g))
    (h : ∀ s, I s → s.slot < stop → skip s = skip' s ∧ value s = value' s) (hs : I s) :
    T.runI skip value stop s = T.runI skip' value' stop s := T.sim_run Sim.same stop I hI h s hs
/-- The schedule on a table of cells. -/
def onCells (G : T.Cell → Node) (s : State) : List Candidate :=
  T.runI (fun s => T.gap (G (T.cell false s))) (fun s => G (T.cell true s)) T.slots s
/-- The law of a painted cell. -/
def paintLaw : Node ⊕ ℕ × ℕ → PMF Node | .inl y => .pure y | .inr (k, g) => given (unif Node) fun y => min (T.gap y) k = g
theorem cell_ne {s' : State} (h : T.Later s s') (h1 : s'.slot < T.slots) (h0 : s.spent < T.m) (h2 : s'.spent < T.m) (v v') :
    T.cell v' s' ≠ T.cell v s := fun e => h.ne T h1 h0 h2 (congrArg Prod.fst e).symm (congrArg (·.2.2) e).symm
theorem cell_tf : T.cell false s ≠ T.cell true s := fun e => Bool.false_ne_true (congrArg (·.2.1) e)
theorem onCells_update (hs : s.spent < T.m) (G g v y) : T.onCells (update G (T.cell v s) y) (T.next s g) = T.onCells G (T.next s g) :=
  T.runI_congr (fun s' => T.Later s s' ∧ s'.spent < T.m) (fun s' g h => ⟨h.1.trans T (T.later_next ..), T.next_good h.2 g⟩)
    (fun s' h l => by simp only [update_of_ne (T.cell_ne h.1 l hs h.2 _ _), and_self]) ⟨T.later_next .., T.next_good hs g⟩
/-- The gap that the candidates show. -/
def shows (l : List Candidate) (s : State) : ℕ := (List.range (T.ends s - s.slot)).findIdx fun j => l.any (·.slot = s.slot + j)
theorem paint_eq (l z s) : T.paint l z s = if s.slot < T.slots then
    if z = T.cell false s then .inr (T.ends s - s.slot, T.shows l s) else
      match l.find? (·.slot = s.slot + T.shows l s) with
      | some c => if T.shows l s < T.ends s - s.slot ∧ z = T.cell true s then .inl c.output else T.paint l z (T.next s (T.shows l s))
      | none => T.paint l z (T.next s (T.shows l s))
    else .inr (0, 0) := by rw [paint]; rfl
theorem shows_eq {l : List Candidate} {g : ℕ} (hg : g ≤ T.ends s - s.slot) (h : ∀ c ∈ l, s.slot ≤ c.slot → s.slot + g ≤ c.slot)
    (k : g < T.ends s - s.slot → ∃ c ∈ l, c.slot = s.slot + g) : T.shows l s = g := by
  unfold shows
  rcases hg.eq_or_lt with e | lt
  · rw [List.findIdx_eq_length.2, List.length_range, e]
    intro j hj; simp only [List.mem_range, List.any_eq_false, decide_eq_true_eq] at *
    intro c hc e; have := h c hc; omega
  · refine (List.findIdx_eq (by simpa using lt)).2 ⟨by simpa using k lt, fun j hj => ?_⟩
    simp only [List.getElem_range, List.any_eq_false, decide_eq_true_eq]
    intro c hc e; have := h c hc; omega
/-- Painting reads the candidates from the present slot on. -/
theorem paint_cons {c : Candidate} (l z) (h : c.slot < s.slot) : T.paint (c :: l) z s = T.paint l z s := by
  induction hn : T.slots - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  have e : T.shows (c :: l) s = T.shows l s := by
    unfold shows; congr 1; funext j; simp only [List.any_cons]; rw [decide_eq_false (by omega), Bool.false_or]
  rw [paint_eq, paint_eq T l, e, List.find?_cons_of_neg (by simp; omega)]
  by_cases k : s.slot < T.slots
  · have := T.lt_next s (T.shows l s); rw [ih _ (by omega) (by omega) rfl]
  · rw [if_neg k, if_neg k]
/-- The candidates, and then the cells. -/
def painted (s : State) : PMF ((T.Cell → Node) × List Candidate) :=
  (T.fresh ((unif Node).map T.gap) s).bind fun l => (pi fun z => T.paintLaw (T.paint l z s)).map (·, l)
/-- One pass with the gap g and the draw u, and then the rest. -/
def pass (s : State) (g : ℕ) (u : Node) : PMF ((T.Cell → Node) × List Candidate) := match T.lands s g with
  | some t => (unif Node).bind fun y => (T.painted (T.next s g)).map fun r =>
      (update (update r.1 (T.cell true s) y) (T.cell false s) u, ⟨t, s.spent, y⟩ :: r.2)
  | none => (T.painted (T.next s g)).map fun r => (update r.1 (T.cell false s) u, r.2)
theorem unif_cell (z) : unif (T.Cell → Node) = (unif Node).bind fun y => (unif (T.Cell → Node)).map (update · z y) := by
  rw [← pi_unif, ← pi_update, update_eq_self]
theorem onCells_step (hs : s.spent < T.m) (k : s.slot < T.slots) (G u) : T.onCells (update G (T.cell false s) u) s =
    ((T.lands s (T.gap u)).map (⟨·, s.spent, G (T.cell true s)⟩)).toList ++ T.onCells G (T.next s (T.gap u)) := by
  have key (f : Node → ℕ) (G' : T.Cell → Node) (h1 : G' (T.cell false s) = u) (h2 : G' (T.cell true s) = G (T.cell true s)) :
      T.runI (fun s => f (G' (T.cell false s))) (fun s => G' (T.cell true s)) T.slots s =
      ((T.lands s (f u)).map (⟨·, s.spent, G (T.cell true s)⟩)).toList ++
        T.runI (fun s => f (G' (T.cell false s))) (fun s => G' (T.cell true s)) T.slots (T.next s (f u)) := by
    rw [runI_eq, if_pos k, h1, h2]
  rw [← T.onCells_update hs G _ false u]
  exact key T.gap _ (update_self ..) (update_of_ne T.cell_tf.symm _ _)
end Terms
end Vrf.Hash.Lottery
