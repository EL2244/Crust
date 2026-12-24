import Vrf.Math.Query.Trees
import Common.Tools.Given
import Common.Tools.Law
/-! # Chances, means, trees and tables

Rules for `chance` and `avg`, with bridges to `Common.mean`, and the plain facts on query trees and tables. -/
noncomputable section
namespace Vrf.Bounds
open Classical Common Function
open scoped ENNReal

section Chance
variable {Ω β ι : Type} (μ : PMF Ω) {E F : Ω → Prop}
theorem chance_eq (E : Ω → Prop) : chance μ E = (mean μ fun ω => ind (E ω)).toReal := by rw [chance, mean_ind]
theorem ofReal_chance (E : Ω → Prop) : ENNReal.ofReal (chance μ E) = mean μ fun ω => ind (E ω) := by
  rw [chance_eq, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
theorem chance_nonneg (E : Ω → Prop) : 0 ≤ chance μ E := ENNReal.toReal_nonneg
theorem chance_le_one (E : Ω → Prop) : chance μ E ≤ 1 := by
  rw [chance_eq]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one μ E)
theorem chance_le_of_mean {c : ℝ} (hc : 0 ≤ c) (h : mean μ (fun ω => ind (E ω)) ≤ .ofReal c) : chance μ E ≤ c := by
  rw [chance_eq]; exact ENNReal.toReal_le_of_le_ofReal hc h
theorem mean_le_of_chance {c : ℝ} (h : chance μ E ≤ c) : mean μ (fun ω => ind (E ω)) ≤ .ofReal c := by
  rw [← ofReal_chance]; exact ENNReal.ofReal_le_ofReal h
theorem chance_mono (h : ∀ ω ∈ μ.support, E ω → F ω) : chance μ E ≤ chance μ F := by
  rw [chance_eq, chance_eq]; exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono μ h)
theorem chance_congr (h : ∀ ω ∈ μ.support, E ω ↔ F ω) : chance μ E = chance μ F :=
  le_antisymm (chance_mono μ fun ω s => (h ω s).1) (chance_mono μ fun ω s => (h ω s).2)
theorem chance_not (E : Ω → Prop) : chance μ (fun ω => ¬ E ω) = 1 - chance μ E := toReal_event_compl μ {ω | E ω}
theorem chance_or_le (E F : Ω → Prop) : chance μ (fun ω => E ω ∨ F ω) ≤ chance μ E + chance μ F := by
  simp only [chance_eq]; exact toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) (mean_ind_or_le μ E F)
theorem chance_le_add {G : Ω → Prop} (h : ∀ ω ∈ μ.support, E ω → F ω ∨ G ω) : chance μ E ≤ chance μ F + chance μ G :=
  (chance_mono μ h).trans (chance_or_le μ F G)
theorem chance_exists_le (s : Finset ι) (E : ι → Ω → Prop) :
    chance μ (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, chance μ (E i) := by
  simp only [chance_eq]
  rw [← ENNReal.toReal_sum fun i _ => mean_ind_ne_top _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => mean_ind_ne_top _ _) (mean_ind_exists_le s μ E)
theorem chance_split (E F : Ω → Prop) :
    chance μ E = chance μ (fun ω => E ω ∧ F ω) + chance μ (fun ω => E ω ∧ ¬ F ω) := by
  simp only [chance_eq]
  rw [← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← mean_add]
  congr 2; funext ω; by_cases E ω <;> by_cases F ω <;> simp [ind, *]
theorem chance_true (h : ∀ ω ∈ μ.support, E ω) : chance μ E = 1 := by
  rw [chance_congr μ (F := fun _ => True) fun ω s => by simp [h ω s], chance_eq]; simp [ind]
theorem chance_false (h : ∀ ω ∈ μ.support, ¬ E ω) : chance μ E = 0 := by
  rw [chance_congr μ (F := fun _ => False) fun ω s => by simp [h ω s], chance_eq]; simp [ind]
theorem chance_map (f : Ω → β) (E : β → Prop) : chance (μ.map f) E = chance μ fun ω => E (f ω) := by
  simp only [chance_eq, mean_map]
theorem chance_pure (a : Ω) (E : Ω → Prop) : chance (PMF.pure a) E = if E a then 1 else 0 := by
  rw [chance_eq, mean_pure, ind]; split <;> simp
theorem chance_bind_eq (f : Ω → PMF β) (E : β → Prop) :
    chance (μ.bind f) E = (mean μ fun ω => .ofReal (chance (f ω) E)).toReal := by
  simp only [ofReal_chance]; rw [chance_eq, mean_bind]
theorem chance_bind_le (f : Ω → PMF β) (E : β → Prop) {c : ℝ} (h : ∀ ω ∈ μ.support, chance (f ω) E ≤ c) :
    chance (μ.bind f) E ≤ c := by
  obtain ⟨a, ha⟩ := μ.support_nonempty
  refine chance_le_of_mean _ ((chance_nonneg _ _).trans (h a ha)) ?_
  rw [mean_bind]; exact mean_le _ fun ω s => mean_le_of_chance _ (h ω s)
theorem chance_bind_mono {γ : Type} (f : Ω → PMF β) (g : Ω → PMF γ) {E : β → Prop} {F : γ → Prop}
    (h : ∀ ω ∈ μ.support, chance (f ω) E ≤ chance (g ω) F) : chance (μ.bind f) E ≤ chance (μ.bind g) F := by
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  rw [mean_bind, mean_bind]
  exact mean_mono _ fun ω s => by rw [← ofReal_chance, ← ofReal_chance]; exact ENNReal.ofReal_le_ofReal (h ω s)
theorem chance_unif [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    chance (unif Ω) E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  rw [chance_eq, mean_unif]; simp [ind]

variable [Fintype Ω] {f g : Ω → ℝ}
theorem sum_toReal : ∑ ω, (μ ω).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ← tsum_fintype (L := .unconditional _), PMF.tsum_coe]; rfl
theorem avg_eq_mean (h : ∀ ω, 0 ≤ f ω) : avg μ f = (mean μ fun ω => .ofReal (f ω)).toReal := by
  rw [mean, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun ω _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h ω)]
theorem avg_toReal {φ : Ω → ℝ≥0∞} (h : ∀ ω, φ ω ≠ ⊤) : avg μ (fun ω => (φ ω).toReal) = (mean μ φ).toReal := by
  rw [avg_eq_mean μ fun _ => ENNReal.toReal_nonneg]; simp only [ENNReal.ofReal_toReal (h _)]
theorem mean_ne_top_of_finite {φ : Ω → ℝ≥0∞} (h : ∀ ω, φ ω ≠ ⊤) : mean μ φ ≠ ⊤ := by
  rw [mean, tsum_fintype]; exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (h _)
theorem chance_eq_avg (E : Ω → Prop) : chance μ E = avg μ fun ω => if E ω then 1 else 0 := by
  rw [chance_eq, ← avg_toReal μ fun _ => by unfold ind; split <;> simp]
  congr 1; funext ω; unfold ind; split <;> simp
theorem chance_bind (k : Ω → PMF β) (E : β → Prop) : chance (μ.bind k) E = avg μ fun ω => chance (k ω) E := by
  rw [chance_bind_eq, avg_eq_mean μ fun _ => chance_nonneg _ _]
theorem avg_const (c : ℝ) : avg μ (fun _ => c) = c := by rw [avg, ← Finset.sum_mul, sum_toReal, one_mul]
theorem avg_add : avg μ (fun ω => f ω + g ω) = avg μ f + avg μ g := by simp [avg, mul_add, Finset.sum_add_distrib]
theorem avg_sub : avg μ (fun ω => f ω - g ω) = avg μ f - avg μ g := by simp [avg, mul_sub, Finset.sum_sub_distrib]
theorem avg_mul (c : ℝ) : avg μ (fun ω => c * f ω) = c * avg μ f := by
  simp only [avg, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem avg_sum (s : Finset ι) (F : ι → Ω → ℝ) : avg μ (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, avg μ (F i) := by
  simp only [avg, Finset.mul_sum]; exact Finset.sum_comm
theorem avg_mono (h : ∀ ω ∈ μ.support, f ω ≤ g ω) : avg μ f ≤ avg μ g :=
  Finset.sum_le_sum fun ω _ => by
    by_cases s : ω ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (h ω s) ENNReal.toReal_nonneg
    · simp [show μ ω = 0 by simpa using s]
theorem avg_congr (h : ∀ ω ∈ μ.support, f ω = g ω) : avg μ f = avg μ g :=
  le_antisymm (avg_mono μ fun ω s => (h ω s).le) (avg_mono μ fun ω s => (h ω s).ge)
theorem avg_le {c : ℝ} (h : ∀ ω ∈ μ.support, f ω ≤ c) : avg μ f ≤ c := (avg_mono μ h).trans (avg_const μ c).le
theorem le_avg {c : ℝ} (h : ∀ ω ∈ μ.support, c ≤ f ω) : c ≤ avg μ f := (avg_const μ c).ge.trans (avg_mono μ h)
theorem avg_pure (a : Ω) : avg (PMF.pure a) f = f a := by
  rw [avg, Finset.sum_eq_single a] <;> simp +contextual [PMF.pure_apply]
theorem avg_bind [Fintype β] (k : Ω → PMF β) (f : β → ℝ) : avg (μ.bind k) f = avg μ fun ω => avg (k ω) f := by
  simp only [avg, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [ENNReal.toReal_mul, mul_assoc]
theorem avg_map [Fintype β] (k : Ω → β) (f : β → ℝ) : avg (μ.map k) f = avg μ fun ω => f (k ω) := by
  rw [PMF.map, avg_bind]; simp only [comp, avg_pure]
theorem avg_comm [Fintype β] (ν : PMF β) (F : Ω → β → ℝ) :
    avg μ (fun a => avg ν (F a)) = avg ν fun b => avg μ fun a => F a b := by
  simp only [avg, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Chance

variable {P A B : Type} {Y : P → Type}

namespace Table
variable {D D' : Table P Y} {H H' : Oracle P Y} {p : P}
theorem has_iff : D.Has p ↔ ∃ y, D p = some y := Option.isSome_iff_exists
theorem not_has : ¬ D.Has p ↔ D p = none := by simp [Has]
theorem onto_of_some {y : Y p} (h : D p = some y) (H : Oracle P Y) : D.onto H p = y := by simp [onto, h]
theorem onto_of_not_has (h : ¬ D.Has p) (H : Oracle P Y) : D.onto H p = H p := by simp [onto, not_has.1 h]
theorem fits_onto (D : Table P Y) (H : Oracle P Y) : D.Fits (D.onto H) := fun _ _ h => onto_of_some h H
theorem Fits.onto_eq (h : D.Fits H) : D.onto H = H := funext fun p => by
  rcases e : D p with _ | y
  · simp [onto, e]
  · rw [onto_of_some e, h p y e]
theorem Fits.onto_apply (h : D.Fits H) (H' : Oracle P Y) (p : P) : D.onto H' p = if D.Has p then H p else H' p := by
  rcases e : D p with _ | y
  · simp [onto, Has, e]
  · simp [onto, Has, e, h p y e]
theorem Fits.of_agree (h : D.Fits H) (e : ∀ p, D.Has p → H' p = H p) : D.Fits H' := fun p y s => by
  rw [e p (has_iff.2 ⟨y, s⟩), h p y s]
theorem Fits.agree (h : D.Fits H) (h' : D.Fits H') (s : D.Has p) : H' p = H p := by
  obtain ⟨y, e⟩ := has_iff.1 s; rw [h p y e, h' p y e]
theorem fits_empty (H : Oracle P Y) : Fits (fun _ => none) H := fun _ _ h => by simp at h
theorem onto_empty (H : Oracle P Y) : onto (fun _ => none) H = H := (fits_empty H).onto_eq
theorem has_union : (D.union D').Has p ↔ D.Has p ∨ D'.Has p := by
  rcases e : D p with _ | y <;> simp [union, Has, e]
theorem onto_union (D D' : Table P Y) (H : Oracle P Y) : (D.union D').onto H = D.onto (D'.onto H) := funext fun p => by
  rcases e : D p with _ | y <;> simp [union, onto, e]
theorem Fits.union (h : D.Fits H) (h' : D'.Fits H) : (D.union D').Fits H := fun p y e => by
  unfold Table.union at e; rcases s : D p with _ | z
  · exact h' p y (by simpa [s] using e)
  · exact h p y (by simpa [s] using e)
theorem Fits.left (h : (D.union D').Fits H) : D.Fits H := fun p y e => h p y (by simp [Table.union, e])
/-- If the two tables fit one oracle, an oracle fits the union just if it fits both. -/
theorem Fits.right (h : (D.union D').Fits H') (a : D.Fits H) (b : D'.Fits H) : D'.Fits H' :=
  b.of_agree fun _ s => (a.union b).agree h (has_union.2 (.inr s))
theorem has_update [DecidableEq P] {q : P} {y : Y p} : Has (update D p (some y)) q ↔ q = p ∨ D.Has q := by
  by_cases e : q = p
  · subst e; simp [Has]
  · simp [Has, e]
theorem fits_update [DecidableEq P] (s : ¬ D.Has p) {y : Y p} : Fits (update D p (some y)) H ↔ D.Fits H ∧ H p = y := by
  refine ⟨fun h => ⟨fun q z e => h q z ?_, h p y (by simp)⟩, fun h q z e => ?_⟩
  · rwa [update_of_ne (by rintro rfl; exact s (has_iff.2 ⟨z, e⟩))]
  · by_cases c : q = p
    · subst c; rw [update_self] at e; rw [h.2]; exact Option.some.inj e
    · rw [update_of_ne c] at e; exact h.1 q z e
theorem onto_update [DecidableEq P] (y : Y p) (H : Oracle P Y) (s : ¬ D.Has p) :
    onto (update D p (some y)) H = D.onto (update H p y) := funext fun q => by
  by_cases c : q = p
  · subst c; simp [onto, not_has.1 s]
  · simp [onto, c]
/-- The part of an oracle on a set of points. -/
def part (S : P → Prop) (H : Oracle P Y) : Table P Y := fun p => if S p then some (H p) else none
theorem has_part {S : P → Prop} : (part S H).Has p ↔ S p := by by_cases h : S p <;> simp [part, Has, h]
theorem fits_part {S : P → Prop} : (part S H).Fits H' ↔ ∀ p, S p → H' p = H p :=
  ⟨fun h p s => h p _ (by simp [part, s]), fun h p y e => by
    unfold part at e; split at e
    · rw [h p ‹_›]; exact Option.some.inj e
    · simp at e⟩
/-- The table of a log. The first entry at a point counts. -/
def ofLog : List (Σ p, Y p) → Table P Y
  | [] => fun _ => none
  | e :: V => update (ofLog V) e.1 (some e.2)
theorem has_ofLog {V : List (Σ p, Y p)} : (ofLog V).Has p ↔ p ∈ V.map Sigma.fst := by
  induction V with
  | nil => simp [ofLog, Has]
  | cons e V ih => simp only [ofLog, has_update, ih, List.map_cons, List.mem_cons]
theorem fits_ofLog {V : List (Σ p, Y p)} (h : ∀ e ∈ V, H e.1 = e.2) : (ofLog V).Fits H := by
  induction V with
  | nil => exact fits_empty H
  | cons e V ih =>
    intro q z s
    by_cases c : q = e.1
    · subst c; rw [ofLog, update_self] at s; rw [h e (by simp)]; exact Option.some.inj s
    · rw [ofLog, update_of_ne c] at s; exact ih (fun e m => h e (by simp [m])) q z s
/-- For a log that some oracle gave, to agree with the log is to fit its table. -/
theorem fits_ofLog_iff {V : List (Σ p, Y p)} (h : ∀ e ∈ V, H e.1 = e.2) : (ofLog V).Fits H' ↔ ∀ e ∈ V, H' e.1 = e.2 :=
  ⟨fun f e m => by rw [(fits_ofLog h).agree f (has_ofLog.2 (List.mem_map_of_mem m)), h e m], fits_ofLog⟩
end Table

namespace Tree
variable {H H' : Oracle P Y}
theorem run_eq_eval (H : Oracle P Y) (t : Tree P Y A) : run H t = LowerBounds.Seeds.Stock.Tree.eval t H := by
  induction t with
  | leaf a => rfl
  | node p k ih => exact ih _
theorem mem_asked_iff_reads [DecidableEq P] (H : Oracle P Y) (t : Tree P Y A) (p : P) :
    p ∈ asked H t ↔ p ∈ LowerBounds.Seeds.Stock.Tree.reads t H := by
  induction t with
  | leaf a => simp [asked, LowerBounds.Seeds.Stock.Tree.reads]
  | node q k ih => simp [asked, LowerBounds.Seeds.Stock.Tree.reads, ih]
/-- Two oracles that agree on the points of a run give the same run. -/
theorem congr (t : Tree P Y A) (h : ∀ p ∈ asked H t, H' p = H p) : run H' t = run H t ∧ asked H' t = asked H t := by
  induction t with
  | leaf a => exact ⟨rfl, rfl⟩
  | node p k ih =>
    have e : H' p = H p := h p (by simp [asked])
    have := ih (H p) fun q m => h q (by simp [asked, m])
    simp only [run, asked, e, this, and_self]
theorem run_congr (t : Tree P Y A) (h : ∀ p ∈ asked H t, H' p = H p) : run H' t = run H t := (congr t h).1
theorem asked_congr (t : Tree P Y A) (h : ∀ p ∈ asked H t, H' p = H p) : asked H' t = asked H t := (congr t h).2
theorem seen_eq_part (H : Oracle P Y) (t : Tree P Y A) : seen H t = Table.part (· ∈ asked H t) H := by
  funext p; simp only [seen, Table.part]; congr
theorem has_seen {t : Tree P Y A} {p : P} : (seen H t).Has p ↔ p ∈ asked H t := by rw [seen_eq_part, Table.has_part]
theorem fits_seen {t : Tree P Y A} : (seen H t).Fits H' ↔ ∀ p ∈ asked H t, H' p = H p := by
  rw [seen_eq_part, Table.fits_part]
theorem seen_fits (H : Oracle P Y) (t : Tree P Y A) : (seen H t).Fits H := fits_seen.2 fun _ _ => rfl
theorem run_of_fits {t : Tree P Y A} (h : (seen H t).Fits H') : run H' t = run H t := run_congr t (fits_seen.1 h)
theorem asked_of_fits {t : Tree P Y A} (h : (seen H t).Fits H') : asked H' t = asked H t :=
  asked_congr t (fits_seen.1 h)
theorem seen_of_fits {t : Tree P Y A} (h : (seen H t).Fits H') : seen H' t = seen H t := by
  funext p; simp only [seen, asked_of_fits h]; split
  · rw [fits_seen.1 h p ‹_›]
  · rfl
theorem run_bind (H : Oracle P Y) (t : Tree P Y A) (f : A → Tree P Y B) : run H (bind t f) = run H (f (run H t)) := by
  induction t with
  | leaf a => rfl
  | node p k ih => exact ih _
theorem asked_bind (H : Oracle P Y) (t : Tree P Y A) (f : A → Tree P Y B) :
    asked H (bind t f) = asked H t ++ asked H (f (run H t)) := by
  induction t with
  | leaf a => rfl
  | node p k ih => simp [bind, asked, run, ih]
theorem seen_bind (H : Oracle P Y) (t : Tree P Y A) (f : A → Tree P Y B) :
    seen H (bind t f) = (seen H t).union (seen H (f (run H t))) := by
  funext p; simp only [seen, asked_bind, Table.union, List.mem_append]
  by_cases a : p ∈ asked H t <;> simp [a]
theorem Depth.mono {t : Tree P Y A} {m n : ℕ} (h : Depth t m) (l : m ≤ n) : Depth t n := by
  induction t generalizing m n with
  | leaf a => trivial
  | node p k ih => exact ⟨h.1.trans_le l, fun y => ih y (h.2 y) (by omega)⟩
theorem Depth.length {t : Tree P Y A} {n : ℕ} (h : Depth t n) (H : Oracle P Y) : (asked H t).length ≤ n := by
  induction t generalizing n with
  | leaf a => simp [asked]
  | node p k ih => have := ih _ (h.2 (H p)); have := h.1; simp only [asked, List.length_cons]; omega
theorem Depth.bind {t : Tree P Y A} {f : A → Tree P Y B} {m n : ℕ} (h : Depth t m) (hf : ∀ a, Depth (f a) n) :
    Depth (bind t f) (m + n) := by
  induction t generalizing m with
  | leaf a => exact (hf a).mono (by omega)
  | node p k ih => exact ⟨by have := h.1; omega, fun y => (ih y (h.2 y)).mono (by have := h.1; omega)⟩
theorem Depth.helped {t : Tree P Y A} {n : ℕ} (h : Depth t n) (D : Table P Y) : Depth (helped D t) n := by
  induction t generalizing n with
  | leaf a => trivial
  | node p k ih =>
    unfold Tree.helped; split
    · exact (ih _ (h.2 _)).mono (by omega)
    · exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Depth.calls {t : Tree P Y A} {n : ℕ} (h : Depth t n) (o : P → Bool) : (toProg t).Calls o n := by
  induction t generalizing n with
  | leaf a => trivial
  | node p k ih =>
    have := Bool.toNat_le (o p); have := h.1
    exact ⟨by omega, fun y => (ih y (h.2 y)).mono (by omega)⟩
theorem depth_of_calls {t : Tree P Y A} {n : ℕ} (h : (toProg t).Calls (fun _ => true) n) : Depth t n := by
  induction t generalizing n with
  | leaf a => trivial
  | node p k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem run_helped (D : Table P Y) (H : Oracle P Y) (t : Tree P Y A) : run H (helped D t) = run (D.onto H) t := by
  induction t with
  | leaf a => rfl
  | node p k ih =>
    unfold helped; split
    · rw [ih, run, Table.onto_of_some ‹_›]
    · rw [run, ih, run, Table.onto_of_not_has (Table.not_has.2 ‹_›)]
theorem asked_helped (D : Table P Y) (H : Oracle P Y) (t : Tree P Y A) :
    asked H (helped D t) = (asked (D.onto H) t).filter fun p => ¬ D.Has p := by
  induction t with
  | leaf a => rfl
  | node p k ih =>
    unfold helped; split
    · rename_i y e
      rw [ih, asked, Table.onto_of_some e, List.filter_cons_of_neg (by simp [Table.Has, e])]
    · rename_i e
      rw [asked, ih, asked, Table.onto_of_not_has (Table.not_has.2 e), List.filter_cons_of_pos (by simp [Table.Has, e])]
theorem mem_asked_helped {D : Table P Y} {t : Tree P Y A} {p : P} :
    p ∈ asked H (helped D t) ↔ p ∈ asked (D.onto H) t ∧ ¬ D.Has p := by simp [asked_helped]
theorem toProg_bind (t : Tree P Y A) (f : A → Tree P Y B) : toProg (bind t f) = (toProg t).bind fun a => toProg (f a) := by
  induction t with
  | leaf a => rfl
  | node p k ih => simp only [bind, toProg, Prog.bind, ih]
theorem fixed_toProg (H : Oracle P Y) (t : Tree P Y A) : fixed H (toProg t) = .pure (run H t) := by
  induction t with
  | leaf a => rfl
  | node p k ih => exact ih _
/-- The calls of a run with their answers. -/
def log (H : Oracle P Y) (t : Tree P Y A) : List (Σ p, Y p) := (asked H t).map fun p => ⟨p, H p⟩
theorem logged_toProg (H : Oracle P Y) (t : Tree P Y A) : logged H (toProg t) = .pure (run H t, log H t) := by
  induction t with
  | leaf a => rfl
  | node p k ih => simp only [toProg, logged, ih, PMF.pure_map]; rfl
theorem ofLog_log (H : Oracle P Y) (t : Tree P Y A) : Table.ofLog (log H t) = seen H t := by
  funext p
  have f : (Table.ofLog (log H t)).Fits H := Table.fits_ofLog (by simp [log])
  have s : (Table.ofLog (log H t)).Has p ↔ p ∈ asked H t := by simp [Table.has_ofLog, log]
  by_cases a : p ∈ asked H t
  · obtain ⟨y, e⟩ := Table.has_iff.1 (s.2 a); simp [seen, a, e, f p y e]
  · simp [seen, a, Table.not_has.1 (mt s.1 a)]
end Tree
end Vrf.Bounds
