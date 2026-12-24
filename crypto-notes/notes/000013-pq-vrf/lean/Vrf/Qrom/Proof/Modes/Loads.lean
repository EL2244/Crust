import Vrf.Qrom.Statement.Modes
import Common.Tools.Mean
/-! # Loads and equal inputs, for a fixed list of requests -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
open scoped ENNReal
variable {K Ky Hv Us T Z G α : Type} {M : K → Type} {U : T → Type} {RG : G → Type} (F : Mode M Ky Hv) (Q : ℕ) (home : Us → Z)

theorem unif_update {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] (i : ι)
    (φ : (∀ i, B i) → ℝ≥0∞) : mean (unif _) φ = mean (unif _) fun y => mean (unif (B i)) fun a => φ (update y i a) := by
  let e : (∀ i, B i) × B i ≃ (∀ i, B i) × B i := Involutive.toPerm (fun p => (update p.1 i p.2, p.1 i)) fun p => by simp
  have a := mean_unif_equiv e fun p => φ p.1
  rw [mean_unif_prod, mean_unif_prod] at a
  simp only [mean_const] at a
  exact a.symm
theorem ind_list {β : Type} (l : List β) (p : β → Prop) : ind (∃ x ∈ l, p x) ≤ (l.map fun x => ind (p x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (ind_mono (by simp)).trans ((ind_or_le (p a) _).trans (add_le_add_right ih _))
theorem mean_list {β γ : Type} (p : PMF γ) (l : List β) (g : β → γ → ℝ≥0∞) :
    mean p (fun a => (l.map (g · a)).sum) = (l.map fun x => mean p (g x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mean_add, ih]
theorem list_le {β : Type} (l : List β) {g : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x ∈ l, g x ≤ c) : (l.map g).sum ≤ l.length * c := by
  simpa using List.sum_le_card_nsmul (l.map g) c (by simpa using h)
theorem ofReal_list {β : Type} (l : List β) {g : β → ℝ≥0∞} (h : ∀ x, g x ≠ ⊤) :
    ENNReal.ofReal (l.map fun x => (g x).toReal).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ENNReal.ofReal_add ENNReal.toReal_nonneg (List.sum_nonneg (by simp)), ih,
      ENNReal.ofReal_toReal (h a), List.map_cons, List.sum_cons]
theorem map_eq_mean {β γ : Type} (p : PMF γ) (f : γ → β) (b : β) : p.map f b = mean p fun a => ind (f a = b) := by
  rw [← mean_ind_eq, mean_map]

variable [Fintype Us] [Fintype Ky] [Nonempty Ky]
theorem hit_le {β : Type} {g : Ky → β} (hg : Injective g) (u : Us) (a : β) :
    ((unif (Us → Ky)).map (fun s => g (s u)) a).toReal ≤ (if ∃ k, g k = a then 1 else 0) / Fintype.card Ky := by
  rw [map_eq_mean, unif_update u]
  simp only [update_self, mean_const]
  split
  · rename_i h
    obtain ⟨k, rfl⟩ := h
    simp only [hg.eq_iff, mean_ind_eq, unif_apply]; simp
  · rename_i h
    rw [(mean_ind_eq_zero _ _).2 fun k _ e => h ⟨k, e⟩]; simp
/-- A load above μ/N needs μ + 1 entries. -/
theorem many {β E ι : Type} {e : List E} {pt : E → ι} (nd : (e.map pt).Nodup) (us : E → Us) {g : E → Ky → β}
    (hg : ∀ x, Injective (g x)) {a : β} {μ : ℕ}
    (h : (μ : ℝ) / Fintype.card Ky < (e.map fun x => ((unif (Us → Ky)).map (fun s => g x (s (us x))) a).toReal).sum) :
    ∃ r : Fin (μ + 1) → E, (∀ i, r i ∈ e ∧ ∃ k, g (r i) k = a) ∧ Injective fun i => pt (r i) := by
  let l := e.filter fun x => ∃ k, g x k = a
  have sum : (e.map fun x => ((unif (Us → Ky)).map (fun s => g x (s (us x))) a).toReal).sum ≤ l.length / Fintype.card Ky := by
    clear h nd
    induction e with
    | nil => simp [l]
    | cons x e ih =>
      have := hit_le (hg x) (us x) a
      simp only [l, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
      by_cases c : ∃ k, g x k = a
      · simp only [c, if_true, decide_true, List.length_cons] at this ⊢
        push_cast; rw [add_div]; linarith
      · simp only [c, if_false, decide_false, zero_div] at this ⊢
        simp only [Bool.false_eq_true, if_false]; linarith
  have len : μ < l.length := by
    have := (div_lt_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos)).1 (h.trans_le sum)
    exact_mod_cast this
  have nd' : (l.map pt).Nodup := nd.sublist (List.filter_sublist.map pt)
  refine ⟨fun i => l[i.1]'(by omega), fun i => by simpa [l] using List.mem_filter.1 (List.getElem_mem (l := l) _), fun i j ij => ?_⟩
  have := (nd'.getElem_inj_iff (i := i.1) (j := j.1) (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using ij)
  exact Fin.ext this
/-- Calls of two users meet with chance at most ε for each call. -/
theorem clash {β E : Type} (e : List E) (us : E → Us) (g : E → Ky → β) {ε : ℝ}
    (h : ∀ a, (e.map fun x => ((unif (Us → Ky)).map (fun s => g x (s (us x))) a).toReal).sum ≤ ε) :
    mean (unif (Us → Ky)) (fun s => ind (∃ x' ∈ e, ∃ x ∈ e, us x ≠ us x' ∧ g x (s (us x)) = g x' (s (us x')))) ≤
      e.length * .ofReal ε := by
  refine (mean_mono _ fun s _ => ind_list e _).trans ((mean_list _ e _).le.trans (list_le e fun x' _ => ?_))
  rw [unif_update (us x'), mean_comm]
  refine mean_le _ fun k _ => le_trans (mean_mono _ fun s _ => (ind_mono ?_).trans
    (ind_list e fun x => g x (s (us x)) = g x' k)) ?_
  · rintro ⟨x, hx, ne, eq⟩
    exact ⟨x, hx, by simpa [update_of_ne ne] using eq⟩
  · rw [mean_list _ e fun x (s : Us → Ky) => ind (g x (s (us x)) = g x' k)]
    simp only [← map_eq_mean]
    rw [← ofReal_list e fun x => PMF.apply_ne_top _ _]
    exact ENNReal.ofReal_le_ofReal (h _)

/-- A request with its value of H and its answer. -/
abbrev Entry (Us Z : Type) := (f : Us × Z × Hv) × M (F.key f.2.2)
def logged (x : Entry F Us Z) : (c : Keyed.Req M (Us → Ky)) × M c.key := ⟨F.req x.1.1 x.1.2.2, x.2⟩
/-- The user and the point of a request. -/
def tag (x : Entry F Us Z) : Us × Z := (x.1.1, x.1.2.1)
/-- The list holds t points that meet ok, with values in X. -/
def Has {t : ℕ} (ok : (Fin t → Z) → Prop) (X : Set (Fin t → Hv)) (l : List (Us × Z × Hv)) : Prop :=
  ∃ r : Fin t → Us × Z × Hv, (∀ i, r i ∈ l) ∧ ok (fun i => (r i).2.1) ∧ (fun i => (r i).2.2) ∈ X
theorem allowed_ne {a b : Us × Z} (h : Allowed home a b) : a ≠ b := fun e => by subst e; simp [Allowed] at h
theorem allowed_of {e : List (Entry F Us Z)} (nd : (e.map (tag F)).Pairwise (Allowed home)) {x x'} (hx : x ∈ e) (hx' : x' ∈ e)
    (ne : tag F x ≠ tag F x') : Allowed home (tag F x) (tag F x') :=
  haveI : Std.Symm (Allowed home) := ⟨fun _ _ h => Or.imp Ne.symm (fun h => ⟨h.1.symm, h.2.2, h.2.1⟩) h⟩
  nd.forall (List.mem_map_of_mem hx) (List.mem_map_of_mem hx') ne
/-- Requests that share an input have distinct points, or one point is a shared home. -/
theorem crowd_cases {e : List (Entry F Us Z)} (nd : (e.map (tag F)).Pairwise (Allowed home)) (h3 : ¬ Triple home) {μ : ℕ}
    (hμ : 2 ≤ μ) {r : Fin (μ + 1) → Entry F Us Z} (hr : ∀ i, r i ∈ e) (inj : Injective fun i => tag F (r i)) {a}
    (ha : ∀ i, ∃ k, F.input (r i).1.2.2 k = a) :
    Has Injective (F.Crowd (μ + 1)) (e.map (·.1)) ∨ Has (Beside home) (F.Crowd 2) (e.map (·.1)) := by
  by_cases c : Injective fun i => (r i).1.2.1
  · exact .inl ⟨fun i => (r i).1, fun i => List.mem_map_of_mem (hr i), c, a, ha⟩
  have both {i j} (ij : i ≠ j) (u : (r i).1.2.1 = (r j).1.2.1) : (r i).1.1 ≠ (r j).1.1 ∧ (r i).1.2.1 = home (r i).1.1 :=
    (allowed_of F home nd (hr i) (hr j) fun v => ij (inj v)).elim (absurd u) fun v => ⟨v.1, v.2.1⟩
  obtain ⟨i, j, u, ij⟩ : ∃ i j, (r i).1.2.1 = (r j).1.2.1 ∧ i ≠ j := by simpa [Injective] using c
  obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, j} : Finset _) := by
    by_contra! h
    have := Finset.card_le_card fun x (_ : x ∈ Finset.univ) => h x
    have := Finset.card_le_two (a := i) (b := j)
    simp at *; omega
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  have hi := both ij u
  have hj := both ij.symm u.symm
  refine .inr ⟨![(r i).1, (r l).1], fun n => ?_, ⟨fun v => h3 ?_, ((r i).1.1, (r j).1.1), ?_, hi.2.symm⟩, a, fun n => ?_⟩
  · fin_cases n <;> exact List.mem_map_of_mem (hr _)
  · have v : (r l).1.2.1 = (r i).1.2.1 := v.symm
    have h1 := both hl.1 v
    have h2 := both hl.2 (v.trans u)
    refine ⟨![(r i).1.1, (r j).1.1, (r l).1.1], fun m n mn => ?_, fun n => ?_⟩
    · have := hi.1; have := hj.1; have := h1.1; have := h2.1; have := h1.1.symm; have := h2.1.symm
      fin_cases m <;> fin_cases n <;> first | rfl | exact absurd mn ‹_›
    · fin_cases n
      · rfl
      · exact hj.2.symm.trans (u.symm.trans hi.2)
      · exact h1.2.symm.trans (v.trans hi.2)
  · simpa [pairs] using ⟨hi.1, hi.2.symm.trans (u.trans hj.2)⟩
  · fin_cases n <;> exact ha _
variable [∀ k, AddCommGroup (M k)]
def output (x : Entry F Us Z) (k : Ky) : Sigma M := ⟨F.key x.1.2.2, x.2 - F.lam x.1.2.2 k⟩
/-- Two requests that can have one output of the cipher. -/
def Shared (e : List (Entry F Us Z)) : Prop :=
  ∃ x ∈ e, ∃ x' ∈ e, tag F x ≠ tag F x' ∧ ∃ k k', output F x k = output F x' k'
theorem input_inj (v : Hv) : Injective (F.input v) := fun _ _ e => F.z_inj v (eq_of_heq (Sigma.mk.inj e).2)
theorem output_inj (x : Entry F Us Z) : Injective (output F x) := fun _ _ e =>
  F.lam_inj _ (sub_right_injective (eq_of_heq (Sigma.mk.inj e).2))
/-- The chance over the keys that a log is bad. -/
theorem bad_le {e : List (Entry F Us Z)} {μ : ℕ} (hμ : 2 ≤ μ) (h3 : ¬ Triple home) (len : e.length ≤ Q)
    (nd : (e.map (tag F)).Pairwise (Allowed home)) :
    mean (unif (Us → Ky)) (fun s => ind (Keyed.Bad (unif _) Q (μ / Fintype.card Ky) s (e.map (logged F)))) ≤
      ind (Has Injective (F.Crowd (μ + 1)) (e.map (·.1))) + ind (Has Injective F.Twin (e.map (·.1))) +
      ind (Has (Beside home) (F.Crowd 2) (e.map (·.1))) +
      ind ((¬ ∀ v, Surjective (F.z v)) ∧ Shared F e) + Q * .ofReal (μ / Fintype.card Ky) := by
  have one : ∀ {p : Prop} {c : ℝ≥0∞}, p → ind p ≤ c → mean (unif (Us → Ky))
      (fun s => ind (Keyed.Bad (unif _) Q (μ / Fintype.card Ky) s (e.map (logged F)))) ≤ c := fun hp hc =>
    (mean_ind_le_one _ _).trans ((ind_pos hp).ge.trans hc)
  have ein : ∀ a, Keyed.loadIn (unif (Us → Ky)) (e.map (logged F)) a =
      (e.map fun x => ((unif (Us → Ky)).map (fun s => F.input x.1.2.2 (s x.1.1)) a).toReal).sum := fun a => by
    rw [Keyed.loadIn, List.map_map]; rfl
  have eout : ∀ a, Keyed.loadOut (unif (Us → Ky)) (e.map (logged F)) a =
      (e.map fun x => ((unif (Us → Ky)).map (fun s => output F x (s x.1.1)) a).toReal).sum := fun a => by
    rw [Keyed.loadOut, List.map_map]; rfl
  have nd' : (e.map (tag F)).Nodup := nd.imp (allowed_ne home)
  by_cases c1 : Has Injective (F.Crowd (μ + 1)) (e.map (·.1))
  · exact one c1 (le_add_right (le_add_right (le_add_right le_self_add)))
  by_cases c2 : Has Injective F.Twin (e.map (·.1))
  · exact one c2 (le_add_right (le_add_right (le_add_right le_add_self)))
  by_cases c4 : Has (Beside home) (F.Crowd 2) (e.map (·.1))
  · exact one c4 (le_add_right (le_add_right le_add_self))
  by_cases c3 : (¬ ∀ v, Surjective (F.z v)) ∧ Shared F e
  · exact one c3 (le_add_right le_add_self)
  have hin : ∀ a, Keyed.loadIn (unif (Us → Ky)) (e.map (logged F)) a ≤ μ / Fintype.card Ky := fun a => not_lt.1 fun h => by
    obtain ⟨r, hr, inj⟩ := many nd' (·.1.1) (fun x => input_inj F x.1.2.2) (ein a ▸ h)
    exact (crowd_cases F home nd h3 hμ (fun i => (hr i).1) inj fun i => (hr i).2).elim c1 c4
  have hout : ∀ a, Keyed.loadOut (unif (Us → Ky)) (e.map (logged F)) a ≤ μ / Fintype.card Ky := fun a => not_lt.1 fun h => by
    obtain ⟨r, hr, inj⟩ := many nd' (·.1.1) (output_inj F) (eout a ▸ h)
    by_cases onto : ∀ v, Surjective (F.z v)
    · refine (crowd_cases F home nd h3 hμ (fun i => (hr i).1) inj (a := ⟨a.1, 0⟩) fun i => ?_).elim c1 c4
      obtain ⟨k, ek⟩ := (hr i).2
      obtain ⟨k', hk⟩ := onto (r i).1.2.2 0
      rw [show a.1 = F.key (r i).1.2.2 from (congrArg Sigma.fst ek).symm]
      exact ⟨k', congrArg (Sigma.mk _) hk⟩
    · obtain ⟨k, hk⟩ := (hr 0).2
      obtain ⟨k', hk'⟩ := (hr ⟨1, by omega⟩).2
      exact c3 ⟨onto, _, (hr 0).1, _, (hr _).1, fun u => by simpa using inj u, k, k', hk.trans hk'.symm⟩
  refine le_add_left (le_trans (mean_ind_mono _ fun s _ hs => ?_) ((clash e (·.1.1) (fun x => F.input x.1.2.2)
    fun a => ein a ▸ hin a).trans (by gcongr)))
  rcases hs with hs | ⟨a, hs⟩ | ⟨a, hs⟩ | hs
  · simp at hs; omega
  · exact absurd (hin a) (not_le.2 hs)
  · exact absurd (hout a) (not_le.2 hs)
  by_contra no
  refine hs ?_
  rw [List.map_map, List.Nodup, List.pairwise_map]
  refine (List.pairwise_map.1 nd).imp_of_mem fun {x x'} hx hx' al eq => ?_
  by_cases u : x.1.1 = x'.1.1
  · have ne : x.1.2.1 ≠ x'.1.2.1 := al.elim id fun v => absurd u v.1
    refine c2 ⟨![x.1, x'.1], fun i => ?_, fun i j ij => ?_, s x.1.1, ?_⟩
    · fin_cases i <;> exact List.mem_map_of_mem ‹_›
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd ij ne | exact absurd ij.symm ne
    · have : F.input x.1.2.2 (s x.1.1) = F.input x'.1.2.2 (s x'.1.1) := eq
      rwa [← u] at this
  · exact no ⟨x', hx', x, hx, u, eq⟩

end Vrf.Qrom.Modes
