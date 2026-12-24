import Vrf.Transparency.Proof.Cascade.Salts
/-! # The simulator for pointers, and the game on two sequences -/
noncomputable section
namespace Vrf.Transparency.Salted
open Classical Common Function Vrf.Core.Proof Vrf.Math
open scoped ENNReal
variable {X Salt C Y D : Type} [Fintype Salt] [Nonempty Salt] (pos : X → Option Y) (ρ : PMF D) (μ : PMF Y)

/-- The known names, the unopened updates, the opened records and the table. -/
abbrev State (X Salt C Y D : Type) := ((Set X × List (X × C × Y × D)) × Open X Salt C Y D) × Table X Salt C Y D
abbrev strip (l : List (Salt × C × Y × D)) : List (Salt × C) := l.map fun r => (r.1, r.2.1)
/-- The directory and the simulator as one host. -/
def joint (c : Call X Salt C (X × C)) (u : (Set X × List (X × C × Y × D)) × Open X Salt C Y D) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (leaks c u.1).serve (simulator ρ μ) u.2
abbrev sim := under (ro (laws (Salt := Salt) (C := C) pos ρ μ)) (joint ρ μ)
abbrev srv := under (ro (laws (Salt := Salt) (C := C) pos ρ μ)) server
def full (o : Open X Salt C Y D) (m : List (Salt × X × C × Y × D)) : Open X Salt C Y D := fun x => o x ++ mine x m
def built (f : Open X Salt C Y D) (T : Table X Salt C Y D) : (X → List (Salt × C)) × Table X Salt C Y D := (fun x => strip (f x), laid f T)
/-- The server's state that a state of the simulator stands for. -/
def fill (t : State X Salt C Y D) := (salted t.1.1.2).map fun m => built (full t.1.2 m) t.2
def waiting (L : List (X × C × Y × D)) (x : X) := (L.filter (·.1 = x)).map (·.2)
abbrev size (t : State X Salt C Y D) (x : X) := (t.1.2 x).length + (waiting t.1.1.2 x).length
theorem mine_shape {t : State X Salt C Y D} {m} (h : m ∈ (salted (Salt := Salt) t.1.1.2).support) (x) : (mine x m).map (·.2) = waiting t.1.1.2 x := by
  rw [waiting, ← salted_shape h, List.filter_map, mine, List.map_map, List.map_map]; rfl
theorem full_length {t : State X Salt C Y D} {m} (h : m ∈ (salted (Salt := Salt) t.1.1.2).support) (x) : (full t.1.2 m x).length = size t x := by
  rw [full, List.length_append, size, ← mine_shape h, List.length_map]
structure Inv (t : State X Salt C Y D) : Prop where
  told : ∀ x, ∀ a ∈ (waiting t.1.1.2 x).head?, ∀ r ∈ (t.1.2 x).getLast?, t.2 (.inl (.inr (r.1, x, (t.1.2 x).length - 1))) = some a.2.1
  dark : ∀ x ∉ t.1.1.1, waiting t.1.1.2 x = [] → t.1.2 x = [] ∧ pos x = none ∧ t.2 (.inr x) = none
  known : ∀ x ∈ t.1.1.1, waiting t.1.1.2 x = []
/-- The calls made so far at versions that do not exist yet. -/
def owed (t : State X Salt C Y D) : ℝ≥0∞ :=
  (∑' z : Point X Salt C, ind (t.2 (.inl z) ≠ none ∧ size t (name (C := C) (.inl z)) ≤ rank (.inl z))) / Fintype.card Salt
/-- A salt at a place that no lookup has opened. -/
theorem mean_salt (t : State X Salt C Y D) (x i) (le : (t.1.2 x).length ≤ i) (P : Salt → Prop) :
    mean (salted t.1.1.2) (fun m => ind (∃ r ∈ (full t.1.2 m x)[i]?, P r.1)) ≤ mean (unif Salt) fun s => ind (P s) := by
  simp only [full, List.getElem?_append_right le]
  refine (mean_split x _ fun a _ => ind (∃ r ∈ a[i - (t.1.2 x).length]?, P r.1)).trans_le ?_
  simpa only [mean_const] using mean_at _ _ P

/-! ## The three calls -/
theorem sim_hash (z) (t : State X Salt C Y D) (φ) : mean (sim pos ρ μ (.hash z) t) φ =
    mean (read (laws pos ρ μ) t.1.2 (.inl z) t.2) fun r => φ (r.1, t.1, r.2) := by
  simp only [under, joint, leaks, simulator, serve_map, serve_call, mean_map, mean_lawWith_map]
theorem sim_put (x c) (t : State X Salt C Y D) (φ) : mean (sim pos ρ μ (.put (x, c)) t) φ =
    mean (lawWith (ro (laws pos ρ μ)) (if x ∈ t.1.1.1 then label (programmed t.1.2) x (strip (t.1.2 x)) else sample μ) t.2) fun r =>
      mean ρ fun d => φ ((r.1, d), ((t.1.1.1 \ {x}, t.1.1.2 ++ [(x, c, r.1, d)]), t.1.2), r.2) := by
  simp only [under, joint, leaks, simulator, serve_map, serve_call, mean_map, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_sample]
  split <;> rfl
theorem sim_lookup (x) (t : State X Salt C Y D) (φ) : mean (sim pos ρ μ (.lookup x) t) φ = mean (salted (waiting t.1.1.2 x)) fun a =>
    let o := update t.1.2 x (t.1.2 x ++ a)
    mean (read (laws pos ρ μ) o (.inr x) t.2) fun r => φ ((r.1, strip (o x)), ((insert x t.1.1.1, t.1.1.2.filter (·.1 ≠ x)), o), r.2) := by
  simp only [under, joint, leaks, simulator, serve_map, serve_call, mean_map, mean_lawWith_map, mean_lawWith_seq, law_salted]
  rfl
theorem of_mean {α : Type} {p : PMF α} {P : α → Prop} (h : mean p (fun a => ind (¬ P a)) ≤ 0) : ∀ a ∈ p.support, P a := fun a m =>
  not_not.1 ((mean_ind_eq_zero ..).1 (le_zero_iff.1 h) a m)
omit [Fintype Salt] [Nonempty Salt] in
theorem label_cases (l : List (Salt × C × Y × D)) (x : X) {G : Type} {A : G → Type} (ask : (z : _) → Prog G A (Oracles X Salt C Y D z)) :
    l = [] ∧ label ask x (strip l) = ask (.inr x) ∨
      ∃ r ∈ l.getLast?, label ask x (strip l) = ask (.inl (.inr (r.1, x, l.length - 1))) := by
  rcases l.eq_nil_or_concat with rfl | ⟨l, r, rfl⟩
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨r, by simp, by
    simp only [label, strip, List.concat_eq_append, List.getLast?_map, List.getLast?_concat, Option.map_some, Option.elim, List.length_map]
    rw [List.length_map]⟩]
omit [Fintype Salt] [Nonempty Salt] in
theorem waiting_put (L : List (X × C × Y × D)) (x a x') :
    waiting (L ++ [(x, a)]) x' = waiting L x' ++ if x = x' then [a] else [] := by
  by_cases h : x = x' <;> simp [waiting, h]
omit [Fintype Salt] [Nonempty Salt] in
theorem waiting_lookup (L : List (X × C × Y × D)) (x x') :
    waiting (L.filter (·.1 ≠ x)) x' = if x' = x then [] else waiting L x' := by
  simp only [waiting, List.filter_filter]
  split_ifs with h
  · simp [h]
  · exact congrArg _ (List.filter_congr fun a _ => by by_cases q : a.1 = x' <;> simp [q, h])
/-- What the label of an update does to the table. -/
theorem mem_label {t : State X Salt C Y D} {x r} (m : r ∈ (lawWith (ro (laws pos ρ μ))
    (if x ∈ t.1.1.1 then label (programmed t.1.2) x (strip (t.1.2 x)) else sample μ) t.2).support) :
    (∀ z, name z ≠ x ∨ rank z ≠ (t.1.2 x).length ∨ z matches .inl (.inl _) → r.2 z = t.2 z) ∧ (∀ z v, t.2 z = some v → r.2 z = some v) ∧
    (x ∈ t.1.1.1 → ∀ a ∈ (t.1.2 x).getLast?, r.2 (.inl (.inr (a.1, x, (t.1.2 x).length - 1))) = some r.1) := by
  have one {z r} (m : r ∈ (read (laws pos ρ μ) t.1.2 z t.2).support) (z' v) (e : t.2 z' = some v) : r.2 z' = some v := by
    by_cases q : z' = z
    · subst q; exact (mem_read _ m).2.1 v e
    · exact ((mem_read _ m).1 z' q).trans e
  split_ifs at m with k
  swap; · rw [(mem_lawWith_sample.1 m).2]; exact ⟨fun _ _ => rfl, fun _ _ => id, (absurd · k)⟩
  rcases label_cases (t.1.2 x) x (programmed t.1.2) with ⟨e, l⟩ | ⟨a, ha, l⟩ <;> rw [l] at m
  · exact ⟨fun z h => (mem_read _ m).1 z (by rintro rfl; simp [name, rank, e] at h), one m, fun _ a ha => by simp [e] at ha⟩
  · have p : (t.1.2 x).length - 1 + 1 = (t.1.2 x).length := Nat.sub_add_cancel (List.length_pos_iff.2 fun e => by simp [e] at ha)
    exact ⟨fun z h => (mem_read _ m).1 z (by rintro rfl; simp [name, rank, p] at h), one m, fun _ a' ha' =>
      Option.mem_unique ha ha' ▸ (mem_read _ m).2.2 (forced_none p.ge)⟩
theorem inv_step (c) (t : State X Salt C Y D) (i : Inv pos t) : ∀ r ∈ (sim pos ρ μ c t).support, Inv pos r.2 := by
  refine of_mean ?_
  rcases c with z | ⟨x, c⟩ | x
  · rw [sim_hash]
    refine mean_le _ fun r m => (ind_neg (not_not.2 ⟨fun x a ha r' hr => ?_, fun x k e => ?_, i.known⟩)).le
    · by_cases q : Sum.inr (r'.1, x, (t.1.2 x).length - 1) = z
      · subst q; exact (mem_read _ m).2.1 _ (i.told x a ha r' hr)
      · exact ((mem_read _ m).1 _ (by simpa using q)).trans (i.told x a ha r' hr)
    · exact (i.dark x k e).imp_right (.imp_right ((mem_read _ m).1 (.inr x) nofun).trans)
  · rw [sim_put]
    refine mean_le _ fun r m => mean_le _ fun d _ => (ind_neg (not_not.2 ⟨fun x' a ha r' hr => ?_, fun x' k e => ?_, fun x' k => ?_⟩)).le <;>
      obtain ⟨off, up, tell⟩ := mem_label pos ρ μ m
    · rw [waiting_put] at ha
      rcases w : waiting t.1.1.2 x' with _ | ⟨b, l⟩
      · split_ifs at ha with q
        · subst q
          obtain rfl : (c, r.1, d) = a := by simpa [w] using ha
          exact tell (by_contra fun k => by simp [(i.dark x k w).1] at hr) r' hr
        · simp [w] at ha
      · exact up _ _ (i.told x' a (by simpa [w] using ha) r' hr)
    · rw [waiting_put] at e
      have q : x ≠ x' := fun q => by simp [q] at e
      exact (i.dark x' (fun h => k ⟨h, q.symm⟩) (by simpa [q] using e)).imp_right (.imp_right (off (.inr x') (.inl q.symm)).trans)
    · rw [waiting_put, i.known x' k.1, if_neg fun q => k.2 q.symm]; rfl
  · rw [sim_lookup]
    refine mean_le _ fun a _ => mean_le _ fun r m => (ind_neg (not_not.2 ⟨fun x' a ha r' hr => ?_, fun x' k e => ?_, fun x' k => ?_⟩)).le <;>
      simp only [waiting_lookup] at * <;> by_cases q : x' = x
    · simp [q] at ha
    · simp only [update_of_ne q, if_neg q] at ha hr ⊢
      exact ((mem_read _ m).1 (.inl _) nofun).trans (by rw [update_of_ne q]; exact i.told x' a ha r' hr)
    · exact absurd (.inl q) k
    · simp only [update_of_ne q, if_neg q] at e ⊢
      exact (i.dark x' (mt .inr k) e).imp_right (.imp_right ((mem_read _ m).1 _ (by simpa using q)).trans)
    · exact if_pos q
    · exact (if_neg q).trans (i.known x' (k.resolve_left q))

theorem step_hash (z) (t : State X Salt C Y D) (i : Inv pos t) : ∃ c, c + mean (sim pos ρ μ (.hash z) t) (fun r => owed r.2) ≤
    owed t + (Fintype.card Salt : ℝ≥0∞)⁻¹ ∧ ∀ F, (∀ r, F r ≤ 1) → mean (fill t) (fun s => mean (srv pos ρ μ (.hash z) s) F) ≤
      mean (sim pos ρ μ (.hash z) t) (fun r => mean (fill r.2) fun s => F (r.1, s)) + c := by
  refine ⟨if rank (.inl z) < size t (name (.inl z)) then (Fintype.card Salt : ℝ≥0∞)⁻¹ else 0, ?_, fun F one => ?_⟩
  · rw [sim_hash, add_comm, ← mean_add_const]
    refine mean_le _ fun r m => ?_
    have off z' (n : z' ≠ z) : r.2 (.inl z') = t.2 (.inl z') := (mem_read _ m).1 _ (by simpa using n)
    split_ifs with l
    · refine add_le_add_left (ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun z' => ind_mono fun h => ?_) _) _
      exact ⟨off z' (by rintro rfl; exact l.not_ge h.2) ▸ h.1, h.2⟩
    · rw [add_zero, owed, owed, ← one_div, ← ENNReal.add_div, ← tsum_ite_eq z (fun _ => (1 : ℝ≥0∞)), ← ENNReal.tsum_add]
      refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun z' => ?_) _
      split_ifs with e
      exacts [(ind_le_one _).trans le_add_self, le_add_right (ind_mono fun h => ⟨off z' e ▸ h.1, h.2⟩)]
  let B (m : List (Salt × X × C × Y × D)) := ¬ (forced (full t.1.2 m) (.inl z) = forced t.1.2 (.inl z) ∨
    forced t.1.2 (.inl z) = none ∧ forced (full t.1.2 m) (.inl z) = t.2 (.inl z))
  have rare : mean (salted t.1.1.2) (fun m => ind (B m)) ≤
      if rank (.inl z) < size t (name (.inl z)) then (Fintype.card Salt : ℝ≥0∞)⁻¹ else 0 := by
    split_ifs with l
    swap
    · exact mean_le _ fun m h => (ind_neg (not_not.2 (.inl ((forced_none ((full_length h _).trans_le (not_lt.1 l))).trans
        (forced_none (le_self_add.trans (not_lt.1 l))).symm)))).le
    have hit (x j a) (le : (t.1.2 x).length ≤ j) := (mean_salt t x j le (· = a)).trans_eq ((mean_ind_eq ..).trans (unif_apply a))
    by_cases lt : rank (.inl z) < (t.1.2 (name (.inl z))).length
    · exact (mean_le _ fun m h => (ind_neg (not_not.2 (.inl (forced_append rfl lt)))).le).trans zero_le
    have n := forced_none (not_lt.1 lt)
    rcases z with ⟨a, x, j, c⟩ | ⟨a, x, j⟩
    · refine le_trans (mean_mono _ fun m _ => ind_mono fun b => by_contra fun w => b (.inl (.trans ?_ n.symm))) (hit x j a (not_lt.1 lt))
      simp only [forced, Option.bind_eq_none_iff]
      exact fun r e => if_neg fun q => w ⟨r, e, q.1⟩
    by_cases le : (t.1.2 x).length ≤ j
    · refine le_trans (mean_mono _ fun m _ => ind_mono fun b => by_contra fun w => b (.inl (.trans ?_ n.symm))) (hit x j a le)
      simp only [forced, Option.bind_eq_none_iff]
      exact fun r e => if_neg fun q => w ⟨r, e, q⟩
    have e : (t.1.2 x).length = j + 1 := le_antisymm (not_lt.1 lt) (not_le.1 le)
    refine (mean_le _ fun m h => (ind_neg (not_not.2 ?_)).le).trans zero_le
    obtain ⟨o, r, eo⟩ : ∃ o r, t.1.2 x = o ++ [r] := by
      simpa only [List.concat_eq_append] using (t.1.2 x).eq_nil_or_concat.resolve_left fun q => by simp [q] at e
    obtain rfl : o.length = j := by simpa [eo] using e
    rcases w : mine x m with _ | ⟨b, l⟩
    · exact .inl (forced_congr (by simp [name, full, w]))
    by_cases q : r.1 = a
    · have := i.told x b.2 (by simp [← mine_shape h, w]) r (by simp [eo])
      exact .inr ⟨n, by
        rw [show (t.1.2 x).length - 1 = o.length by simp [eo], q] at this; simpa [forced, full, eo, w, q] using this.symm⟩
    · exact .inl (.trans (by simp [forced, full, eo, q]) n.symm)
  rw [sim_hash]
  simp only [fill, mean_map]
  rw [mean_comm]
  refine (mean_le_add_bad _ (fun _ => mean_le_one _ one) fun m _ b => ?_).trans (add_le_add_right rare _)
  simp only [under, server, mean_map, mean_lawWith_map, lawWith_call]
  exact (ro_laid _ (not_not.1 b) _).le

theorem step_lookup (x) (t : State X Salt C Y D) : mean (sim pos ρ μ (.lookup x) t) (fun r => owed r.2) ≤ owed t ∧
    ∀ F, mean (fill t) (fun s => mean (srv pos ρ μ (.lookup x) s) F) =
      mean (sim pos ρ μ (.lookup x) t) fun r => mean (fill r.2) fun s => F (r.1, s) := by
  refine ⟨?_, fun F => ?_⟩ <;> rw [sim_lookup]
  · refine mean_le _ fun a ha => mean_le _ fun r m => ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun z => ind_mono fun h =>
      ⟨(mem_read _ m).1 (.inl z) nofun ▸ h.1, le_trans (le_of_eq ?_) h.2⟩) _
    simp only [size, waiting_lookup]
    split_ifs with q
    · rw [q, update_self, List.length_append, ← salted_shape ha, List.length_map]; rfl
    · rw [update_of_ne q]
  have e (m : List (Salt × X × C × Y × D)) : full t.1.2 m = full (update t.1.2 x (t.1.2 x ++ mine x m)) (m.filter (·.2.1 ≠ x)) := funext fun x' => by
    by_cases q : x' = x
    · simp [full, q, mine, List.filter_filter]
    · simp only [full, update_of_ne q, mine, List.filter_filter]
      exact congrArg (_ ++ List.map _ ·) (List.filter_congr fun a _ => by by_cases w : a.2.1 = x' <;> simp [w, q])
  simp only [fill, mean_map]
  rw [funext fun m => congrArg (fun f => mean (srv pos ρ μ (.lookup x) (built f t.2)) F) (e m),
    mean_split x _ fun a m => mean (srv pos ρ μ (.lookup x) (built (full (update t.1.2 x (t.1.2 x ++ a)) m) t.2)) F]
  refine mean_congr _ fun a _ => .trans (mean_congr _ fun m h => ?_) (mean_comm ..)
  have none : full (update t.1.2 x (t.1.2 x ++ a)) m x = update t.1.2 x (t.1.2 x ++ a) x := by
    have := mine_shape (t := (((t.1.1.1, _), t.1.2), t.2)) h x
    rw [waiting_lookup, if_pos rfl, List.map_eq_nil_iff] at this
    rw [full, this, List.append_nil]
  simp only [under, server, mean_map, mean_lawWith_map, label, List.getLast?_nil, Option.elim, lawWith_call, built, none]
  exact ro_laid _ (.inl (forced_congr none)) _

theorem step_put (x c) (t : State X Salt C Y D) (i : Inv pos t) : ∃ e, e + mean (sim pos ρ μ (.put (x, c)) t) (fun r => owed r.2) ≤ owed t ∧
    ∀ F, (∀ r, F r ≤ 1) → mean (fill t) (fun s => mean (srv pos ρ μ (.put (x, c)) s) F) ≤
      mean (sim pos ρ μ (.put (x, c)) t) (fun r => mean (fill r.2) fun s => F (r.1, s)) + e := by
  let n := size t x
  let rec' (s : Salt) : Point X Salt C ⊕ X := .inl (.inl (s, x, n, c))
  let e₁ := mean (unif Salt) fun s => ind (t.2 (rec' s) ≠ none)
  let e₂ := mean (unif Salt) fun s => ind (waiting t.1.1.2 x ≠ [] ∧ t.2 (.inl (.inr (s, x, n - 1))) ≠ none)
  refine ⟨e₁ + e₂, ?_, fun F one => ?_⟩
  · rw [sim_put, add_comm, ← mean_add_const]
    refine mean_le _ fun r m => ?_
    rw [← mean_add_const]
    refine mean_le _ fun d _ => ?_
    obtain ⟨off, -, -⟩ := mem_label pos ρ μ m
    let cls (z : Point X Salt C) := t.2 (.inl z) ≠ none ∧ name (C := C) (.inl z) = x ∧ rank (C := C) (.inl z) = n
    have sum : e₁ + e₂ ≤ (∑' z, ind (cls z)) / Fintype.card Salt := by
      simp only [e₁, e₂, mean_unif, ← ENNReal.add_div]
      refine ENNReal.div_le_div_right (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
        (f := Sum.map (fun s => (s, x, n, c)) fun s => (s, x, n - 1)) (Sum.map_injective.2 ⟨fun _ _ h => congrArg (·.1) h, fun _ _ h => congrArg (·.1) h⟩)
        fun z => ind (cls z))) _
      rw [tsum_fintype, Fintype.sum_sum_type]
      refine add_le_add (Finset.sum_le_sum fun s _ => ind_mono fun h => ⟨h, rfl, rfl⟩) (Finset.sum_le_sum fun s _ => ind_mono fun h => ⟨h.2, rfl, ?_⟩)
      exact Nat.sub_add_cancel (le_add_left (List.length_pos_iff.2 h.1))
    refine (add_le_add_right sum _).trans ?_
    rw [owed, owed, ← ENNReal.add_div, ← ENNReal.tsum_add]
    refine ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun z => ?_) _
    simp only [size, waiting_put, List.length_append]
    by_cases q : name (.inl z) = x
    · by_cases w : rank (.inl z) = n
      · rw [ind_neg (p := _ ∧ _) fun h => by have := h.2; simp only [q, if_true, List.length_singleton, w, n, size] at this; omega, zero_add]
        exact ind_mono fun h => ⟨h.1, by rw [q, w]⟩
      · rw [ind_neg (p := cls z) fun h => w h.2.2, add_zero]
        refine ind_mono fun h => ⟨off _ (.inr (.inl ?_)) ▸ h.1, by have := h.2; omega⟩
        have := h.2; simp only [q, if_true, List.length_singleton] at this; omega
    · rw [ind_neg (p := cls z) fun h => q h.2.1, add_zero]
      exact ind_mono fun h => ⟨off _ (.inl q) ▸ h.1, by have := h.2; omega⟩
  let B (m : List (Salt × X × C × Y × D)) := ∃ r ∈ (full t.1.2 m x)[n - 1]?, waiting t.1.1.2 x ≠ [] ∧ t.2 (.inl (.inr (r.1, x, n - 1))) ≠ none
  have rare : mean (salted t.1.1.2) (fun m => ind (B m)) ≤ e₂ := by
    by_cases w : waiting t.1.1.2 x = []
    · exact (mean_le _ fun _ _ => (ind_neg fun ⟨_, _, h, _⟩ => h w).le).trans zero_le
    · exact le_trans (by exact le_rfl) <| mean_salt t x (n - 1) (by have := List.length_pos_iff.2 w; simp only [n, size]; omega) _
  rw [sim_put]
  simp only [fill, mean_map, mean_snoc]
  rw [← add_assoc, funext fun r => mean_comm ρ (salted t.1.1.2) _, mean_comm, ← mean_add_const]
  refine (mean_le_add_bad _ (fun _ => mean_le_one _ one) fun m h b => ?_).trans (add_le_add_right rare _)
  set f := full t.1.2 m
  have len : (f x).length = n := full_length h x
  have snoc (s y d) : full t.1.2 (m ++ [(s, x, c, y, d)]) = update f x (f x ++ [(s, c, y, d)]) := funext fun x' => by
    by_cases q : x' = x
    · simp [f, full, mine, q]
    · simp [f, full, mine, update_of_ne q, Ne.symm q]
  have core (y) (T₁ T₂ : Table X Salt C Y D) (a : ∀ s, T₂ (rec' s) = t.2 (rec' s))
      (H : ∀ s d, laid (update f x (f x ++ [(s, c, y, d)])) T₁ = put T₂ (rec' s) d) :
      mean (unif Salt) (fun s => mean (ro (laws pos ρ μ) (rec' s) T₂) fun r =>
        F ((y, r.1), update (fun x => strip (f x)) x (strip (f x) ++ [(s, c)]), r.2)) ≤
      mean ρ (fun d => mean (unif Salt) fun s => F ((y, d), built (full t.1.2 (m ++ [(s, x, c, y, d)])) T₁)) + e₁ := by
    rw [mean_comm]
    refine mean_le_add_bad _ (fun _ => mean_le_one _ fun _ => one _) fun s _ w => ?_
    rw [ro_put _ ((a s).trans (not_not.1 w)), mean_map]
    refine mean_mono _ fun d _ => le_of_eq (congrArg (fun s => F ((y, d), s)) ?_)
    rw [snoc, built, H]
    refine Prod.ext (funext fun x' => ?_) rfl
    by_cases q : x' = x
    · simp [q, strip]
    · simp [update_of_ne q]
  have free (s) (T : Table X Salt C Y D) : laid f T (rec' s) = T (rec' s) := laid_free T len.le
  simp only [under, server, mean_map, mean_lawWith_seq, mean_lawWith_sample, lawWith_call, mean_lawWith_pure]
  erw [show (strip (f x)).length = n from (List.length_map _).trans len]
  have H s y d T := len ▸ laid_snoc f T x s c y d
  by_cases k : x ∈ t.1.1.1
  · have fx : f x = t.1.2 x := by
      have := mine_shape h x
      rw [i.known x k, List.map_eq_nil_iff] at this
      rw [show f x = _ ++ _ from rfl, this, List.append_nil]
    rw [if_pos k, ← mean_add_const, ← fx]
    rcases label_cases (f x) x call with ⟨e, l⟩ | ⟨a, ha, l⟩ <;> rcases label_cases (f x) x (programmed t.1.2) with ⟨e', l'⟩ | ⟨a', ha', l'⟩
    · erw [l, l', lawWith_call, ro_laid _ (.inl (forced_congr fx))]
      refine mean_mono _ fun r m => core _ _ _ (fun s => (free ..).trans ((mem_read _ m).1 _ nofun)) fun s d => ?_
      refine ((H ..).2 e).trans (congrArg (put · _ _) (put_same ?_))
      exact (laid_free (f := f) _ (by simp [name, e])).trans ((mem_read _ m).2.2 (forced_none (by simp [name, ← fx, e])))
    · simp [e] at ha'
    · simp [e'] at ha
    · obtain rfl := Option.mem_unique ha ha'
      have p : (f x).length ≤ (f x).length - 1 + 1 := le_tsub_add
      erw [l, l', lawWith_call, ro_laid _ (.inl (forced_congr fx))]
      refine mean_mono _ fun r m => core _ _ _ (fun s => (free ..).trans ((mem_read _ m).1 _ nofun)) fun s d => ?_
      refine ((H ..).1 _ ⟨a, ha, rfl⟩).trans (congrArg (put · _ _) (put_same ?_))
      exact (laid_free (z := .inl (.inr _)) _ p).trans ((mem_read _ m).2.2 (forced_none (fx ▸ p)))
  rw [if_neg k, mean_lawWith_sample, ← mean_add_const]
  rcases label_cases (f x) x call with ⟨e, l⟩ | ⟨a, ha, l⟩
  · have w : waiting t.1.1.2 x = [] := List.length_eq_zero_iff.1 (by have := len; simp only [e, n, size, List.length_nil] at this; omega)
    obtain ⟨-, p, z⟩ := i.dark x k w
    erw [l, lawWith_call, ro_put _ ((laid_free _ (by simp [name, e])).trans z), mean_map]
    simp only [laws, p, Option.elim]
    exact mean_mono _ fun y _ => core _ _ _ (fun s => (put_ne (by simp [rec'])).trans (free s _)) fun s d => (H ..).2 e
  · have w : waiting t.1.1.2 x ≠ [] := fun w => by
      have := len; simp only [n, size, w, (i.dark x k w).1, List.length_nil, add_zero, List.length_eq_zero_iff] at this
      simp [this] at ha
    have z : t.2 (.inl (.inr (a.1, x, (f x).length - 1))) = none :=
      by_contra fun z => b ⟨a, by rw [← len, ← List.getLast?_eq_getElem?]; exact ha, w, len ▸ z⟩
    erw [l, lawWith_call, ro_put _ ((laid_free (z := .inl (.inr _)) _ le_tsub_add).trans z), mean_map]
    exact mean_mono _ fun y _ => core _ _ _ (fun s => (put_ne (by simp [rec'])).trans (free s _)) fun s d => (H ..).1 _ ⟨a, ha, rfl⟩

theorem follows : Follows (srv pos ρ μ) (sim (Salt := Salt) (C := C) pos ρ μ) fill (Inv pos) (fun _ => False) (fun _ => False) owed
    (· matches .hash _) (Fintype.card Salt : ℝ≥0∞)⁻¹ := by
  refine ⟨inv_step pos ρ μ, fun _ _ _ => False.elim, fun _ _ => False.elim, fun c t i _ => ?_⟩
  simp only [worth, if_false]
  rcases c with z | ⟨x, c⟩ | x
  · obtain ⟨e, a, b⟩ := step_hash pos ρ μ z t i
    exact ⟨e, by simpa using a, fun F one _ => b F one⟩
  · obtain ⟨e, a, b⟩ := step_put pos ρ μ x c t i
    exact ⟨e, le_add_right a, fun F one _ => b F one⟩
  · exact ⟨0, by simpa using (step_lookup pos ρ μ x t).1, fun F _ _ => le_add_right ((step_lookup pos ρ μ x t).2 F).le⟩
theorem one_side {A : Player X Salt C Y D} {q} (h : Law.Calls (· matches .hash _) A q) :
    real pos ρ μ A ≤ ideal pos ρ μ A + q / Fintype.card Salt := by
  have := (follows pos ρ μ).run (F := fun r => ind r.1) (fun _ => ind_le_one _) (fun _ => False.elim) h
    (t := ((({x | pos x ≠ none}, []), fun _ => []), fun _ => none)) ⟨nofun, fun x k _ => ⟨rfl, not_not.1 k, rfl⟩, fun _ _ => rfl⟩
  simp only [worth, if_false, mean_const] at this
  have r : real pos ρ μ A = (mean (lawWith (srv pos ρ μ) A (fun _ => [], fun _ => none)) fun r => ind r.1).toReal :=
    (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))))
  have i : ideal pos ρ μ A = (mean (lawWith (sim pos ρ μ) A ((({x | pos x ≠ none}, []), fun _ => []), fun _ => none))
      fun r => ind r.1).toReal := by
    rw [ideal, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    exact (Env.pr_eq_mean ..).trans (congrArg _ ((mean_pure ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))))
  have e : built (full (fun _ => []) []) (fun _ => none) = ((fun _ => [], fun _ => none) : _ × Table X Salt C Y D) :=
    Prod.ext rfl (funext fun z => laid_free (f := fun _ => []) (fun _ => none) (Nat.zero_le _))
  simp only [fill, salted, mean_map, mean_pure, e, owed, ne_eq, not_true_eq_false, false_and, ind_neg not_false, tsum_zero,
    ENNReal.zero_div, zero_add] at this
  rw [r, i]
  exact (toReal_le_add (mean_ind_ne_top _ _) (ENNReal.mul_ne_top (by simp) (by simp)) this).trans_eq (by simp [div_eq_mul_inv])
theorem simulated_proof : Simulated := by
  intro X Salt C Y D _ _ pos ρ μ A q h
  have a := one_side pos ρ μ h
  have b := one_side pos ρ μ (A := (Not <$> A : Prog ..)) (Law.calls_map.2 h)
  have r : real pos ρ μ (Not <$> A : Prog ..) = 1 - real pos ρ μ A := by
    simp only [real, ← Env.pr_not, serve_map, Functor.map_map]
  have i : ideal pos ρ μ (Not <$> A : Prog ..) = 1 - ideal pos ρ μ A := by
    simp only [ideal, ← Env.pr_not, serve_map, Functor.map_map]
  rw [abs_sub_le_iff]; constructor <;> linarith

/-! ## The simulator hears the same under both bits -/
omit [Fintype Salt] [Nonempty Salt] in
theorem same_leaks (A : Chooser X Salt C Y D) (K B : Set X) (L L' : List (X × C × Y × D))
    (e : ∀ x ∉ B, L.filter (·.1 = x) = L'.filter (·.1 = x)) :
    Prod.fst <$> (Prod.fst <$> A.serve (picks false) (K, B)).serve leaks (K, L) =
      Prod.fst <$> (Prod.fst <$> A.serve (picks true) (K, B)).serve leaks (K, L') := by
  induction A generalizing K B L L' with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b K B L L' e)
  | ask c k ih =>
    rcases c with z | ⟨u, u'⟩ | x <;> simp only [Prog.serve, picks]
    · exact congrArg (Prog.ask _) (funext fun r => ih r K B L L' e)
    · split
      · exact ih _ K B L L' e
      rename_i h
      have told : (if u'.1 ∈ K then some u'.1 else none) = (if u.1 ∈ K then some u.1 else none) ∧ K \ {u'.1} = K \ {u.1} := by
        by_cases q : u.1 = u'.1
        · rw [q]; exact ⟨rfl, rfl⟩
        · have h := not_or.1 fun w => h ⟨q, w⟩
          rw [if_neg h.1, if_neg h.2, Set.diff_singleton_eq_self h.1, Set.diff_singleton_eq_self h.2]; exact ⟨rfl, rfl⟩
      have go (b : Bool) (L) : Prod.fst <$> (Prod.fst <$> (((fun r => (some r, K \ {u.1}, if u = u' then B else B ∪ {u.1, u'.1})) <$>
          call (Call.put (if b then u' else u))).bind fun r => (k r.1).serve (picks b) r.2)).serve leaks (K, L) =
          Prog.ask (Leak.put (if (if b then u' else u).1 ∈ K then some (if b then u' else u).1 else none)) fun r : Y × D => Prod.fst <$>
            (Prod.fst <$> (k (some r)).serve (picks b) (K \ {u.1}, if u = u' then B else B ∪ {u.1, u'.1})).serve leaks
              (K \ {(if b then u' else u).1}, L ++ [((if b then u' else u).1, (if b then u' else u).2, r)]) := rfl
      refine (go false L).trans (.trans ?_ (go true L').symm)
      rw [if_neg Bool.false_ne_true, if_pos rfl, told.1, told.2]
      refine congrArg (Prog.ask _) (funext fun r => ih _ _ _ _ _ fun x n => ?_)
      split_ifs at n with q
      · rw [← q, List.filter_append, List.filter_append, e x n]
      · simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at n
        simp [e x n.1, Ne.symm n.2.1, Ne.symm n.2.2]
    · split
      · exact ih _ K B L L' e
      rename_i h
      have go (b : Bool) (L) : Prod.fst <$> (Prod.fst <$> (((fun r => (some r, insert x K, B)) <$>
          call (Call.lookup x)).bind fun r => (k r.1).serve (picks b) r.2)).serve leaks (K, L) =
          Prog.ask (Leak.lookup x ((L.filter (·.1 = x)).map (·.2))) fun r => Prod.fst <$>
            (Prod.fst <$> (k (some r)).serve (picks b) (insert x K, B)).serve leaks (insert x K, L.filter (·.1 ≠ x)) := rfl
      refine (go false L).trans (.trans ?_ (go true L').symm)
      rw [e x h]
      exact congrArg (Prog.ask _) (funext fun r => ih _ _ _ _ _ fun x' n => by rw [List.filter_comm, e x' n, List.filter_comm])
omit [Fintype Salt] [Nonempty Salt] in
theorem picks_calls (b) {A : Chooser X Salt C Y D} {q} (h : Law.Calls (· matches .hash _) A q) (t) :
    Law.Calls (· matches .hash _) (A.serve (picks b) t) q := by
  induction A generalizing q t with
  | ret a => trivial
  | draw d k ih => exact fun x m => ih x (h x m) t
  | ask c k ih =>
    rcases c with z | ⟨u, u'⟩ | x <;> simp only [Prog.serve, picks]
    · exact ⟨h.1, fun r => ih r (h.2 r) t⟩
    all_goals split; exacts [ih _ (h.2 _) _, ⟨Nat.zero_le _, fun r => ih _ (h.2 _) _⟩]
theorem privacy_proof : Privacy := by
  refine ⟨fun X Salt C Y D _ _ pos ρ μ A q h => ?_, fun q => by simp; ring⟩
  have s (b) := abs_sub_le_iff.1 (simulated_proof X Salt C Y D pos ρ μ _ q ((Law.calls_map (f := Prod.fst)).2 (picks_calls b h ({x | pos x ≠ none}, ∅))))
  have e : ideal pos ρ μ (Prod.fst <$> A.serve (picks false) ({x | pos x ≠ none}, ∅) : Prog ..) =
      ideal pos ρ μ (Prod.fst <$> A.serve (picks true) ({x | pos x ≠ none}, ∅) : Prog ..) := by
    rw [ideal, ideal, same_leaks A _ _ [] [] fun _ _ => rfl]
  have := s false; have := s true
  rw [game, game, abs_sub_le_iff, mul_div_assoc]; constructor <;> linarith [this.1]
end Vrf.Transparency.Salted
