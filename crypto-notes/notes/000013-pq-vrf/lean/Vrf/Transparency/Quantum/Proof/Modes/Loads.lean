import Vrf.Symmetric.Ideal.Proof.Gap
import Vrf.Math.UnifHom
/-! # Keyed calls of many users at hashed points: loads and rare events -/
noncomputable section
namespace Vrf.Transparency.Post.Seal
open Classical Common Vrf.Core Vrf.Qrom Fintype Function
open Vrf.Symmetric.Ideal (sum_le_count)
open scoped ENNReal
attribute [-instance] AddMonoidHom.decidableMemRange
set_option linter.unusedSectionVars false
variable {F K Us Pl : Type} [AddCommGroup F] [Fintype F] [AddCommGroup K] [Fintype K] [Fintype Us] {r : ℕ}

theorem range_pos (A : K →+ F) : (0 : ℝ) < Nat.card A.range := by exact_mod_cast Nat.card_pos
theorem share (A : K →+ F) (u : Us) (c : F) :
    (mean (unif (Us → K)) fun k => ind (A (k u) = c)).toReal ≤ if c ∈ A.range then 1 / (Nat.card A.range : ℝ) else 0 := by
  rw [Modes.unif_update u]
  simp only [update_self, mean_const]
  split <;> rename_i h
  · have := congrArg (· ⟨c, h⟩) (Math.unif_map_hom A.rangeRestrict A.rangeRestrict_surjective)
    simp only [Modes.map_eq_mean, Subtype.ext_iff, AddMonoidHom.coe_rangeRestrict, unif_apply] at this
    rw [this]; simp
  · rw [mean_congr _ (g' := fun _ => 0) fun k _ => ind_neg fun e => h ⟨k, e⟩]; simp
theorem coset_le (A : K →+ F) (c : F) : mean (unif F) (fun y => ind (c - y ∈ A.range)) ≤ Nat.card A.range / card F :=
  mean_unif_set {y | c - y ∈ A.range} _ (by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ← Nat.card_coe_set_eq]
    exact_mod_cast Nat.card_le_card_of_injective (β := A.range) (fun y : {y | c - y ∈ A.range} => ⟨c - y.1, y.2⟩) fun a b e =>
      Subtype.ext (sub_right_injective (congrArg Subtype.val e)))
/-- No two in one coset. -/
def Apart (A : K →+ F) (l : List F) : Prop := l.Pairwise fun a b => a - b ∉ A.range
theorem apart_le (A : K →+ F) (r : ℕ) (l : List F) : mean (unif (Fin r → F)) (fun y => ind (¬ Apart A (l ++ List.ofFn y))) ≤
    ind (¬ Apart A l) + (r * (l.length + r) : ℕ) * (Nat.card A.range / card F : ℝ≥0∞) := by
  induction r generalizing l with
  | zero => simp
  | succ r ih =>
    rw [Modes.mean_cons]
    refine (mean_mono _ fun a _ => le_of_eq_of_le (by simp [List.ofFn_cons]) (ih (l ++ [a]))).trans ?_
    simp only [mean_add_const, List.length_append, List.length_singleton]
    refine (add_le_add_left ((mean_mono _ fun y _ => (ind_mono (p' := ¬ Apart A l ∨ ∃ e ∈ l, e - y ∈ A.range) ?_).trans
      ((ind_or_le _ _).trans (add_le_add_right (Modes.ind_list _ _) _))).trans (le_of_eq (mean_add _ _ _))) _).trans ?_
    · intro u; by_contra no
      simp only [not_or, not_not, not_exists, not_and] at no
      exact u (List.pairwise_append.2 ⟨no.1, by simp, by simpa using no.2⟩)
    · rw [mean_const, Modes.mean_list _ _ fun (e : F) y => ind (e - y ∈ A.range), add_assoc]
      refine add_le_add_right ((add_le_add_left (Modes.list_le _ fun e _ => coset_le A e) _).trans ?_) _
      rw [← add_mul, ← Nat.cast_add]
      gcongr; nlinarith
theorem apart_count {A : K →+ F} {l : List F} (h : Apart A l) (a : F) : (l.filter (· - a ∈ A.range)).length ≤ 1 := by
  have := h.filter (fun x => decide (x - a ∈ A.range))
  have mem : ∀ x ∈ l.filter (· - a ∈ A.range), x - a ∈ A.range := fun x h => by simpa using (List.mem_filter.1 h).2
  generalize l.filter _ = l at this mem
  rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
  iterate 2 simp
  refine absurd ?_ ((List.pairwise_cons.1 this).1 v (by simp))
  simpa using A.range.sub_mem (mem u (by simp)) (mem v (by simp))
theorem some_le {T : F → Prop} {δ : ℝ≥0∞} (h : mean (unif F) (fun y => ind (T y)) ≤ δ) :
    mean (unif (Fin r → F)) (fun y => ind (∃ i, T (y i))) ≤ r * δ := by
  refine (mean_mono _ fun y _ => (ind_mono (p' := ∃ i ∈ Finset.univ, T (y i)) (by simp)).trans (ind_exists_mem_le _ _)).trans ?_
  rw [mean_sum]
  refine (Finset.sum_le_card_nsmul _ _ δ fun i _ => ?_).trans (by simp)
  rw [Modes.unif_update i]
  simpa only [update_self, mean_const] using h
theorem some_le' {T : Fin r → F → Prop} {δ : ℝ≥0∞} (h : ∀ j, mean (unif F) (fun y => ind (T j y)) ≤ δ) :
    mean (unif (Fin r → F)) (fun y => ind (∃ i j, T j (y i))) ≤ r ^ 2 * δ := by
  rw [sq, mul_assoc]
  refine some_le (T := fun y => ∃ j, T j y) ?_
  refine (mean_mono _ fun y _ => (ind_mono (p' := ∃ i ∈ Finset.univ, T i y) (by simp)).trans (ind_exists_mem_le _ _)).trans ?_
  rw [mean_sum]
  exact (Finset.sum_le_card_nsmul _ _ δ fun i _ => h i).trans (by simp)

/-- A user, a place, its points and its values. -/
abbrev Entry (F Us Pl : Type) (r : ℕ) := Us × Pl × (Fin r → F) × (Fin r → F)
abbrev One (F : Type) : Unit → Type := fun _ => F
variable (A B : K →+ F)
def logged (x : Us × F × F × F) : (c : Keyed.Req (One F) (Us → K)) × One F c.key :=
  ⟨⟨(), fun k => x.2.1 + A (k x.1), fun k => B (k x.1) - x.2.2.1, fun _ => .refl _⟩, x.2.2.2⟩
def spread (y : F) (s : List (Entry F Us Pl r)) : List (Us × F × F × F) :=
  s.flatMap fun e => List.ofFn fun i => (e.1, e.2.2.1 i, y, e.2.2.2 i)
def outs (s : List (Entry F Us Pl r)) : List F := s.flatMap fun e => List.ofFn e.2.2.2
/-- `t` entries at distinct places whose points lie in `S`. -/
def Has {t : ℕ} (S : Set (Fin t → Fin r → F)) (s : List (Entry F Us Pl r)) : Prop :=
  ∃ e : Fin t → Entry F Us Pl r, (∀ i, e i ∈ s) ∧ Injective (fun i => (e i).2.1) ∧ (fun i => (e i).2.2.1) ∈ S
def Crowd (t : ℕ) : Set (Fin t → Fin r → F) := {v | ∃ a, ∀ j, ∃ i, v j i - a ∈ A.range}
def Near (a : F) (t : ℕ) : Set (Fin t → Fin r → F) := {v | ∀ j, ∃ i, v j i - a ∈ A.range}
def Twin : Set (Fin 2 → Fin r → F) := {v | ∃ i j, v 1 i = v 0 j}
def Hit (a : F) : Set (Fin 1 → Fin r → F) := {v | ∃ i, v 0 i = a}
def Inner : Set (Fin 1 → Fin r → F) := {v | ¬ Apart A (List.ofFn (v 0))}
def Touches (a : F) (e : Entry F Us Pl r) : Prop := ∃ i, e.2.2.1 i - a ∈ A.range
def Odd (n : ℕ) (s : List (Entry F Us Pl r)) : Prop := ¬ Apart B (outs s) ∨ n < s.length ∨ ¬ (s.map (·.2.1)).Nodup
variable {A B}
theorem pick {s : List (Entry F Us Pl r)} (nd : (s.map (·.2.1)).Nodup) (P : Entry F Us Pl r → Prop) {t : ℕ}
    (h : t ≤ (s.filter (P ·)).length) : ∃ e : Fin t → Entry F Us Pl r, (∀ i, e i ∈ s ∧ P (e i)) ∧ Injective fun i => (e i).2.1 := by
  have nd' : ((s.filter (P ·)).map (·.2.1)).Nodup := nd.sublist (List.filter_sublist.map _)
  refine ⟨fun i => (s.filter (P ·))[i.1]'(by omega), fun i => by
    simpa using List.mem_filter.1 (List.getElem_mem (l := s.filter (P ·)) _), fun i j ij => Fin.ext ?_⟩
  exact (nd'.getElem_inj_iff (i := i.1) (j := j.1) (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using ij)
theorem count_le {s : List (Entry F Us Pl r)} (h : ∀ e ∈ s, Apart A (List.ofFn e.2.2.1)) (y a : F) :
    ((spread y s).filter (·.2.1 - a ∈ A.range)).length ≤ (s.filter (Touches A a ·)).length := by
  induction s with
  | nil => simp [spread]
  | cons e s ih =>
    have i := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have o := apart_count (h e List.mem_cons_self) a
    have m : ((List.ofFn fun i => (e.1, e.2.2.1 i, y, e.2.2.2 i)).filter (·.2.1 - a ∈ A.range)).length =
        ((List.ofFn e.2.2.1).filter (· - a ∈ A.range)).length := by
      rw [show List.ofFn e.2.2.1 = (List.ofFn fun i => (e.1, e.2.2.1 i, y, e.2.2.2 i)).map (·.2.1) by simp [List.map_ofFn, comp_def],
        List.filter_map, List.length_map]; rfl
    simp only [spread, List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons, m] at i ⊢
    split <;> rename_i c
    · simp only [List.length_cons]; omega
    · have : (List.ofFn e.2.2.1).filter (· - a ∈ A.range) = [] := List.filter_eq_nil_iff.2 (by simpa [Touches] using c)
      rw [this]; simpa only [List.length_nil, Nat.zero_add] using i
theorem one_eq {a b : F} : (⟨(), a⟩ : Sigma (One F)) = ⟨(), b⟩ ↔ a = b := by simp
theorem load_le (A : K →+ F) (T : List (Us × F × F × F)) (v : Us × F × F × F → F) {β : Type} (f : Us × F × F × F → (Us → K) → β) (b : β) (a : F)
    (hf' : ∀ x, (∀ k, f x k = b → A (k x.1) = v x - a) ∨
      ∀ k, f x k = b → A (k x.1) = a - v x) :
    (T.map fun x => ((unif (Us → K)).map (f x) b).toReal).sum ≤ (T.filter (v · - a ∈ A.range)).length * (1 / Nat.card A.range) := by
  refine sum_le_count T (fun x => v x - a ∈ A.range) fun x => ?_
  rw [Modes.map_eq_mean]
  rcases hf' x with h | h
  · exact (ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_mono _ fun k _ => ind_mono (h k))).trans (share A x.1 _)
  · refine (ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_mono _ fun k _ => ind_mono (h k))).trans ((share A x.1 _).trans ?_)
    rw [← neg_sub, neg_mem_iff]
/-- The chance over the keys that the log is bad. -/
theorem bad_le {μ n : ℕ} {ε : ℝ} (hA : (μ : ℝ) / Nat.card A.range ≤ ε) (hB : 2 / (Nat.card B.range : ℝ) ≤ ε) (u₀ : Us) (v₀ w₀ y : F)
    (s : List (Entry F Us Pl r)) : mean (unif (Us → K)) (fun k => ind (Keyed.Bad (unif _) (r * n + 1) ε k
      (((u₀, v₀, w₀, y) :: spread y s).map (logged A B)))) ≤
      ind (Odd B n s) + ind (Has (Crowd A (μ + 1)) s) + ind (Has (Near A v₀ μ) s) + ind (Has Twin s) + ind (Has (Hit v₀) s) +
        ind (Has (Inner A) s) + (r * n + 1 : ℕ) * .ofReal ε := by
  by_cases c : Odd B n s ∨ Has (Crowd A (μ + 1)) s ∨ Has (Near A v₀ μ) s ∨ Has Twin s ∨ Has (Hit v₀) s ∨ Has (Inner A) s
  · refine (mean_ind_le_one _ _).trans (le_add_right ?_)
    rcases c with c | c | c | c | c | c <;> rw [ind_pos c] <;> simp only [add_assoc] <;>
      repeat first | exact le_self_add | exact le_rfl | refine le_add_left ?_
  refine le_add_left ?_
  simp only [not_or, Odd, not_not, not_lt] at c
  obtain ⟨⟨o1, o2, o3⟩, c1, c2, c3, c4, c5⟩ := c
  set T := (u₀, v₀, w₀, y) :: spread y s with hT
  have a0 := range_pos A
  have b0 := range_pos B
  have inner : ∀ e ∈ s, Apart A (List.ofFn e.2.2.1) := fun e he => by_contra fun n =>
    c5 ⟨fun _ => e, fun _ => he, fun _ _ _ => Subsingleton.elim .., n⟩
  have len : T.length ≤ r * n + 1 := by
    simp only [hT, spread, List.length_cons, List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul]
    nlinarith
  have inl (a : F) : (T.filter (·.2.1 - a ∈ A.range)).length ≤ μ := by
    have k := count_le (A := A) inner y a
    rw [hT, List.filter_cons]
    split <;> rename_i h
    · by_contra n
      obtain ⟨e, he, inj⟩ := pick o3 (Touches A a) (t := μ) (by simp only [List.length_cons] at n; omega)
      refine c2 ⟨e, fun i => (he i).1, inj, fun j => (he j).2.imp fun i m => ?_⟩
      simpa using A.range.sub_mem m (of_decide_eq_true h)
    · by_contra n
      obtain ⟨e, he, inj⟩ := pick o3 (Touches A a) (t := μ + 1) (by omega)
      exact c1 ⟨e, fun i => (he i).1, inj, a, fun j => (he j).2⟩
  have ins {β : Type} (f : F → β) (hf : Injective f) (b : β) : (T.map fun x => ((unif (Us → K)).map (fun k => f (x.2.1 + A (k x.1))) b).toReal).sum ≤ ε := by
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      refine (load_le A T (·.2.1) _ _ a fun x => .inr fun k e => eq_sub_of_add_eq' (hf e)).trans ?_
      rw [mul_one_div]; exact le_trans (by gcongr; exact inl a) hA
    · refine (load_le A T (·.2.1) _ _ 0 fun x => .inr fun k e => (hb ⟨_, e⟩).elim).trans ?_
      rw [mul_one_div]; exact le_trans (by gcongr; exact inl 0) hA
  have nd : (T.map (·.2.1)).Nodup := by
    have e : (spread y s).map (·.2.1) = s.flatMap fun e => List.ofFn e.2.2.1 := by simp [spread, List.map_flatMap, List.map_ofFn, comp_def]
    rw [hT, List.map_cons, e, List.nodup_cons, List.nodup_flatMap]
    refine ⟨fun m => ?_, fun e he => (inner e he).imp fun n q => n (by simp [q]), ?_⟩
    · obtain ⟨e, he, m⟩ := List.mem_flatMap.1 m
      exact c4 ⟨fun _ => e, fun _ => he, fun _ _ _ => Subsingleton.elim .., by simpa [Hit] using m⟩
    · refine (List.pairwise_map.1 o3).imp_of_mem fun {x x'} hx hx' ne => ?_
      rintro v m m'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m
      obtain ⟨j, e⟩ := List.mem_ofFn.1 m'
      refine c3 ⟨![x, x'], fun i => ?_, fun i j ij => ?_, j, i, e⟩
      · fin_cases i <;> assumption
      · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd ij ne | exact absurd ij.symm ne
  refine le_trans (mean_mono _ fun k _ => ind_mono ?_) ((Modes.clash T (·.1) (fun x k => x.2.1 + A k) (ins id injective_id)).trans (by gcongr))
  rintro (h | ⟨a, h⟩ | ⟨⟨⟨⟩, a⟩, h⟩ | h)
  · simp only [List.length_map] at h; omega
  · refine absurd h (not_lt.2 ?_)
    simpa only [Keyed.loadIn, List.map_map, comp_def, logged] using ins (Sigma.mk (β := One F) ()) (fun _ _ => one_eq.1) a
  · refine absurd h (not_lt.2 ?_)
    have := load_le B T (fun x => x.2.2.2 + x.2.2.1) (fun x k => (⟨(), x.2.2.2 - (B (k x.1) - x.2.2.1)⟩ : Sigma (One F))) ⟨(), a⟩ a
      fun x => .inl fun k e => by rw [← one_eq.1 e]; abel
    refine le_trans (by simpa only [Keyed.loadOut, List.map_map, comp_def, logged, Equiv.refl_symm, Equiv.refl_apply] using this) ?_
    have two : (T.filter fun x => x.2.2.2 + x.2.2.1 - a ∈ B.range).length ≤ 2 := by
      have := apart_count o1 (a - y)
      have e : outs s = (spread y s).map (·.2.2.2) := by simp [outs, spread, List.map_flatMap, List.map_ofFn, comp_def]
      rw [e, List.filter_map, List.length_map] at this
      rw [List.filter_congr (q := fun x => decide (x.2.2.2 + x.2.2.1 - a ∈ B.range)) fun x hx => by
        obtain ⟨e, -, m⟩ := List.mem_flatMap.1 hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m
        simp only [comp_apply, sub_sub_eq_add_sub]] at this
      rw [hT, List.filter_cons]; split <;> (try simp only [List.length_cons]) <;> omega
    rw [mul_one_div]; exact le_trans (by gcongr; exact_mod_cast two) hB
  · by_contra no
    refine h ?_
    rw [List.map_map, List.Nodup, List.pairwise_map]
    refine (List.pairwise_map.1 nd).imp_of_mem fun {x x'} hx hx' ne eq => no ⟨x', hx', x, hx, fun u => ne ?_, one_eq.1 eq⟩
    have := one_eq.1 eq
    simp only [logged, u] at this
    exact add_right_cancel this

/-! ## Densities -/
theorem crowd_mass (μ : ℕ) : mean (unif _) (fun v => ind (v ∈ Crowd (r := r) A (μ + 1))) ≤ (r ^ 2 * (Nat.card A.range / card F)) ^ μ := by
  rw [Modes.mean_cons]
  refine mean_le _ fun a _ => le_trans (mean_mono _ fun v _ => ind_mono fun ⟨c, h⟩ i => ?_)
    (Modes.all_le {y | ∃ i j, a j - y i ∈ A.range} (some_le' fun j => coset_le A (a j)) μ)
  obtain ⟨j, e⟩ := h 0
  obtain ⟨j', e'⟩ := h i.succ
  exact ⟨j', j, by simpa using A.range.sub_mem e e'⟩
theorem near_mass (a : F) (μ : ℕ) : mean (unif _) (fun v => ind (v ∈ Near (r := r) A a μ)) ≤ (r * (Nat.card A.range / card F)) ^ μ :=
  le_trans (mean_mono _ fun v _ => ind_mono fun h i => (h i).imp fun j e => by rwa [← neg_sub, neg_mem_iff])
    (Modes.all_le {y | ∃ i, a - y i ∈ A.range} (some_le (coset_le A a)) μ)
theorem point_le (a : F) : mean (unif F) (fun y => ind (y = a)) ≤ (card F : ℝ≥0∞)⁻¹ := by rw [mean_ind_eq, unif_apply]
theorem twin_mass : mean (unif _) (fun v => ind (v ∈ Twin (F := F) (r := r))) ≤ (r ^ 2 * (card F : ℝ≥0∞)⁻¹) ^ 1 := by
  rw [Modes.mean_cons]
  exact mean_le _ fun a _ => le_trans (mean_mono _ fun v _ => ind_mono fun h i => by rw [Subsingleton.elim i 0]; exact h)
    (Modes.all_le {y | ∃ i j, y i = a j} (some_le' fun j => point_le (a j)) 1)
theorem hit_mass (a : F) : mean (unif _) (fun v => ind (v ∈ Hit (r := r) a)) ≤ (r * (card F : ℝ≥0∞)⁻¹) ^ 1 :=
  le_trans (mean_mono _ fun v _ => ind_mono fun h i => by rw [Subsingleton.elim i 0]; exact h)
    (Modes.all_le {y | ∃ i, y i = a} (some_le (point_le a)) 1)
theorem inner_mass : mean (unif _) (fun v => ind (v ∈ Inner (r := r) A)) ≤ (r ^ 2 * (Nat.card A.range / card F)) ^ 1 :=
  le_trans (mean_mono _ fun v _ => ind_mono fun h i => by rw [Subsingleton.elim i 0]; exact h)
    (Modes.all_le {y | ¬ Apart A (List.ofFn y)} (by simpa [Apart, sq] using apart_le A r []) 1)
end Vrf.Transparency.Post.Seal
