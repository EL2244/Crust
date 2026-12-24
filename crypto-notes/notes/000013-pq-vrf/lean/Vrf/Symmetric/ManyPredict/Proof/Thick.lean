import Vrf.Symmetric.ManyPredict.Proof.Wrap
/-! # Checks pass, or meet a keyed call, for few keys -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many.Predict
open Classical Common Qrom Function Vole Fintype
open Vrf.Core hiding Played
open Ideal.Predict (No nans Meets some_le)
open scoped ENNReal
variable {Z G K A Pk α ι : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m T j n r μ f : ℕ} {Seen : Pk → Type}
  {see : Option (Sec M m × A) → (p : Pk) → Seen p}

def Thin (T : ℕ) (P : Equiv.Perm M.X) (t : ι → M.Key → M.X) : Prop := ∀ h i, {k | ∃ k', P (h + M.inn k) = t i k'}.ncard ≤ T
theorem thin_le [Fintype ι] (inj : Injective M.inn) (t : ι → M.Key → M.X) : mean (unif (Equiv.Perm M.X)) (fun P => ind (¬ Thin T P t)) ≤
    card M.X * card ι * card M.Key ^ (2 * (T + 1)) * ((card M.X).descFactorial (T + 1) : ℝ≥0∞)⁻¹ := by
  refine (mean_ind_mono _ (E' := fun P => ∃ x : (M.X × ι) × (Fin (T + 1) → M.Key) × (Fin (T + 1) → M.Key), Injective x.2.1 ∧
    (fun i => P (x.1.1 + M.inn (x.2.1 i))) = fun i => t x.1.2 (x.2.2 i)) fun P _ h => ?_).trans ((some_le _ _ fun x => ?_).trans_eq
      (b := card ((M.X × ι) × (Fin (T + 1) → M.Key) × (Fin (T + 1) → M.Key)) * ((card M.X).descFactorial (T + 1) : ℝ≥0∞)⁻¹)
      (by simp [two_mul, pow_add]))
  · simp only [Thin, not_forall, not_le] at h
    obtain ⟨a, y, h⟩ := h
    obtain ⟨e⟩ : Nonempty (Fin (T + 1) ↪ {k | ∃ k', P (a + M.inn k) = t y k'}) := Function.Embedding.nonempty_of_card_le (by
      rw [card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact h)
    exact ⟨((a, y), fun i => e i, fun i => (e i).2.choose), Subtype.val_injective.comp e.injective, funext fun i => (e i).2.choose_spec⟩
  · by_cases i : Injective x.2.1
    · refine (mean_ind_mono _ fun P _ h => h.2).trans ((Select.perm_at (fun a b h => i (inj (add_left_cancel h))) _).trans ?_)
      rw [card_fin]; exact mul_le_of_le_one_left' (ind_le_one _)
    · simp [i]
theorem keys_le {S : Set M.Key} {c : ℕ} (h : S.ncard ≤ c) : mean (unif M.Key) (fun k => ind (k ∈ S)) ≤ c / card M.Key :=
  mean_unif_set S c (by rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]; exact_mod_cast h)
/-- An event on the keys of two owners. -/
theorem cross {i o : Fin m} (E : M.Key → M.Key → Prop) (F : M.Key → Prop) {c : ℕ} (h : ∀ a, {b | E a b}.ncard ≤ if F a then c else 0) :
    mean (unif (Sec M m)) (fun k => ind (o ≠ i ∧ E (k i) (k o))) ≤ mean (unif (Sec M m)) fun k => ind (F (k i)) * (c / card M.Key) := by
  by_cases u : o = i
  · exact mean_le _ fun _ _ => (ind_neg fun x => x.1 u).trans_le zero_le
  rw [Modes.unif_update o]
  refine mean_mono _ fun k _ => ?_
  simp only [update_self, update_of_ne (Ne.symm u)]
  refine (mean_ind_mono _ fun _ _ x => x.2).trans ((keys_le (h (k i))).trans ?_)
  by_cases w : F (k i) <;> simp [w, ind]
theorem coset_count (ap : M.Apart) {pk : Pks M m} (c) {l : Cache M m} (nd : (l.map (·.1)).Nodup) (n1 : ¬ Has (Crowd M (μ + 1)) (points pk c l))
    (n5 : ¬ Seeds pk r) (a) : ((calls c l).filter fun x => @decide (∃ k, x.2 + M.inn k = a) (propDecidable _)).length ≤ r * μ := by
  simp only [Seeds, Pile, not_exists, not_lt] at n5
  by_contra c'
  have nf := (names_nodup c nd).sublist ((List.filter_sublist (p := fun x => @decide (∃ k, x.2 + M.inn k = a) (propDecidable _))).map _)
  refine (spread nf.of_map (fun x => x.1.at pk) (r := r) (fun z s hs => ?_) (not_le.1 c')).elim fun u ⟨hu, inj⟩ =>
    n1 ⟨fun i => ((u i).1.at pk, (u i).2), fun i => List.mem_map_of_mem (List.mem_filter.1 (hu i)).1, inj, a,
      fun i => by simpa using (List.mem_filter.1 (hu i)).2⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · exact r.zero_le
  exact (Finset.card_le_card_of_injOn (·.1.own) (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (same_at ap ((hs x hx).2.trans (hs _ h₀).2.symm)).1⟩) fun x hx x' hx' o => List.inj_on_of_nodup_map nf (hs x hx).1 (hs x' hx').1
      ((same_at ap ((hs x hx).2.trans (hs x' hx').2.symm)).2 o)).trans (n5 (pk x₀.1.own).1)
theorem sum_count {β : Type} (l : List β) (P : β → Prop) (c : ℝ≥0∞) :
    (l.map fun x => ind (P x) * c).sum = (l.filter fun x => @decide (P x) (propDecidable _)).length * c := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases u : P a <;> simp [u, ih, ind_pos, ind_neg, add_mul, add_comm]
def aims (t : Fin m → M.Key → M.X) : M.X ⊕ Fin m → M.Key → M.X := Sum.elim (fun y k => y - M.out k) t
variable [Fintype A] [Nonempty A] {ν : (z : Z) → PMF (V z)}
theorem spoilt (ok : M.Ok ν) (ap : M.Apart) (e : M.R ≃ M.X) {η : ℝ} (h₁ : ∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ η)
    (h₂ : M.checkShare m n T j r μ f ≤ η) {P : Unit → Equiv.Perm M.X} (g) (pk : Pks M m) {l : Cache M m} (len : l.length ≤ n) (nd : (l.map (·.1)).Nodup) :
    let y := seen g fun i => (pk i).1; let t i := val g (M.target (pk i))
    (probes see).Spoilt (unif _) η P (widen (firsts e y (fun i => e (pk i).2) ++ l.map logged)) →
    ¬ Thin T (P ()) (aims t) ∨ (∃ h, j < l.countP (Meets (M := pool M m) (P ()) h ·)) ∨ Seeds pk r ∨ Has (Crowd M (μ + 1)) (points pk y.1 l) ∨
      ∃ i, Fat M f (t i) := by
  intro y t h
  by_contra no
  simp only [not_or, not_not, not_exists, not_lt, Fat] at no
  obtain ⟨thin, few, n5, n1, fat⟩ := no
  obtain ⟨l', x, pre, um, big⟩ := h
  refine absurd big (not_lt.2 ?_)
  rcases x with p | ⟨i, h, v⟩
  · refine le_trans (le_of_eq ?_) (h₁ p)
    simp [Keyed.Probes.at, probes]
  let b (k : M.Key) := P () (h + M.inn k)
  let hits := l.filter (Meets (M := pool M m) (P ()) h ·)
  have one (a) : mean (unif (Sec M m)) (fun k => ind (∃ k', b (k i) = aims t a k')) ≤ T / card M.Key :=
    (mean_coord i fun k => ind (∃ k', b k = aims t a k')).le.trans (keys_le (thin h a))
  have two (a o) {c : ℕ} (fib : ∀ x, {k | aims t a k = x}.ncard ≤ c) :
      mean (unif (Sec M m)) (fun k => ind (o ≠ i ∧ b (k i) = aims t a (k o))) ≤ T / card M.Key * (c / card M.Key) :=
    (cross (fun k k' => b k = aims t a k') (fun k => ∃ k', b k = aims t a k') fun k => by
      split
      · simpa only [eq_comm] using fib (b k)
      · next u => exact ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun k' w => u ⟨k', w⟩)).le).trans
      ((mean_mul_const ..).le.trans (mul_le_mul_left (one a) _))
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (by unfold Mode.checkShare; positivity) ((mean_ind _ _).ge.trans ((mean_ind_mono _ (E' := fun s =>
    ((((∃ k', b (s.1 i) = aims t (.inl v) k') ∨ ∃ k', b (s.1 i) = aims t (.inr i) k') ∨ ∃ a ∈ hits, ∃ k', b (s.1 i) = aims t (.inl a.2.2) k') ∨
      ∃ x ∈ calls y.1 l, x.1.own ≠ i ∧ x.2 + M.inn (s.1 x.1.own) = h + M.inn (s.1 i)) ∨
      (∃ o ∈ List.finRange m, o ≠ i ∧ b (s.1 i) = aims t (.inr o) (s.1 o)) ∨ ∃ a ∈ l, a.1.1 ≠ i ∧ b (s.1 i) = aims t (.inl a.2.2) (s.1 a.1.1))
      fun s _ w => ?_).trans ?_))) h₂
  · rcases w with w | ⟨-, q, hq, w⟩
    · simp only [Keyed.Probes.at, Option.bind_some, if_neg um] at w
      exact .inl (.inl (.inl (.inl ⟨s.1 i, by simpa [probes, Keyed.entry, aims, b, eq_sub_iff_add_eq] using w⟩)))
    obtain ⟨q', m', rfl⟩ := List.mem_map.1 (pre.subset hq)
    rcases List.mem_append.1 m' with m' | m'
    · obtain ⟨o, rfl⟩ := List.mem_ofFn.1 m'
      rcases w with w | w
      · by_cases u : o = i
        · subst u; exact (um ⟨_, hq, funext fun s' => congrArg (· + _) (add_right_cancel (one_eq.1 w))⟩).elim
        · exact .inl (.inr ⟨(.inl o, y.1 o), List.mem_append_left _ (List.mem_ofFn.2 ⟨o, rfl⟩), u, one_eq.1 w⟩)
      have w : b (s.1 i) = t o (s.1 o) := (one_eq.1 w).symm.trans (by
        show (twist e (y.2 o) (s.1 o)).symm (e (pk o).2 - 0) = _
        rw [twist_eq e (T := y.2 o) (ok.onto g (pk o).1 _), sub_zero]; exact congrArg (fun r => y.2 o r (s.1 o)) (e.symm_apply_apply _))
      by_cases u : o = i
      · subst u; exact .inl (.inl (.inl (.inr ⟨_, w⟩)))
      · exact .inr (.inl ⟨o, List.mem_finRange _, u, w⟩)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m'
      rcases w with w | w
      · by_cases u : a.1.1 = i
        · subst u; exact (um ⟨_, hq, funext fun s' => congrArg (· + _) (add_right_cancel (one_eq.1 w))⟩).elim
        · exact .inl (.inr ⟨(.inr a.1, a.2.1), List.mem_append_right _ (List.mem_map_of_mem ha), u, one_eq.1 w⟩)
      have w : b (s.1 i) = a.2.2 - M.out (s.1 a.1.1) := (one_eq.1 w).symm
      by_cases u : a.1.1 = i
      · exact .inl (.inl (.inr ⟨a, List.mem_filter.2 ⟨ha, decide_eq_true ⟨s.1 i, by rw [← u] at w ⊢; exact eq_sub_iff_add_eq.1 w⟩⟩, _, w⟩))
      · exact .inr (.inr ⟨a, ha, u, w⟩)
  rw [mean_unif_prod]
  simp only [mean_const]
  have b₃ := (mean_mono _ fun s _ => Modes.ind_list hits _).trans ((Modes.mean_list _ _ fun a (k : Sec M m) => ind (∃ k', b (k i) = aims t (.inl a.2.2) k')).trans_le
    ((Modes.list_le _ fun a _ => one _).trans (mul_le_mul_left (Nat.cast_le.2 ((List.countP_eq_length_filter ..).ge.trans (few h))) _)))
  have b₄ : mean (unif (Sec M m)) (fun k => ind (∃ x ∈ calls y.1 l, x.1.own ≠ i ∧ x.2 + M.inn (k x.1.own) = h + M.inn (k i))) ≤ (r * μ : ℕ) * ((1 : ℕ) / card M.Key) := by
    refine (mean_mono _ fun s _ => Modes.ind_list _ _).trans ((Modes.mean_list _ _ fun (x : Name M m × M.X) (k : Sec M m) =>
      ind (x.1.own ≠ i ∧ x.2 + M.inn (k x.1.own) = h + M.inn (k i))).trans_le ((List.sum_le_sum fun x _ => cross (c := 1)
        (fun a a' => x.2 + M.inn a' = h + M.inn a) (fun a => ∃ k, x.2 + M.inn k = h + M.inn a) fun a => ?_).trans ?_))
    · split
      · exact (Set.ncard_le_one (Set.toFinite _)).2 fun _ u _ u' => ok.inn (add_left_cancel (u.trans u'.symm))
      · next u => exact ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun k' w => u ⟨k', w⟩)).le
    rw [← Modes.mean_list _ _ fun (x : Name M m × M.X) (k : Sec M m) => ind (∃ k', x.2 + M.inn k' = h + M.inn (k i)) * ((1 : ℕ) / card M.Key)]
    exact mean_le _ fun k _ => (sum_count ..).trans_le (mul_le_mul_left (Nat.cast_le.2 (coset_count ap _ nd n1 n5 _)) _)
  have b₅ := (mean_mono _ fun s _ => Modes.ind_list (List.finRange m) _).trans ((Modes.mean_list _ _ fun o (k : Sec M m) =>
    ind (o ≠ i ∧ b (k i) = aims t (.inr o) (k o))).trans_le (Modes.list_le _ fun o _ => two (.inr o) o (fat o)))
  have b₆ := (mean_mono _ fun s _ => Modes.ind_list l _).trans ((Modes.mean_list _ _ fun a (k : Sec M m) =>
    ind (a.1.1 ≠ i ∧ b (k i) = aims t (.inl a.2.2) (k a.1.1))).trans_le ((Modes.list_le _ fun a _ => two (.inl a.2.2) a.1.1 (c := Nat.card M.out.ker) fun x =>
      le_trans (le_of_eq (congrArg _ (Set.ext fun k => ⟨fun u => show _ = _ by rw [← show _ = x from u]; simp [aims],
        fun u => show _ - _ = _ by rw [show M.out k = _ from u]; abel⟩))) ((fibre (a.2.2 - x)).trans (by split <;> simp))).trans
      (mul_le_mul_left (Nat.cast_le.2 len) _)))
  refine (mean_ind_or_le ..).trans ((add_le_add ((mean_ind_or_le ..).trans (add_le_add ((mean_ind_or_le ..).trans (add_le_add ((mean_ind_or_le ..).trans
    (add_le_add (one _) (one _))) b₃)) b₄)) ((mean_ind_or_le ..).trans (add_le_add b₅ b₆))).trans (le_of_eq ?_))
  have N : (0 : ℝ) < card M.Key := by exact_mod_cast card_pos
  simp (disch := positivity) only [Mode.checkShare, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, List.length_finRange]
  simp only [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul, Nat.cast_one]; ring
theorem bad_widen {Q ε} {s : Sec M m × A} {l} (h : Keyed.Bad (unif _) Q ε s (widen l)) : Keyed.Bad (unif _) Q ε s.1 l := by
  have e {β : Type} (f : Sec M m → β) : (unif (Sec M m × A)).map (fun s => f s.1) = (unif (Sec M m)).map f :=
    ext_mean fun φ => by simp only [mean_map, mean_unif_prod, mean_const]
  have e1 (r : (c : Keyed.Req (One M) (Sec M m)) × One M c.key) := e fun k => (⟨r.1.key, r.1.z k⟩ : Sigma (One M))
  have e2 (r : (c : Keyed.Req (One M) (Sec M m)) × One M c.key) := e fun k => (⟨r.1.key, (r.1.turn k).symm (r.2 - r.1.lam k)⟩ : Sigma (One M))
  simpa only [Keyed.Bad, Keyed.loadIn, Keyed.loadOut, widen, wide, List.map_map, List.length_map, comp_def, e1, e2] using h
end Vrf.Symmetric.Ideal.Many.Predict
