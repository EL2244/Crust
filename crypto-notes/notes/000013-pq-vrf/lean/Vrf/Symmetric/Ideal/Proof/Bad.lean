import Vrf.Symmetric.Ideal.Proof.Worlds
import Vrf.Qrom.Proof.Modes.Numbers
/-! # Loads, and the events that bound them -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K α β σ Q Q' : Type} {V : Z → Type} {RG : G → Type} {R : Q → Type} {R' : Q' → Type}

theorem potential (g : (x : Q') → R' x) {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Q → Bool} {Inv : σ → Prop}
    {Ψ : ℕ → σ → ℝ≥0∞} {φ : σ → ℝ≥0∞} (hφ : ∀ n s, φ s ≤ Ψ n s) (hi : ∀ x s, Inv s → ∀ r ∈ (fixed g (host x s)).support, Inv r.2)
    (hh : ∀ x s n, Inv s → mean (fixed g (host x s)) (fun r => Ψ n r.2) ≤ Ψ (n + (c x).toNat) s)
    {p : Prog Q R α} {n} (hp : Law.Calls c p n) {s} (hs : Inv s) : mean (fixed g (p.serve host s)) (fun r => φ r.2) ≤ Ψ n s := by
  induction p generalizing s n with
  | ret a => exact (mean_pure _ _).le.trans (hφ _ _)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b hb) hs)
  | ask x k ih =>
    refine (mean_fixed g _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 _) (hi x s hs r hr)).trans ?_)
    simpa only [Nat.sub_add_cancel hp.1] using hh x s (n - (c x).toNat) hs
theorem share {Ky : Type} [Fintype Ky] [Nonempty Ky] (f : Ky → β) (a : β) {m : ℕ} (h : {k | f k = a}.ncard ≤ m) :
    ((unif Ky).map f a).toReal ≤ m / card Ky := by
  rw [Modes.map_eq_mean, mean_ind]
  exact Modes.set_le _ (by rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]; exact_mod_cast h)
theorem sum_le_count (l : List β) (P : β → Prop) {f : β → ℝ} {c : ℝ} (h : ∀ x, f x ≤ if P x then c else 0) :
    (l.map f).sum ≤ (l.filter (P ·)).length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x
    by_cases e : P x <;> simp only [e, List.map_cons, List.sum_cons, List.filter_cons, decide_true, decide_false, if_true,
      if_false, List.length_cons, Bool.false_eq_true] at this ⊢ <;> push_cast <;> linarith
/-- The list holds t entries at distinct points whose blocks lie in S. -/
def Has {X : Type} {t : ℕ} (S : Set (Fin t → X)) (l : List (Z × X)) : Prop :=
  ∃ r : Fin t → Z × X, (∀ i, r i ∈ l) ∧ Injective (fun i => (r i).1) ∧ (fun i => (r i).2) ∈ S
theorem pick {X : Type} {l : List (Z × X)} (nd : (l.map (·.1)).Nodup) (P : Z × X → Prop) {t : ℕ} (h : t ≤ (l.filter (P ·)).length) :
    ∃ r : Fin t → Z × X, (∀ i, r i ∈ l ∧ P (r i)) ∧ Injective fun i => (r i).1 := by
  have nd' : ((l.filter (P ·)).map (·.1)).Nodup := nd.sublist (List.filter_sublist.map _)
  refine ⟨fun i => (l.filter (P ·))[i.1]'(by omega), fun i => by
    simpa using List.mem_filter.1 (List.getElem_mem (l := l.filter (P ·)) _), fun i j ij => Fin.ext ?_⟩
  exact (nd'.getElem_inj_iff (i := i.1) (j := j.1) (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using ij)

variable (M : Mode V RG K) (pk : M.S × M.R)
def Crowd (t : ℕ) : Set (Fin t → M.X) := {v | ∃ a, ∀ i, ∃ k, v i + M.inn k = a}
def Twin : Set (Fin 2 → M.X) := {v | v 0 = v 1}
def points (c : M.X) (e : List (M.In × M.X × M.X)) : List (Z × M.X) :=
  (M.seedAt pk.1, c) :: e.map fun x => (M.inputAt pk x.1, x.2.1)
def Shared (e : List (M.In × M.X × M.X)) : Prop := ¬ e.Pairwise fun a b => a.2.2 - b.2.2 ∉ M.out.range
def Fat (m : ℕ) (t : M.Key → M.X) : Prop := ∃ x, m < {k | t k = x}.ncard
variable {M} {ν : (z : Z) → PMF (V z)}
theorem points_nodup (ok : M.Ok ν) (c) {e : List (M.In × M.X × M.X)} (nd : (e.map (·.1)).Nodup) :
    ((points M pk c e).map (·.1)).Nodup := by
  simp only [points, List.map_cons, List.map_map, List.nodup_cons, List.mem_map, not_exists, not_and]
  exact ⟨fun x _ => (ok.inputs pk).2 x.1, by simpa [List.map_map, comp_def] using nd.map (ok.inputs pk).1⟩
theorem fibre (x : M.X) : {k | M.out k = x}.ncard ≤ if x ∈ M.out.range then Nat.card M.out.ker else 0 := by
  split
  · rename_i h
    obtain ⟨k, rfl⟩ := h
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun a => ⟨a.1 - k, by simp [AddMonoidHom.mem_ker, show M.out a = _ from a.2]⟩)
      fun a b e => Subtype.ext (sub_left_injective (congrArg Subtype.val e))
  · rename_i h
    exact ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun k e => h ⟨k, e⟩)).le
theorem one_eq {a b : M.X} : (⟨(), a⟩ : Sigma (One M)) = ⟨(), b⟩ ↔ a = b := by simp
theorem bad_cases (ok : M.Ok ν) {μ m n : ℕ} {ε : ℝ} (hε : M.Load μ m ε) {k c t y} {e : List (M.In × M.X × M.X)}
    (len : e.length ≤ n) (nd : (e.map (·.1)).Nodup)
    (h : Keyed.Bad (unif M.Key) (n + 1) ε k (first M (c, t, y) :: e.map (logged M y))) :
    (Has (Crowd M (μ + 1)) (points M pk c e) ∨ Has (Twin M) (points M pk c e)) ∨ Shared M e ∨ Fat M m t := by
  have N : (0 : ℝ) < card M.Key := by exact_mod_cast card_pos
  have nd' := points_nodup pk ok c nd
  rcases h with h | ⟨⟨⟨⟩, a⟩, h⟩ | ⟨⟨⟨⟩, a⟩, h⟩ | h
  · simp at h; omega
  · have e1 : Keyed.loadIn (unif M.Key) (first M (c, t, y) :: e.map (logged M y)) ⟨(), a⟩ = ((points M pk c e).map fun x =>
        ((unif M.Key).map (fun k => (⟨(), x.2 + M.inn k⟩ : Sigma (One M))) ⟨(), a⟩).toReal).sum := by
      simp only [Keyed.loadIn, points, List.map_cons, List.map_map]; rfl
    have := (hε.2.1.trans_lt (e1 ▸ h)).trans_le (sum_le_count _ (fun x => ∃ k, x.2 + M.inn k = a) (c := 1 / card M.Key) fun x => by
      split
      · rename_i u
        obtain ⟨k, rfl⟩ := u
        simpa using share (m := 1) (fun k' => (⟨(), x.2 + M.inn k'⟩ : Sigma (One M))) ⟨(), x.2 + M.inn k⟩ (by simp [ok.inn.eq_iff])
      · rename_i u
        simpa using share (m := 0) (fun k => (⟨(), x.2 + M.inn k⟩ : Sigma (One M))) ⟨(), a⟩
          ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun k v => u ⟨k, one_eq.1 v⟩)).le)
    rw [mul_one_div, div_lt_div_iff_of_pos_right N, Nat.cast_lt] at this
    obtain ⟨r, hr, inj⟩ := pick nd' _ (t := μ + 1) this
    exact .inl (.inl ⟨r, fun i => (hr i).1, inj, a, fun i => (hr i).2⟩)
  · by_contra no
    simp only [not_or, Shared, not_not, Fat, not_exists, not_lt] at no
    have h1 : ((unif M.Key).map (fun k => (⟨(), y - - t k⟩ : Sigma (One M))) ⟨(), a⟩).toReal ≤ m / card M.Key :=
      share _ _ (le_trans (le_of_eq (congrArg _ (Set.ext fun k => by simp [eq_sub_iff_add_eq'])))
        (no.2.2 (a - y)))
    have h2 := sum_le_count e (fun x => x.2.2 + y - a ∈ M.out.range) (c := Nat.card M.out.ker / card M.Key)
      (f := fun x => ((unif M.Key).map (fun k => (⟨(), x.2.2 - (M.out k - y)⟩ : Sigma (One M))) ⟨(), a⟩).toReal) fun x => by
      refine (share _ _ (le_trans (le_of_eq (congrArg _ (Set.ext fun k => ?_))) (fibre (x.2.2 + y - a)))).trans (le_of_eq ?_)
      · exact one_eq.trans ⟨fun u => show _ = _ by rw [← u]; abel, fun u => by rw [show M.out k = _ from u]; abel⟩
      · split <;> simp
    have h3 (p : _ → Bool) (hp : ∀ x, p x → x.2.2 + y - a ∈ M.out.range) : (e.filter p).length ≤ 1 := by
      have := no.2.1.filter p
      have mem : ∀ x ∈ e.filter p, p x := fun x h => (List.mem_filter.1 h).2
      generalize e.filter _ = l at this mem
      rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
      iterate 2 simp
      refine absurd ?_ ((List.pairwise_cons.1 this).1 v (by simp))
      simpa using M.out.range.sub_mem (hp _ (mem u (by simp))) (hp _ (mem v (by simp)))
    have e1 : Keyed.loadOut (unif M.Key) (first M (c, t, y) :: e.map (logged M y)) ⟨(), a⟩ ≤
        m / card M.Key + 1 * (Nat.card M.out.ker / card M.Key) := by
      simp only [Keyed.loadOut, List.map_cons, List.map_map, List.sum_cons]
      exact add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h3 _ fun _ => by simp) (by positivity)))
    have := hε.2.2
    rw [add_div] at this
    linarith
  · refine .inl (.inr (by_contra fun no => h ?_))
    have e1 : (first M (c, t, y) :: e.map (logged M y)).map (fun r => (⟨r.1.key, r.1.z k⟩ : Sigma (One M))) =
        (points M pk c e).map fun x => ⟨(), x.2 + M.inn k⟩ := by simp only [points, List.map_cons, List.map_map]; rfl
    rw [e1, List.Nodup, List.pairwise_map]
    refine (List.pairwise_map.1 nd').imp_of_mem fun {x x'} hx hx' ne eq => no ⟨![x, x'], fun i => ?_, fun i j ij => ?_, ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd ij ne | exact absurd ij.symm ne
    · exact add_right_cancel (one_eq.1 eq)
theorem crowd_mass (n : ℕ) : mass (unif _) (Crowd M (n + 1)) ≤ (card M.Key / card M.X) ^ n :=
  Modes.tuples_le _ (fun u => Set.range fun k => u + M.inn k) (fun _ => Modes.range_le _) fun v ⟨_, hv⟩ i => by
    obtain ⟨k, e⟩ := hv 0
    obtain ⟨k', e'⟩ := hv i.succ
    exact ⟨k - k', by simp only [map_sub]; rw [← add_sub_assoc, e.trans e'.symm, add_sub_cancel_right]⟩
theorem twin_mass : mass (unif _) (Twin M) ≤ ((1 : ℕ) / card M.X) ^ 1 :=
  Modes.tuples_le _ (fun u => {u}) (fun _ => by simp) fun v e i => by rw [Subsingleton.elim i 0]; exact Eq.symm e
end Vrf.Symmetric.Ideal
