import Vrf.Ring.Quantum.Proof.IdealRelay
/-! # Loads of many members on shared points -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Ring.QIdeal
open Common Classical Function Vrf.Qrom Fintype Vrf.Core Equiv
open Symmetric.Ideal (mean_fixed mean_fixed_map Has share sum_le_count potential)
open scoped ENNReal
variable {A B K α β : Type} {U : ℕ} [Fintype A] [Fintype B] [AddCommGroup B] [Fintype K] [AddCommGroup K] (i o : K →+ B) (a₀ : A)

def Crowd (t : ℕ) : Set (Fin t → B) := {v | ∃ a, ∀ n, ∃ k, v n + i k = a}
def Equal (B : Type) : Set (Fin 2 → B) := {v | v 0 = v 1}
def points (e : List (Entry U A B)) : List (A × B) := e.map fun x => (x.1.2, x.2.1)
def Shared (l : List B) : Prop := ¬ l.Pairwise fun a b => a - b ∉ o.range
/-- Two values meet, the list is too long, or it repeats a request. -/
def Odd (Q : ℕ) (e : List (Entry U A B)) : Prop := Shared o (e.map (·.2.2)) ∨ Q < e.length ∨ ¬ (e.map (·.1)).Nodup
theorem crowd_mass (n : ℕ) : mass (unif _) (Crowd i (n + 1)) ≤ (card K / card B) ^ n :=
  Modes.tuples_le _ (fun u => Set.range fun k => u + i k) (fun _ => Modes.range_le _) fun v ⟨_, hv⟩ n => by
    obtain ⟨k, e⟩ := hv 0
    obtain ⟨k', e'⟩ := hv n.succ
    exact ⟨k - k', by simp only [map_sub]; rw [← add_sub_assoc, e.trans e'.symm, add_sub_cancel_right]⟩
theorem equal_mass : mass (unif _) (Equal B) ≤ ((1 : ℕ) / card B) ^ 1 :=
  Modes.tuples_le _ (fun u => {u}) (fun _ => by simp) fun v e i => by rw [Subsingleton.elim i 0]; exact Eq.symm e
theorem one_eq {a b : B} : (⟨(), a⟩ : Sigma (One B)) = ⟨(), b⟩ ↔ a = b := by simp
theorem sizes : (card K : ℝ) = Nat.card o.ker * Nat.card o.range := by
  rw [← AddSubgroup.index_ker, ← Nat.cast_mul, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
theorem out_share (u : Fin U) (y a : B) : ((unif (Fin U → K)).map (fun s => (⟨(), y - o (s u)⟩ : Sigma (One B))) ⟨(), a⟩).toReal ≤
    if y - a ∈ o.range then 1 / (Nat.card o.range : ℝ) else 0 := by
  rw [Modes.map_eq_mean, Modes.unif_update u]
  simp only [update_self, mean_const, ← Modes.map_eq_mean]
  split
  · rename_i h
    obtain ⟨k, e⟩ := h
    refine (share (m := Nat.card o.ker) _ _ ?_).trans_eq ?_
    · rw [← Nat.card_coe_set_eq]
      refine Nat.card_le_card_of_injective (fun c => ⟨c.1 - k, ?_⟩) fun a b e => Subtype.ext (sub_left_injective (congrArg Subtype.val e))
      rw [AddMonoidHom.mem_ker, map_sub, e, sub_eq_zero, eq_sub_iff_add_eq', ← eq_sub_iff_add_eq]; exact (one_eq.1 c.2).symm
    · have : (0 : ℝ) < Nat.card o.ker := by exact_mod_cast Nat.card_pos
      rw [sizes o]; field_simp
  · rename_i h
    simpa using share (m := 0) (fun k => (⟨(), y - o k⟩ : Sigma (One B))) ⟨(), a⟩
      ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun k v => h ⟨k, by rw [← one_eq.1 v]; abel⟩)).le
/-- More than μ U requests hold μ + 1 labels. -/
theorem labels {μ : ℕ} {r : Fin (μ * U + 1) → Fin U × A} (inj : Injective r) : ∃ t : Fin (μ + 1) → Fin (μ * U + 1), Injective fun n => (r (t n)).2 := by
  let S := Finset.univ.image fun n => (r n).2
  have : μ * U + 1 ≤ U * S.card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.univ ×ˢ S) r (fun n _ => by simp [S]) inj.injOn
  have c : μ + 1 ≤ card S := by rw [card_coe]; by_contra h; nlinarith [Nat.mul_le_mul_left U (show S.card ≤ μ by omega)]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (μ + 1)) (β := S) (by simpa using c)
  choose t ht using fun n => Finset.mem_image.1 (e n).2
  exact ⟨t, fun a b h => e.injective (Subtype.ext (by rw [← (ht a).2, ← (ht b).2]; exact h))⟩
variable {i}
theorem bad_keys (hi : Injective i) {μ Q : ℕ} {ε : ℝ} (h₁ : μ * U / card K ≤ ε) (h₂ : 1 / Nat.card o.range ≤ ε) (e : List (Entry U A B)) :
    mean (unif (Fin U → K)) (fun k => ind (Keyed.Bad (unif _) Q ε k (e.map (logged i o)))) ≤
      ind (Odd o Q e) + ind (Has (Crowd i (μ + 1)) (points e)) + ind (Has (Equal B) (points e)) + Q * .ofReal ε := by
  by_cases c₀ : Odd o Q e
  · exact (mean_ind_le_one _ _).trans (by rw [ind_pos c₀, add_assoc, add_assoc]; exact le_self_add)
  by_cases c₁ : Has (Crowd i (μ + 1)) (points e)
  · exact (mean_ind_le_one _ _).trans (by rw [ind_pos c₁]; exact le_add_right (le_add_right le_add_self))
  by_cases c₂ : Has (Equal B) (points e)
  · exact (mean_ind_le_one _ _).trans (by rw [ind_pos c₂]; exact le_add_right le_add_self)
  simp only [Odd, Shared, not_or, not_not, not_lt] at c₀
  let g (x : Entry U A B) (k : K) : Sigma (One B) := ⟨(), x.2.1 + i k⟩
  have inst : unif (Fin U → K) = @unif _ (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _) _ := by
    congr; exact Subsingleton.elim _ _
  have load (a) : (e.map fun x => ((unif (Fin U → K)).map (fun s => g x (s x.1.1)) a).toReal).sum ≤ ε := le_of_not_gt fun h => by
    obtain ⟨r, hr, inj⟩ := Modes.many (μ := μ * U) c₀.2.2 (·.1.1) (g := g) (a := a) (fun x k k' e => hi (add_left_cancel (one_eq.1 e)))
      (lt_of_le_of_lt (by rwa [Nat.cast_mul]) (inst ▸ h))
    obtain ⟨t, ht⟩ := labels inj
    exact c₁ ⟨fun n => ((r (t n)).1.2, (r (t n)).2.1), fun n => List.mem_map_of_mem (hr _).1, ht, a.2, fun n =>
      (hr (t n)).2.imp fun k e => one_eq.1 e⟩
  refine le_add_left ((mean_ind_mono _ fun k _ h => ?_).trans ((inst ▸ Modes.clash e (·.1.1) g (inst ▸ load) : mean (unif (Fin U → K))
    (fun s => ind (∃ x' ∈ e, ∃ x ∈ e, x.1.1 ≠ x'.1.1 ∧ g x (s x.1.1) = g x' (s x'.1.1))) ≤ e.length * .ofReal ε).trans (by gcongr; exact_mod_cast c₀.2.1)))
  rcases h with h | ⟨a, h⟩ | ⟨⟨⟨⟩, a⟩, h⟩ | h
  · simp at h; omega
  · exact absurd (load a) (not_le.2 (by simp only [Keyed.loadIn, List.map_map] at h; exact h))
  · have h2 := sum_le_count e (fun x => x.2.2 - a ∈ o.range) (c := 1 / Nat.card o.range) fun x => (out_share o x.1.1 x.2.2 a).trans_eq (by congr)
    have h3 (p : _ → Bool) (hp : ∀ x, p x → x.2.2 - a ∈ o.range) : (e.filter p).length ≤ 1 := by
      have := (List.pairwise_map.1 c₀.1).filter p
      have mem : ∀ x ∈ e.filter p, p x := fun x h => (List.mem_filter.1 h).2
      generalize e.filter _ = l at this mem
      rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
      iterate 2 simp
      refine absurd ?_ ((List.pairwise_cons.1 this).1 v (by simp))
      simpa using o.range.sub_mem (hp _ (mem u (by simp))) (hp _ (mem v (by simp)))
    have := h2.trans (mul_le_mul_of_nonneg_right (show (_ : ℝ) ≤ 1 by exact_mod_cast h3 _ fun _ => by simp) (by positivity))
    simp only [Keyed.loadOut, List.map_map] at h
    exact absurd (h.trans_le this) (by linarith)
  · by_contra no
    refine h ?_
    rw [List.map_map, List.Nodup, List.pairwise_map]
    refine (List.pairwise_map.1 c₀.2.2).imp_of_mem fun {x x'} hx hx' ne eq => ?_
    by_cases u : x.1.1 = x'.1.1
    · have ne' : x.1.2 ≠ x'.1.2 := fun v => ne (Prod.ext u v)
      refine c₂ ⟨![(x.1.2, x.2.1), (x'.1.2, x'.2.1)], fun n => ?_, fun n m nm => ?_, ?_⟩
      · fin_cases n; exacts [List.mem_map_of_mem hx, List.mem_map_of_mem hx']
      · fin_cases n <;> fin_cases m <;> first | rfl | exact absurd nm ne' | exact absurd nm.symm ne'
      · have : x.2.1 + i (k x.1.1) = x'.2.1 + i (k x'.1.1) := one_eq.1 eq
        rw [u] at this; exact add_right_cancel this
    · exact no ⟨x', hx', x, hx, u, eq⟩

theorem near (y : B) : mean (unif B) (fun v => ind (y - v ∈ o.range)) ≤ Nat.card o.range / card B :=
  mean_unif_set {v | y - v ∈ o.range} _ (by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ← Nat.card_coe_set_eq]
    exact_mod_cast Nat.card_le_card_of_injective (β := o.range) (fun v : {v | y - v ∈ o.range} => ⟨y - v.1, v.2⟩) fun a b e =>
      Subtype.ext (sub_right_injective (congrArg Subtype.val e)))
theorem near_list (l : List B) : mean (unif B) (fun v => ind (∃ y ∈ l, y - v ∈ o.range)) ≤ l.length * (Nat.card o.range / card B) :=
  (mean_mono _ fun _ _ => Modes.ind_list _ _).trans ((Modes.mean_list _ _ fun y v => ind (y - v ∈ o.range)).le.trans
    (Modes.list_le _ fun y _ => near o y))
theorem shared_first (n : ℕ) : mean (unif (Fin n → B)) (fun y => ind (Shared o (List.ofFn y))) ≤ n.choose 2 * (Nat.card o.range / card B) := by
  induction n with
  | zero => simp [Shared]
  | succ n ih =>
    rw [Modes.mean_cons, mean_comm, Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.cast_add, add_mul]
    refine le_trans (mean_mono _ fun v _ => (mean_mono _ fun a _ => (ind_mono (p' := (∃ y ∈ List.ofFn v, y - a ∈ o.range) ∨
      Shared o (List.ofFn v)) fun h => ?_).trans (ind_or_le _ _)).trans ((mean_add_const _ _ _).le.trans
      (add_le_add_left (near_list o _) _))) ?_
    · by_contra no
      simp only [not_or, Shared, not_not, not_exists, not_and] at no
      refine h ?_
      rw [List.ofFn_succ]
      exact List.pairwise_cons.2 ⟨fun y hy w => no.1 y hy (by simpa using o.range.neg_mem w), no.2⟩
    · simp only [List.length_ofFn, mean_add, mean_const]; exact add_le_add_right ih _
variable (i)
/-- A step with no keys keeps the cache, or adds a uniform value at a new request. -/
theorem step (H P y) (x : Ask U A B K) (s : List (Entry U A B)) (φ : List (Entry U A B) → ℝ≥0∞) {c : ℝ≥0∞} (h₀ : φ s ≤ c)
    (h₁ : ∀ e, x = .inr (.inl e) → e.2 ≠ a₀ → (∀ x ∈ s, x.1 ≠ e) → mean (unif B) (fun v => φ (s ++ [(e, H e.2, v)])) ≤ c) :
    mean (fixed H (below i o a₀ P none y x s)) (fun r => φ r.2) ≤ c := by
  rcases x with (z | x) | e | x
  iterate 2 exact (mean_pure _ _).le.trans h₀
  · simp only [below, owner]
    split
    · exact (mean_pure _ _).le.trans h₀
    cases he : s.find? (·.1 = e) with
    | none =>
      refine le_trans (le_of_eq ?_) (h₁ e rfl ‹_› (by simpa using he))
      exact (mean_coin H (fun v => pure (v, s ++ [(e, H e.2, v)])) _).trans (congrArg _ (funext fun _ => mean_pure _ _))
    | some x => exact (mean_pure _ _).le.trans h₀
  · exact (mean_pure _ _).le.trans h₀
variable {p : Prog (Ask U A B K) (Ans U A B K) α} {n : ℕ}
theorem odd_le (H P h) (hp : Law.Calls (Tell.off a₀) p n) : mean (unif _) (fun y => mean (fixed H (p.serve (below i o a₀ P none y) []))
    fun r => ind (Odd o (n + U) (base a₀ h y ++ r.2))) ≤ (n + U).choose 2 * (Nat.card o.range / card B) := by
  set γ : ℝ≥0∞ := Nat.card o.range / card B
  let Ψ (y : Fin U → B) (r : ℕ) (s : List (Entry U A B)) := ind (Shared o ((base a₀ h y ++ s).map (·.2.2)) ∨ n < s.length + r ∨
    ¬ ((base a₀ h y ++ s).map (·.1)).Nodup) + ((r * (U + s.length) + r.choose 2 : ℕ) : ℝ≥0∞) * γ
  have len (y : Fin U → B) (s) : (base a₀ h y ++ s).length = U + s.length := by simp [base]
  have mono (y r j s) : Ψ y r s ≤ Ψ y (r + j) s := add_le_add (ind_mono (Or.imp_right (Or.imp_left (by omega)))) (by
    have := Nat.choose_le_choose 2 (Nat.le_add_right r j); gcongr; omega)
  refine le_trans (mean_mono _ fun y _ => potential H (Inv := fun _ => True) (Ψ := Ψ y) (φ := fun s => ind (Odd o (n + U) (base a₀ h y ++ s)))
    (fun r s => le_add_right (ind_mono (Or.imp_right (Or.imp_left (by rw [len]; omega))))) (fun _ _ _ _ _ => trivial)
    (fun x s r _ => ?_) hp trivial) ?_
  · refine step i o a₀ H P y x s (Ψ y r) (mono ..) ?_
    rintro e rfl off ne
    have one : (Tell.off (Q := A ⊕ B ⊕ B) (K := K) a₀ (.inr (.inl e))).toNat = 1 := by simp [Tell.off, off]
    simp only [Ψ, one, mean_add_const, List.length_append, List.length_singleton, ← List.append_assoc]
    refine (add_le_add_left ((mean_mono _ fun v _ => (ind_mono (p' := (Shared o ((base a₀ h y ++ s).map (·.2.2)) ∨ n < s.length + (r + 1) ∨
      ¬ ((base a₀ h y ++ s).map (·.1)).Nodup) ∨ ∃ z ∈ (base a₀ h y ++ s).map (·.2.2), z - v ∈ o.range) ?_).trans (ind_or_le _ _)).trans
      (le_of_eq (mean_add _ _ _))) _).trans ?_
    · rintro (u | u | u)
      · by_contra no
        simp only [not_or, Shared, not_not, not_exists, not_and] at no
        exact u (by rw [List.map_append]; exact List.pairwise_append.2 ⟨no.1.1, by simp, fun a ha b hb => by
          rw [List.mem_singleton.1 hb]; exact no.2 a ha⟩)
      · exact .inl (.inr (.inl (by omega)))
      · refine .inl (.inr (.inr fun v => u ?_))
        rw [List.map_append]
        refine List.nodup_append.2 ⟨v, by simp, fun a ha b hb => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_singleton.1 hb]
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hx
          exact fun w => off (congrArg Prod.snd w).symm
        · exact ne x hx
    · rw [mean_const, add_assoc]
      refine add_le_add_right ((add_le_add_left (near_list o _) _).trans (le_of_eq ?_)) _
      rw [List.length_map, len, ← add_mul, ← Nat.cast_add]
      congr 2
      rw [Nat.choose_succ_succ' r 1, Nat.choose_one_right]; ring
  · have e (y) : Ψ y n [] = ind (Shared o (List.ofFn y)) + ((n * U + n.choose 2 : ℕ) : ℝ≥0∞) * γ := by
      have : (List.ofFn fun u : Fin U => (u, a₀)).Nodup := List.nodup_ofFn.2 fun _ _ e => congrArg Prod.fst e
      simp [Ψ, base, List.map_ofFn, comp_def, this]
    simp only [e, mean_add_const]
    refine (add_le_add_left (shared_first o U) _).trans (le_of_eq ?_)
    rw [← add_mul, ← Nat.cast_add]
    congr 2
    clear * -
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_right_comm, Nat.choose_succ_succ' _ 1, Nat.choose_succ_succ' _ 1, ← ih]; simp only [Nat.choose_one_right]; ring
theorem reads (H P y) (p : Prog (Ask U A B K) (Ans U A B K) α) (s : List (Entry U A B)) (hs : ∀ x ∈ s, x.2.1 = H x.1.2) :
    ∀ r ∈ (fixed H (p.serve (below i o a₀ P none y) s)).support, ∀ x ∈ r.2, x.2.1 = H x.1.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs
  | draw d f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s hs r hb
  | ask x f ih =>
    rcases x with (z | x) | e | x
    iterate 2 exact ih _ s hs
    · simp only [Prog.serve, below, owner]
      split
      · exact ih _ s hs
      cases he : s.find? (·.1 = e) with
      | none =>
        intro r hr
        obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hr
        exact ih _ (s ++ [(e, H e.2, v 0)]) (fun x hx => (List.mem_append.1 hx).elim (hs x) fun h => by rw [List.mem_singleton.1 h]) r hv
      | some x => exact ih _ s hs
    · exact ih _ s hs
end Vrf.Ring.QIdeal
