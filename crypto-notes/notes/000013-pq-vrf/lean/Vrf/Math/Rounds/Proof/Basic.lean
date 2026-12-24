import Vrf.Math.Rounds.Statement
import Common.Tools.OracleTable
/-! # Tables, lookups and quiet growth -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Nizk Function
open scoped ENNReal
variable {Z D α β : Type} {V : Z → Type} {T T' T'' : Table V}

theorem chance_eq (p : PMF α) (E : α → Prop) : chance p E = (mean p fun a => ind (E a)).toReal := by rw [mean_ind]; rfl
theorem mean_le_of_chance {p : PMF α} {E : α → Prop} {e : ℝ} (h : chance p E ≤ e) :
    mean p (fun a => ind (E a)) ≤ .ofReal e := by
  rw [chance_eq] at h
  exact (ENNReal.ofReal_toReal (mean_ind_ne_top p E)).ge.trans (ENNReal.ofReal_le_ofReal h)
theorem chance_le_of_mean {p : PMF α} {E : α → Prop} {e : ℝ} (he : 0 ≤ e) (h : mean p (fun a => ind (E a)) ≤ .ofReal e) :
    chance p E ≤ e := by rw [chance_eq]; exact ENNReal.toReal_le_of_le_ofReal he h

theorem Grows.refl (T : Table V) : Grows T T := fun _ _ h => h
theorem Grows.trans (a : Grows T T') (b : Grows T' T'') : Grows T T'' := fun z v h => b z v (a z v h)
theorem Grows.ne_none (a : Grows T T') {z : Z} (h : T z ≠ none) : T' z ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h; rw [a z v hv]; simp
theorem Grows.update {z : Z} (h : T z = none) (v : V z) : Grows T (update T z (some v)) := fun x w hx => by
  rwa [update_of_ne]; rintro rfl; simp [h] at hx
theorem grows_ro {ν : (z : Z) → PMF (V z)} {z : Z} {r : V z × Table V} (hr : r ∈ (ro ν z T).support) :
    Grows T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, k⟩ := mem_ro ν hr
  refine ⟨fun x w hx => ?_, by simp [e]⟩
  rw [e]; by_cases h : x = z
  · subst h; simp [k w hx]
  · rwa [update_of_ne h]
theorem grows_run {ν : (z : Z) → PMF (V z)} (p : Prog Z V α) : ∀ r ∈ (lawWith (ro ν) p T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun _ _ h _ hr => h.trans (grows_ro hr).1) p (.refl T)

@[simp] theorem look_pure (a : α) : look T (pure a : Prog Z V α) = some a := rfl
theorem look_bind (p : Prog Z V α) (f : α → Prog Z V β) : look T (p >>= f) = (look T p).bind fun a => look T (f a) := by
  induction p with
  | ret a => rfl
  | draw l k ih => rfl
  | ask z k ih =>
    show (T z).bind (fun v => look T (k v >>= f)) = ((T z).bind fun v => look T (k v)).bind _
    cases T z <;> simp [ih]
theorem look_map (f : α → β) (p : Prog Z V α) : look T (f <$> p) = (look T p).map f := by
  rw [map_eq_pure_bind, look_bind]; cases look T p <;> rfl
@[simp] theorem look_call (z : Z) : look T (call z : Prog Z V (V z)) = T z := by
  show (T z).bind some = _; cases T z <;> rfl
theorem look_mono (g : Grows T T') {p : Prog Z V α} {a : α} (h : look T p = some a) : look T' p = some a := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact h
  | ask z k ih =>
    obtain ⟨v, hv, h'⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨v, g z v hv, ih v h'⟩
/-- A run that draws nothing can be read from its last table. -/
theorem look_run {ν : (z : Z) → PMF (V z)} {p : Prog Z V α} (hp : NoDraw p) :
    ∀ r ∈ (lawWith (ro ν) p T).support, look r.2 p = some r.1 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; rfl
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact Option.bind_eq_some_iff.2 ⟨x.1, grows_run _ r hr z _ (grows_ro hx).2, ih x.1 (hp x.1) r hr⟩
/-- A program that finds all its answers in the table returns what it finds. -/
theorem run_look {ν : (z : Z) → PMF (V z)} {p : Prog Z V α} {a : α} (h : look T p = some a) :
    lawWith (ro ν) p T = .pure (a, T) := by
  induction p with
  | ret b => cases h; rfl
  | draw l k ih => cases h
  | ask z k ih =>
    obtain ⟨v, hv, h'⟩ := Option.bind_eq_some_iff.1 h
    show (ro ν z T).bind _ = _
    rw [ro_some ν hv, PMF.pure_bind]; exact ih v h'
@[simp] theorem table_nil : table ([] : Log V) = fun _ => none := rfl
@[simp] theorem table_cons (e : Σ z, V z) (L : Log V) : table (e :: L) = update (table L) e.1 (some e.2) := rfl

namespace Links
variable {Λ : Links V D} {A B : Finset D} {z : Z} {d : D}
theorem Has.mono (h : Λ.Has T z d) (g : Grows T T') : Λ.Has T' z d := let ⟨v, a, b⟩ := h; ⟨v, g z v a, b⟩
theorem Has.ne_none (h : Λ.Has T z d) : T z ≠ none := let ⟨_, a, _⟩ := h; by simp [a]
theorem Has.back (h : Λ.Has T' z d) (g : Grows T T') (k : T z ≠ none) : Λ.Has T z d := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 k
  obtain ⟨v, a, b⟩ := h
  rw [g z w hw] at a; cases a; exact ⟨w, hw, b⟩
theorem Clash.mono (h : Λ.Clash T) (g : Grows T T') : Λ.Clash T' :=
  let ⟨z, z', d, n, a, b⟩ := h; ⟨z, z', d, n, a.mono g, b.mono g⟩
theorem Quiet.refl (A : Finset D) (T : Table V) : Λ.Quiet A T T := ⟨.refl T, fun _ _ h k => (k.ne_none h).elim⟩
theorem Quiet.subset (h : Λ.Quiet A T T') (s : B ⊆ A) : Λ.Quiet B T T' :=
  ⟨h.1, fun z d a b => ⟨fun m => (h.2 z d a b).1 (s m), (h.2 z d a b).2⟩⟩
/-- The names of a known point may be added. -/
theorem Quiet.names (h : Λ.Quiet A T T') (k : T z ≠ none) : Λ.Quiet (Λ.names z) T T' :=
  ⟨h.1, fun x d a b => ⟨(h.2 x d a b).2 z k, (h.2 x d a b).2⟩⟩
theorem Quiet.has (h : Λ.Quiet A T T') (m : d ∈ A) : Λ.Has T' z d ↔ Λ.Has T z d :=
  ⟨fun a => a.back h.1 fun n => (h.2 z d n a).1 m, fun a => a.mono h.1⟩
theorem Quiet.pre (h : Λ.Quiet A T T') (m : d ∈ A) : Λ.pre T' d = Λ.pre T d := by
  unfold Links.pre; simp only [h.has m]
theorem has_pre (h : Λ.pre T d = some z) : Λ.Has T z d := by
  unfold pre at h; split_ifs at h with k; cases h; exact k.choose_spec
theorem pre_eq (c : ¬ Λ.Clash T) (h : Λ.Has T z d) : Λ.pre T d = some z := by
  have k : ∃ z, Λ.Has T z d := ⟨z, h⟩
  rw [pre, dif_pos k]; congr 1; by_contra n; exact c ⟨_, _, d, n, k.choose_spec, h⟩
/-- The digests in A or named by the table. -/
def named (Λ : Links V D) (A : Finset D) (T : Table V) : Set D := {d | d ∈ A ∨ ∃ x, T x ≠ none ∧ d ∈ Λ.names x}
/-- n calls bring a digest of a set of s values with chance at most n s γ. -/
theorem quiet_run {ν : (z : Z) → PMF (V z)} {γ : ℝ≥0∞} (hγ : ∀ z d, mean (ν z) (fun v => ind (Λ.head z v = some d)) ≤ γ)
    {p : Prog Z V α} {n s : ℕ} {o : Z → Bool} (ho : ∀ z, o z = false → ∀ v, Λ.head z v = none) (hp : Law.Calls o p n)
    (hs : (Λ.named A T).encard ≤ s) : mean (lawWith (ro ν) p T) (fun r => ind (¬ Λ.Quiet A T r.2)) ≤ n * (s * γ) := by
  have hf : (Λ.named A T).Finite := Set.finite_of_encard_le_coe hs
  have hc : (hf.toFinset.card : ℝ≥0∞) ≤ s := by
    have : (hf.toFinset.card : ℕ∞) ≤ s := by rwa [← hf.encard_eq_coe_toFinset_card]
    exact_mod_cast (by exact_mod_cast this : hf.toFinset.card ≤ s)
  have := mean_lawWith_le_calls (h := ro ν) (o := o) (c := fun _ => false) (Ψ := fun T' => ind (¬ Λ.Quiet A T T'))
    (δ := s * γ) (Inv := fun _ T' => Grows T T') (fun x T' _ _ g r hr => g.trans (grows_ro hr).1)
    (fun x T' _ _ g => ?_) hp (Prog.Calls.none p 0).law (.refl T)
  · simpa [ind_neg (not_not.2 (Quiet.refl A T))] using this
  by_cases hq : Λ.Quiet A T T'
  swap
  · exact (mean_ind_le_one _ _).trans ((ind_pos hq).ge.trans le_self_add)
  rcases hx : T' x with _ | w
  swap
  · rw [ro_some ν hx, mean_pure]; exact le_self_add
  rw [ro_none ν hx, mean_map]
  have key : ∀ v, ¬ Λ.Quiet A T (update T' x (some v)) → ∃ d ∈ hf.toFinset, Λ.head x v = some d := fun v n => by
    by_contra c; refine n ⟨g.trans (.update hx v), fun z d a b => ?_⟩
    by_cases e : z = x
    · subst e
      obtain ⟨w, b1, b2⟩ := b
      simp only [update_self, Option.some.injEq] at b1; subst b1
      have : d ∉ Λ.named A T := fun m => c ⟨d, hf.mem_toFinset.2 m, b2⟩
      exact ⟨fun m => this (.inl m), fun y hy m => this (.inr ⟨y, hy, m⟩)⟩
    · obtain ⟨w, b1, b2⟩ := b
      rw [update_of_ne e] at b1; exact hq.2 z d a ⟨w, b1, b2⟩
  cases h : o x
  · refine (mean_le _ fun v _ => (ind_neg fun n => ?_).le).trans zero_le
    obtain ⟨d, -, e⟩ := key v n; simp [ho x h v] at e
  refine le_add_left ((mean_ind_mono _ fun v _ => key v).trans ((mean_ind_exists_le _ _ _).trans ?_))
  refine (Finset.sum_le_sum fun d _ => hγ x d).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Bool.toNat_true, Nat.cast_one, one_mul]; gcongr
end Links
end Vrf.Rounds
