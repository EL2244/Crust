import Vrf.Core.Witness.LedgerAny
/-! # The ledger: keys of members that are not corrupted stay hidden -/
noncomputable section
namespace Vrf.Core.Ledger
open Classical Common Function Pins Common.Hop
open Table (plant redraw mix merge keeps_whole Redraw redraw_join join lay)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {K C X M Y α β σ : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty Y]
variable {n : ℕ} {cor : Bool}

abbrev ring (K C X M Y : Type) [Fintype K] [Nonempty K] (n : ℕ) (cor : Bool) := (vrf K C X M Y).system n cor
/-- The log, the lines that oracle calls wrote, and the lines that members wrote. -/
abbrev W (K C X M Y : Type) [Fintype K] [Nonempty K] (n : ℕ) (cor : Bool) :=
  (ring K C X M Y n cor).Log × Set (Line C X M Y) × Set (Line C X M Y)
abbrev Seen (l : (ring K C X M Y n cor).Log) (i : Fin n) : Prop := cor ∧ (.corrupt i, true) ∈ System.acts l
def pick (P : Fin n → Prop) : Option (Fin n) := if h : ∃ i, P i then some h.choose else none
theorem pick_cases (P : Fin n → Prop) : pick P = none ∨ ∃ i, P i ∧ pick P = some i := by
  unfold pick; split_ifs with h
  exacts [.inr ⟨_, h.choose_spec, rfl⟩, .inl rfl]
variable (c : Fin n → C) (T : Fin n × X → Y) (g : K → C) (f : K × X → Y)
/-- The functions, tied to public keys and outputs at the secret keys of the members in `O`. -/
def G (O : Fin n → Prop) (s : Fin n → K) (k : K) : C := (pick fun i => O i ∧ s i = k).elim (g k) c
def F (O : Fin n → Prop) (s : Fin n → K) (u : K × X) : Y := (pick fun i => O i ∧ s i = u.1).elim (f u) fun i => T (i, u.2)
def orc (O : Fin n → Prop) (s : Fin n → K) (z : Call K C X M Y) (w : W K C X M Y n cor) : Answer K C X M Y z × W K C X M Y n cor :=
  ((step (G c g O s) (F T f O s) z (w.2.1 ∪ w.2.2)).1, w.1, (step (G c g O s) (F T f O s) z w.2.1).2, w.2.2)
def said (s : Fin n → K) : (a : (ring K C X M Y n cor).Act) → (ring K C X M Y n cor).Ans a
  | .prove i l x _ _ => if c i ∈ l then some (some (T (i, x)), ()) else none
  | .corrupt i => if cor then some (s i) else none
def wrote : (a : (ring K C X M Y n cor).Act) → Set (Line C X M Y) → Set (Line C X M Y)
  | .prove i l x m _, L => if c i ∈ l then insert (l, x, m, T (i, x)) L else L
  | .corrupt _, L => L
def world (b : Bool) (s : Fin n → K) : (x : Call K C X M Y ⊕ (ring K C X M Y n cor).Ask) → W K C X M Y n cor →
    Two (Answer K C X M Y) (ring K C X M Y n cor).Reply x × W K C X M Y n cor
  | .inl z, w => orc c T g f (fun i => b ∨ Seen w.1 i) s z w
  | .inr (.output e), w => (some (T e), ⟨.output e, some (T e)⟩ :: w.1, w.2)
  | .inr (.act a), w => (said c T s a, ⟨.act a, said c T s a⟩ :: w.1, w.2.1, wrote c T a w.2.2)
  | .inr (.peek p), _ => p.elim
def val (b : Bool) (s : Fin n → K) (p : Prog _ (Two (Answer K C X M Y) (ring K C X M Y n cor).Reply) α) (w : W K C X M Y n cor)
    (Φ : α × W K C X M Y n cor → ℝ≥0∞) : ℝ≥0∞ := mean (lawWith (fun x w => .pure (world c T g f b s x w)) p w) Φ
theorem val_ask (b s x k w) (Φ : α × W K C X M Y n cor → ℝ≥0∞) :
    val c T g f b s (.ask x k) w Φ = val c T g f b s (k (world c T g f b s x w).1) (world c T g f b s x w).2 Φ :=
  (mean_bind ..).trans (mean_pure ..)
def spot : Call K C X M Y → Option K | .key k | .out k _ | .prove k .. => some k | .check _ => none
theorem orc_at (b : Bool) (O : Fin n → Prop) (s₀ s : Fin n → K) (z) (w : W K C X M Y n cor)
    (h : ¬ (b ∧ ∃ i, spot z = some (s i))) :
    orc c T g f (fun i => b ∨ O i) (merge O s₀ s) z w = orc c T g f O s₀ z w := by
  have e (k) (hk : spot z = some k) : (fun i => (b ∨ O i) ∧ merge O s₀ s i = k) = fun i => O i ∧ s₀ i = k := funext fun i => propext <| by
    by_cases o : O i <;> simp only [merge, o, if_true, if_false, or_true, or_false, false_and, iff_false]
    exact fun u => h ⟨u.1, i, u.2 ▸ hk⟩
  rcases z with k | ⟨k, x⟩ | ⟨k, l, x, m⟩ | _
  · simp only [orc, step, G, e k rfl]
  · simp only [orc, step, F, e k rfl]
  · have e₁ : G c g (fun i => b ∨ O i) (merge O s₀ s) k = G c g O s₀ k := by simp only [G, e k rfl]
    have e₂ : F T f (fun i => b ∨ O i) (merge O s₀ s) (k, x) = F T f O s₀ (k, x) := by simp only [F, e k rfl]
    simp only [orc, step, e₁, e₂]
  · rfl
theorem acts_said (s s' : Fin n → K) (a) (l : (ring K C X M Y n cor).Log) :
    System.acts (⟨.act a, said c T s a⟩ :: l) = (a, (ring K C X M Y n cor).done a (said c T s' a)) :: System.acts l := by
  cases a
  · rfl
  · cases cor <;> rfl
theorem said_merge (s₁ s s' : Fin n → K) (a) (l : (ring K C X M Y n cor).Log) :
    said c T (merge (Seen (⟨.act a, said c T s' a⟩ :: l)) s₁ s) a = said c T s₁ a := by
  cases a
  · rfl
  · cases cor
    · rfl
    · exact congrArg some (if_pos ⟨rfl, .head _⟩)
theorem guess_le (o : Option K) : mean (unif (Fin n → K)) (fun s => ind (∃ i, o = some (s i))) ≤ n * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  refine (rare (T := fun _ k => o = some k) (ε := (Fintype.card K : ℝ≥0∞)⁻¹) fun _ => ?_).trans (by simp)
  rcases o with _ | k
  · simp
  · exact (mean_ind_mono _ fun a _ e => (Option.some.inj e).symm).trans ((mean_ind_eq _ k).trans (unif_apply _)).le
theorem hop (b : Bool) {Φ : α × W K C X M Y n cor → ℝ≥0∞} (h1 : ∀ r, Φ r ≤ 1)
    {p : Prog _ (Two (Answer K C X M Y) (ring K C X M Y n cor).Reply) α} {q : ℕ} (hp : Law.Calls Sum.isLeft p q) (w : W K C X M Y n cor) (s₀) :
    mean (unif _) (fun s => val c T g f b (merge (Seen w.1) s₀ s) p w Φ) ≤
      mean (unif _) (fun s => val c T g f (!b) (merge (Seen w.1) s₀ s) p w Φ) + q * (n * (Fintype.card K : ℝ≥0∞)⁻¹) := by
  induction p generalizing q w s₀ with
  | ret a => exact le_self_add
  | draw d k ih =>
    simp only [val, lawWith, mean_bind]
    rw [mean_comm, mean_comm (unif _) d, ← mean_add_const]
    exact mean_mono _ fun a ha => ih a (hp a ha) w s₀
  | ask x k ih =>
    simp only [val_ask]
    rcases x with z | e | a | p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp.1
      let r₀ := orc c T g f (Seen w.1) s₀ z w
      have := ih r₀.1 (hp.2 _) r₀.2 s₀
      have bad := guess_le (n := n) (spot z)
      have near (b : Bool) (s) :
          let v (r : Answer K C X M Y z × W K C X M Y n cor) := val c T g f b (merge (Seen w.1) s₀ s) (k r.1) r.2 Φ
          let r := orc c T g f (fun i => b ∨ Seen w.1 i) (merge (Seen w.1) s₀ s) z w
          let e := ind b * ind (∃ i, spot z = some (s i)); v r ≤ v r₀ + e ∧ v r₀ ≤ v r + e := by
        intro v r e
        by_cases h : b ∧ ∃ i, spot z = some (s i)
        · have : e = 1 := by simp only [e, ind_pos h.1, ind_pos h.2, one_mul]
          exact ⟨(mean_le_one _ h1).trans (this ▸ le_add_self), (mean_le_one _ h1).trans (this ▸ le_add_self)⟩
        · rw [show r = r₀ from orc_at c T g f b _ s₀ s z w h]; exact ⟨le_self_add, le_self_add⟩
      refine (mean_mono _ fun s _ => (near b s).1).trans ?_
      rw [mean_add, mean_mul]
      refine (add_le_add (this.trans (add_le_add_left (mean_mono _ fun s _ => (near (!b) s).2) _)) (mul_le_mul_right bad _)).trans ?_
      rw [mean_add, mean_mul]
      refine (add_le_add_left (add_le_add_left (add_le_add_right (mul_le_mul_right bad _) _) _) _).trans (le_of_eq ?_)
      cases b <;> simp [world, add_mul] <;> ring
    · exact ih _ (hp.2 _) (⟨.output e, some (T e)⟩ :: w.1, w.2) s₀
    · let O' := Seen (⟨.act a, said c T s₀ a⟩ :: w.1)
      have o (s) : Seen (⟨.act a, said c T s a⟩ :: w.1) = O' := funext fun x =>
        congrArg (cor ∧ _ ∈ ·) ((acts_said c T s s₀ a w.1).trans (acts_said c T s₀ s₀ a w.1).symm)
      have m (t s) : merge (Seen w.1) s₀ (merge O' t s) = merge O' (merge (Seen w.1) s₀ t) s := funext fun x => by
        have : Seen w.1 x → O' x := fun h => ⟨h.1, (congrArg (_ ∈ ·) (acts_said c T s₀ s₀ a w.1)).mpr (.tail _ h.2)⟩
        simp only [merge]; split_ifs <;> simp_all
      rw [mix O', mix O' fun s => val c T g f (!b) _ _ _ _, ← mean_add_const]
      refine mean_mono _ fun t _ => ?_
      have := ih (said c T (merge (Seen w.1) s₀ t) a) (hp.2 _)
        (⟨.act a, said c T (merge (Seen w.1) s₀ t) a⟩ :: w.1, w.2.1, wrote c T a w.2.2) (merge (Seen w.1) s₀ t)
      simp only [m, world, O', said_merge]
      rwa [o] at this
    · exact p.elim
end Vrf.Core.Ledger
