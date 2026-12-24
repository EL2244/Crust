import Vrf.Math.Rounds.Proof.Basic
/-! # Runs on a random oracle: order, idle calls, and tables that differ on a set -/
noncomputable section
namespace Vrf.Rounds
open Classical Common Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem swap_calls (x y : Z) (T : Table V) (F : V x → V y → Table V → ℝ≥0∞) :
    mean (ro ν x T) (fun a => mean (ro ν y a.2) fun b => F a.1 b.1 b.2) =
      mean (ro ν y T) fun b => mean (ro ν x b.2) fun a => F a.1 b.1 a.2 := by
  by_cases e : x = y
  · subst e
    refine mean_congr _ fun a ha => ?_
    rw [ro_some ν (grows_ro ha).2, mean_pure, mean_pure]
  rcases hx : T x with _ | v <;> rcases hy : T y with _ | w
  · simp only [ro_none ν hx, ro_none ν hy, mean_map, fun v => ro_none ν ((update_of_ne (Ne.symm e) (some v) T).trans hy),
      fun w => ro_none ν ((update_of_ne e (some w) T).trans hx)]
    rw [mean_comm]; simp only [update_comm e]
  · simp only [ro_none ν hx, ro_some ν hy, mean_map, mean_pure, fun v => ro_some ν ((update_of_ne (Ne.symm e) (some v) T).trans hy)]
  · simp only [ro_some ν hx, ro_none ν hy, mean_map, mean_pure, fun w => ro_some ν ((update_of_ne e (some w) T).trans hx)]
  · simp only [ro_some ν hx, ro_some ν hy, mean_pure]
theorem swap_call (x : Z) (p : Prog Z V β) (T : Table V) (F : V x → β → Table V → ℝ≥0∞) :
    mean (ro ν x T) (fun a => mean (lawWith (ro ν) p a.2) fun b => F a.1 b.1 b.2) =
      mean (lawWith (ro ν) p T) fun b => mean (ro ν x b.2) fun a => F a.1 b.1 a.2 := by
  induction p generalizing T with
  | ret b => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T)
  | ask y k ih =>
    simp only [lawWith, mean_bind]
    rw [swap_calls ν x y T fun v w T' => mean (lawWith (ro ν) (k w) T') fun b => F v b.1 b.2]
    exact congrArg _ (funext fun b => ih b.1 b.2)
/-- Two programs that do not read each other's results may run in either order. -/
theorem swap (p : Prog Z V α) (p' : Prog Z V β) (T : Table V) (F : α → β → Table V → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun a => mean (lawWith (ro ν) p' a.2) fun b => F a.1 b.1 b.2) =
      mean (lawWith (ro ν) p' T) fun b => mean (lawWith (ro ν) p b.2) fun a => F a.1 b.1 a.2 := by
  induction p generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm (lawWith (ro ν) p' T)]; exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [← swap_call ν x p' T fun v b T' => mean (lawWith (ro ν) (k v) T') fun a => F a.1 b a.2]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- Calls whose results nobody reads change nothing. -/
theorem idle (p : Prog Z V α) (p' : Prog Z V β) (T : Table V) (F : β → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun a => mean (lawWith (ro ν) p' a.2) fun b => F b.1) =
      mean (lawWith (ro ν) p' T) fun b => F b.1 := by
  rw [swap ν p p' T fun _ b _ => F b]; simp only [mean_const]

/-- The host that answers the points of A by A and writes them down, and the others at random. -/
def prog (A : Table V) (z : Z) (T : Table V) : PMF (V z × Table V) :=
  (A z).elim (ro ν z T) fun v => .pure (v, update T z (some v))
theorem prog_none : prog ν (fun _ => none) = ro ν := rfl
variable {ν} {A T T' : Table V} {H : Set Z}
theorem mem_prog {z : Z} {r : V z × Table V} (hr : r ∈ (prog ν A z T).support) : r.2 = update T z (some r.1) := by
  unfold prog at hr
  rcases h : A z with _ | v <;> rw [h] at hr
  · exact (mem_ro ν hr).1
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
/-- The table holds a point of H. -/
def Hit (H : Set Z) (T : Table V) : Prop := ∃ z ∈ H, T z ≠ none
/-- The tables agree outside H. -/
def Off (H : Set Z) (T' T : Table V) : Prop := ∀ z ∉ H, T' z = T z
theorem Hit.update (h : Hit H T) (z : Z) (v : V z) : Hit H (update T z (some v)) := by
  obtain ⟨x, a, b⟩ := h
  refine ⟨x, a, ?_⟩
  by_cases e : x = z
  · subst e; simp
  · rwa [update_of_ne e]
theorem Off.update (h : Off H T' T) (z : Z) (v : V z) : Off H (update T' z (some v)) (update T z (some v)) := fun x m => by
  by_cases e : x = z
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e, h x m]
theorem Off.left (h : Off H T' T) {z : Z} (m : z ∈ H) (v : Option (V z)) : Off H (Function.update T' z v) T := fun x k => by
  rw [update_of_ne (by rintro rfl; exact k m), h x k]
theorem hit_stays (p : Prog Z V α) (h : Hit H T) : ∀ r ∈ (lawWith (prog ν A) p T).support, Hit H r.2 :=
  lawWith_inv (Inv := Hit H) (fun _ _ h _ hr => mem_prog hr ▸ h.update _ _) p h
theorem prog_off {z : Z} (m : z ∉ H) (h : Off H T' T) (F : V z × Table V → ℝ≥0∞) :
    mean (prog ν A z T') F = mean (prog ν A z T) fun r => F (r.1, update T' z (some r.1)) := by
  unfold prog
  rcases A z with _ | v
  · rcases k : T z with _ | w
    · simp only [Option.elim, ro_none ν k, ro_none ν ((h z m).trans k), mean_map]
    · have k' := (h z m).trans k
      simp only [Option.elim, ro_some ν k, ro_some ν k', mean_pure, ← k', update_eq_self]
  · simp only [Option.elim, mean_pure]
/-- Runs from tables that agree outside H are alike until a point of H is called. -/
theorem patch (p : Prog Z V α) {F' F : α × Table V → ℝ≥0∞} (h1 : ∀ r, F' r ≤ 1)
    (le : ∀ a U' U, Off H U' U → F' (a, U') ≤ F (a, U)) (hit : ∀ r, Hit H r.2 → 1 ≤ F r) (h : Off H T' T) :
    mean (lawWith (prog ν A) p T') F' ≤ mean (lawWith (prog ν A) p T) F := by
  induction p generalizing T T' with
  | ret a => simpa only [lawWith, mean_pure] using le a _ _ h
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b h
  | ask z k ih =>
    by_cases m : z ∈ H
    · refine (mean_le_one _ h1).trans ?_
      simp only [lawWith, mean_bind]
      exact le_mean _ fun r hr => le_mean _ fun x hx => hit x (hit_stays _ ⟨z, m, by simp [mem_prog hr]⟩ x hx)
    · simp only [lawWith, mean_bind]
      rw [prog_off m h]
      exact mean_mono _ fun r hr => ih r.1 (mem_prog hr ▸ h.update z r.1)
/-- The chance of a true result. -/
def val (ν : (z : Z) → PMF (V z)) (K : Prog Z V Prop) (T : Table V) : ℝ≥0∞ := mean (lawWith (ro ν) K T) fun r => ind r.1
/-- The chance that the table holds a point of H after the run. -/
def hits (ν : (z : Z) → PMF (V z)) (H : Set Z) (K : Prog Z V α) (T : Table V) : ℝ≥0∞ :=
  mean (lawWith (ro ν) K T) fun r => ind (Hit H r.2)
theorem val_le_one (K : Prog Z V Prop) (T : Table V) : val ν K T ≤ 1 := mean_ind_le_one _ _
theorem val_off (K : Prog Z V Prop) (h : Off H T' T) : val ν K T' ≤ val ν K T + hits ν H K T := by
  rw [val, val, hits, ← mean_add, ← prog_none]
  exact patch K (fun _ => ind_le_one _) (fun _ _ _ _ => le_self_add) (fun r k => (ind_pos k).ge.trans le_add_self) h
theorem one_le_hits (K : Prog Z V α) (h : Hit H T) : 1 ≤ hits ν H K T :=
  le_mean _ fun r hr => (ind_pos (hit_stays (A := fun _ => none) K h r hr)).ge
theorem prog_size {p : Prog Z V α} {n : ℕ} (hp : Law.Calls (fun _ => true) p n) (T : Table V) :
    ∀ r ∈ (lawWith (prog ν A) p T).support, Tab.size r.2 ≤ Tab.size T + n := by
  have := lawWith_grows (h := prog ν A) (μ := Tab.size) (k := 1)
    (fun x s r hr => by simpa [mem_prog hr] using Tab.size_update_le s x r.1) hp T
  simpa using this
/-- A program that does not call the points that o marks leaves them as they were. -/
theorem prog_keeps {o : Z → Bool} {p : Prog Z V α} (hp : Law.Calls o p 0) (T : Table V) :
    ∀ r ∈ (lawWith (prog ν A) p T).support, ∀ z, o z → r.2 z = T z := fun r hr => by
  obtain ⟨_, h⟩ := lawWith_inv_calls (h := prog ν A) (Inv := fun m U => m = 0 ∧ ∀ z, o z → U z = T z)
    (fun x s m a b r hr => ⟨by omega, fun z hz => by
      rw [mem_prog hr, update_of_ne, b.2 z hz]; rintro rfl; simp [hz, b.1] at a⟩) hp ⟨rfl, fun _ _ => rfl⟩ r hr
  exact h.2
/-- It runs alike under hosts that differ at such points alone. -/
theorem prog_congr {A' : Table V} {o : Z → Bool} (e : ∀ z, o z = false → A z = A' z) {p : Prog Z V α} (hp : Law.Calls o p 0)
    (T : Table V) : lawWith (prog ν A) p T = lawWith (prog ν A') p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact ext_mean fun F => by simp only [lawWith, mean_bind]; exact mean_congr _ fun b hb => by rw [ih b (hp b hb)]
  | ask z k ih =>
    have : o z = false := by have := hp.1; cases h : o z <;> simp_all
    simp only [lawWith, prog, e z this]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hp.2 r.1) r.2)
/-- The points of A are answered and not written down. -/
def mute (A : Table V) (z : Z) : Prog Z V (V z) := (A z).elim (call z) pure
theorem mute_le {o : Z → Bool} (ho : ∀ z, o z = false → A z = none ∨ z ∈ H) {p : Prog Z V α} (hp : Law.Calls o p 0)
    (hH : ∀ z ∈ H, A z ≠ none) {F' F : α × Table V → ℝ≥0∞} (le : ∀ a U' U, Off H U' U → F' (a, U') ≤ F (a, U)) (h : Off H T' T) :
    mean (lawWith (prog ν A) p T') F' ≤ mean (lawWith (ro ν) (p.via (mute A)) T) F := by
  induction p generalizing T T' with
  | ret a => simpa only [Prog.via, lawWith, mean_pure] using le a _ _ h
  | draw l k ih => simp only [Prog.via, lawWith, mean_bind]; exact mean_mono _ fun b hb => ih b (hp b hb) h
  | ask z k ih =>
    have hz : o z = false := by have := hp.1; cases h : o z <;> simp_all
    have hk : ∀ v, Law.Calls o (k v) 0 := fun v => by simpa using hp.2 v
    rcases e : A z with _ | v
    · have m : z ∉ H := fun m => hH z m e
      have : (Prog.ask z k).via (mute A) = .ask z fun v => (k v).via (mute A) := by simp only [Prog.via, mute, e]; rfl
      rw [this]
      simp only [lawWith, mean_bind]
      rw [prog_off m h]
      have : prog ν A z T = ro ν z T := by simp [prog, e]
      rw [this]
      exact mean_mono _ fun r hr => ih r.1 (hk _) ((mem_ro ν hr).1 ▸ h.update z r.1)
    · have m : z ∈ H := (ho z hz).resolve_left (by simp [e])
      have : (Prog.ask z k).via (mute A) = (k v).via (mute A) := by simp only [Prog.via, mute, e]; rfl
      rw [this]
      simp only [lawWith, mean_bind, prog, e, Option.elim, mean_pure]
      exact ih v (hk v) (h.left m _)

/-! ## Hidden sets -/
variable {R B : Type}
/-- A bound that holds given each value of a view holds. -/
theorem mean_by_view (μ : PMF R) (f : R → B) (Ψ : B → R → ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ a, mean μ (fun r => ind (f r = a) * Ψ a r) ≤ c * mean μ fun r => ind (f r = a)) :
    mean μ (fun r => Ψ (f r) r) ≤ c := by
  have key : ∀ Φ : B → R → ℝ≥0∞, mean μ (fun r => Φ (f r) r) = ∑' a, mean μ fun r => ind (f r = a) * Φ a r := fun Φ => by
    unfold mean; rw [ENNReal.tsum_comm]; congr 1; funext r; beta_reduce
    rw [ENNReal.tsum_mul_left, tsum_eq_single (f r) fun a ha => by rw [ind_neg (Ne.symm ha), zero_mul], ind_pos rfl, one_mul]
  have one := key fun _ _ => 1
  simp only [mean_const, mul_one] at one
  rw [key]
  exact (ENNReal.tsum_le_tsum h).trans (by rw [ENNReal.tsum_mul_left, ← one, mul_one])
/-- A table of N entries meets a drawn set with N times the chance of one point. -/
theorem mean_hit_le (μ : PMF R) (w : R → Prop) (H : R → Set Z) {c : ℝ≥0∞} (h : ∀ z, mean μ (fun r => ind (w r ∧ z ∈ H r)) ≤ c)
    {N : ℕ} (hT : Tab.size T ≤ N) : mean μ (fun r => ind (w r) * ind (Hit (H r) T)) ≤ N * c := by
  have hf : (Tab.dom T).Finite := Set.finite_of_encard_le_coe hT
  have hc : (hf.toFinset.card : ℝ≥0∞) ≤ N := by
    have : (hf.toFinset.card : ℕ∞) ≤ N := by rw [← hf.encard_eq_coe_toFinset_card]; exact hT
    exact_mod_cast (by exact_mod_cast this : hf.toFinset.card ≤ N)
  simp only [← ind_and]
  refine (mean_ind_mono μ (E' := fun r => ∃ z ∈ hf.toFinset, w r ∧ z ∈ H r)
    fun r _ ⟨a, z, b, c⟩ => ⟨z, hf.mem_toFinset.2 c, a, b⟩).trans ((mean_ind_exists_le _ _ _).trans ?_)
  refine (Finset.sum_le_sum fun z _ => h z).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
theorem named_le {D : Type} {Λ : Links V D} {k N : ℕ} (few : ∀ z, (Λ.names z).card ≤ k) (B : Finset D) (hT : Tab.size T ≤ N) :
    (Λ.named B T).encard ≤ (B.card + N * k : ℕ) := by
  have hf : (Tab.dom T).Finite := Set.finite_of_encard_le_coe hT
  have hc : hf.toFinset.card ≤ N := by
    have : (hf.toFinset.card : ℕ∞) ≤ N := by rwa [← hf.encard_eq_coe_toFinset_card]
    exact_mod_cast this
  have : Λ.named B T ⊆ ↑(B ∪ hf.toFinset.biUnion Λ.names) := by
    rintro d (m | ⟨x, a, m⟩)
    exacts [Finset.mem_union_left _ m, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hf.mem_toFinset.2 a, m⟩)]
  refine (Set.encard_le_encard this).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_biUnion_le_card_mul _ _ k fun z _ => few z).trans (Nat.mul_le_mul_right _ hc)) _)
/-- Calls outside H, whose results nobody reads, do not change the chance of a hit. -/
theorem hits_idle {o : Z → Bool} {p : Prog Z V α} (hp : Law.Calls o p 0) (H : α → Set Z) (hH : ∀ a, ∀ z ∈ H a, o z)
    (K : Prog Z V β) (T : Table V) : mean (lawWith (ro ν) p T) (fun r => hits ν (H r.1) K r.2) =
      mean (lawWith (ro ν) K T) fun b => mean (lawWith (ro ν) p b.2) fun r => ind (Hit (H r.1) b.2) := by
  rw [show (fun r : α × Table V => hits ν (H r.1) K r.2) = fun r => mean (lawWith (ro ν) K r.2) fun b => ind (Hit (H r.1) b.2)
    from rfl, swap ν p K T fun a _ U => ind (Hit (H a) U)]
  refine mean_congr _ fun b _ => mean_congr _ fun r hr => ind_congr (exists_congr fun z => and_congr_right fun m => ?_)
  rw [prog_keeps (A := fun _ => none) hp b.2 r hr z (hH _ z m)]
/-- A call at a point that U does not hold, on U laid over T. -/
theorem ro_or {U : Table V} {z : Z} (h : U z = none) (F : V z × Table V → ℝ≥0∞) :
    mean (ro ν z fun x => (U x).or (T x)) F = mean (ro ν z T) fun r => F (r.1, fun x => (U x).or (r.2 x)) := by
  have := prog_off (ν := ν) (A := fun _ => none) (H := {x | x ≠ z}) (z := z) (T := T) (T' := fun x => (U x).or (T x)) (by simp)
    (fun x m => by
      have : x = z := by simpa using m
      subst this; simp [h]) F
  rw [prog_none] at this
  refine this.trans (mean_congr _ fun r hr => congrArg F (Prod.ext rfl (funext fun x => ?_)))
  rw [(mem_ro ν hr).1]
  by_cases c : x = z
  · subst c; simp [h]
  · simp [update_of_ne c]
end Vrf.Rounds
