import Vrf.Math.Streams.Swap
import Common.Tools.Law
import Common.Hops.Proof.LawVia
/-! # A random oracle read in groups, and tries on fresh points

Each point z has a group and a place in it. An oracle that answers a group by a whole cell serves the points, and the law
of every program stays. -/
noncomputable section
namespace Vrf.Regroup
open Classical Common Function
open scoped ENNReal
variable {Z G C S α : Type} [Fintype S] [Nonempty S] [Fintype (C → S)]

/-- One place of a uniform cell may be drawn anew. -/
theorem mean_update (i : C) (F : (C → S) → ℝ≥0∞) :
    mean (unif (C → S)) F = mean (unif S) fun v => mean (unif (C → S)) fun c => F (update c i v) := by
  rw [mean_comm]
  exact (Streams.Swap.ofLens (fun c : C → S => c i) (fun c v => update c i v) (by simp) (by simp) (by simp)).mean_fill F

variable (loc : Z → G × C)
/-- The table T, with the empty points of the group g filled from the cell c. -/
def overlay (T : Z → Option S) (g : G) (c : C → S) : Z → Option S :=
  fun z => if (loc z).1 = g then some ((T z).getD (c (loc z).2)) else T z
/-- A group may be drawn ahead. -/
theorem lazy_overlay (inj : Injective loc) (g : G) (p : Prog Z (fun _ => S) α) (T : Z → Option S) (φ : α → ℝ≥0∞) :
    mean (lazy (fun _ => unif S) p T) φ = mean (unif (C → S)) fun c => mean (lazy (fun _ => unif S) p (overlay loc T g c)) φ := by
  induction p generalizing T with
  | ret a => simp [lazy]
  | draw l k ih => simp only [lazy, mean_bind]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T)
  | ask z k ih =>
    rcases e : T z with _ | v
    · by_cases h : (loc z).1 = g
      · have e' c : overlay loc T g c z = some (c (loc z).2) := by simp [overlay, h, e]
        simp only [lazy, e, e', mean_bind]
        rw [mean_update (loc z).2]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun c => ?_)))
        rw [update_self]; congr 2; funext y
        by_cases hy : y = z
        · subst hy; simp [overlay, h, e]
        · simp only [overlay, update_of_ne hy]
          split_ifs with h'
          · rw [update_of_ne fun u => hy (inj (Prod.ext (h'.trans h.symm) u))]
          · rfl
      · have e' c : overlay loc T g c z = none := by simp [overlay, h, e]
        simp only [lazy, e, e', mean_bind]
        rw [mean_comm]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun c => ?_)))
        congr 2; funext y
        by_cases hy : y = z
        · subst hy; simp [overlay, h]
        · simp only [overlay, update_of_ne hy]
    · have e' c : overlay loc T g c z = some v := by simp [overlay, e]
      simp only [lazy, e, e']; exact ih v T

variable (T₀ : Z → Option S)
/-- The answer at z: from the table T₀, or else from one call of z's group. -/
def read (z : Z) : Prog G (fun _ => C → S) S := (T₀ z).elim ((· (loc z).2) <$> call (loc z).1) pure
/-- The table of points that a table of cells gives. -/
def whole (g : G → C → S) (z : Z) : S := (T₀ z).getD (g (loc z).1 (loc z).2)
def flat (T : G → Option (C → S)) (z : Z) : Option S := (T₀ z).or ((T (loc z).1).map (· (loc z).2))
theorem lazy_flat (inj : Injective loc) (p : Prog Z (fun _ => S) α) (T : G → Option (C → S)) (φ : α → ℝ≥0∞) :
    mean (lazy (fun _ => unif S) p (flat loc T₀ T)) φ = mean (lazy (fun _ => unif (C → S)) (p.via (read loc T₀)) T) φ := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, lazy, mean_bind]; exact congrArg _ (funext fun b => ih b T)
  | ask z k ih =>
    rcases e₀ : T₀ z with _ | v
    · have r : (Prog.ask z k).via (read loc T₀) = .ask (loc z).1 fun c => (k (c (loc z).2)).via (read loc T₀) := by
        simp only [Prog.via, read, e₀]; rfl
      rw [r]
      rcases e : T (loc z).1 with _ | c
      · rw [lazy_overlay loc inj (loc z).1]
        simp only [lazy, e, mean_bind]
        refine congrArg _ (funext fun c => ?_)
        have o : overlay loc (flat loc T₀ T) (loc z).1 c = flat loc T₀ (update T (loc z).1 (some c)) := by
          funext y
          by_cases h : (loc y).1 = (loc z).1
          · simp only [overlay, flat, h, e, if_true, update_self]; cases T₀ y <;> rfl
          · simp only [overlay, flat, h, if_false, update_of_ne h]
        have e' : flat loc T₀ (update T (loc z).1 (some c)) z = some (c (loc z).2) := by simp [flat, e₀]
        simp only [o, e']; exact ih _ _
      · have e' : flat loc T₀ T z = some (c (loc z).2) := by simp [flat, e₀, e]
        simp only [lazy, e, e']; exact ih _ _
    · have r : (Prog.ask z k).via (read loc T₀) = (k v).via (read loc T₀) := by simp only [Prog.via, read, e₀]; rfl
      have e' : flat loc T₀ T z = some v := by simp [flat, e₀]
      simp only [r, lazy, e']; exact ih _ _
/-- **Regrouping.** -/
theorem lazy_eq (inj : Injective loc) (p : Prog Z (fun _ => S) α) :
    lazy (fun _ => unif S) p T₀ = (Env.random fun _ : G => unif (C → S)).law (p.via (read loc T₀)) := ext_mean fun φ => by
  rw [Env.law_random, ← lazy_flat loc T₀ inj]; congr 2; funext z; simp [flat]
omit [Fintype S] [Nonempty S] [Fintype (C → S)] in
theorem fixed_read (g : G → C → S) (p : Prog Z (fun _ => S) α) :
    fixed (V := fun _ => C → S) g (p.via (read loc T₀)) = fixed (whole loc T₀ g) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih =>
    rw [fixed, ← ih, whole, Prog.via, read]
    cases T₀ z <;> rfl

/-! ## Distinct new points -/
omit [Fintype S] [Nonempty S] [Fintype (C → S)] in
theorem lazy_each_le {β : Type} (μ : PMF S) {n : ℕ} {pt : Fin n → Z} (inj : Injective pt) {T : Z → Option S} (new : ∀ i, T (pt i) = none)
    (f : (Fin n → S) → Prog Z (fun _ => S) β) (φ : β → ℝ≥0∞) (ψ : (Fin n → S) → ℝ≥0∞)
    (h : ∀ v T', (∀ i, T' (pt i) = some (v i)) → (∀ z, (∀ i, z ≠ pt i) → T' z = T z) → mean (lazy (fun _ => μ) (f v) T') φ ≤ ψ v) :
    mean (lazy (fun _ => μ) (each n (fun i => call (pt i)) >>= f) T) φ ≤ mean (each n fun _ => μ) ψ := by
  induction n generalizing T with
  | zero => exact (h _ T (fun i => i.elim0) fun _ _ => rfl).trans (mean_pure' _ _).ge
  | succ n ih =>
    have r : each (n + 1) (fun i => call (pt i)) >>= f =
        .ask (pt 0) fun a => each n (fun i => call (pt i.succ)) >>= fun v => f (Fin.cons a v) := by
      exact congrArg (Prog.ask (pt 0)) (funext fun a =>
        Law.bind_assoc (each n fun i => (call (pt i.succ) : Prog Z (fun _ => S) S)) (fun v => pure (Fin.cons (α := fun _ => S) a v)) f)
    rw [r, each_cons]
    simp only [lazy, new 0, mean_bind, mean_map]
    refine mean_mono _ fun a _ => ih (inj.comp (Fin.succ_injective n)) (fun i => ?_) _ _ fun v T' h₁ h₂ => h _ T' (fun i => ?_) fun z hz => ?_
    · exact (update_of_ne (inj.ne (Fin.succ_ne_zero i)) ..).trans (new _)
    · refine i.cases ?_ h₁
      rw [h₂ _ fun j => inj.ne (Fin.succ_ne_zero j).symm, update_self]; rfl
    · rw [h₂ z fun j => hz _, update_of_ne (hz 0)]

/-! ## Tries -/
/-- The cell c under the table T. -/
def under (T : C → Option S) (c : C → S) (z : C) : S := (T z).getD (c z)
omit [Fintype S] [Nonempty S] [Fintype (C → S)] in
theorem under_update {T : C → Option S} {i : C} (h : T i = none) (c : C → S) (v : S) :
    under T (update c i v) = under (update T i (some v)) c := funext fun z => by
  by_cases e : z = i
  · subst e; simp [under, h]
  · simp [under, update_of_ne e]
/-- Try number a reads s at its own point and then the answer at the point that s names. If the chance of a failure on a new
answer and the chance of naming one of M points add to at most β, then n tries all fail with a chance at most β^n. -/
theorem tries {pt : ℕ → C} {next : S → C} {ok : S → S → Prop} {β : ℝ≥0∞} {M : ℕ} (ne : ∀ a s, pt a ≠ next s)
    (hβ : ∀ U : Finset C, U.card ≤ M → mean (unif S) (fun s => ind (next s ∈ U)) +
      mean (unif S) (fun s => mean (unif S) fun v => ind (¬ ok s v)) ≤ β)
    (l : List ℕ) (nd : (l.map pt).Nodup) (T : C → Option S) (U : Finset C) (hU : ∀ z ∉ U, T z = none)
    (new : ∀ a ∈ l, T (pt a) = none) (room : U.card + 2 * l.length ≤ M) :
    mean (unif (C → S)) (fun c => ind (∀ a ∈ l, ¬ ok (under T c (pt a)) (under T c (next (under T c (pt a)))))) ≤ β ^ l.length := by
  induction l generalizing T U with
  | nil => exact (mean_ind_le_one ..).trans_eq (pow_zero _).symm
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.length_cons] at room
    have step {T : C → Option S} {U : Finset C} (hU : ∀ z ∉ U, T z = none) (i v) : ∀ z ∉ insert i U, update T i (some v) z = none :=
      fun z hz => by rw [Finset.mem_insert, not_or] at hz; rw [update_of_ne hz.1, hU z hz.2]
    rw [mean_update (pt a), List.length_cons, pow_succ']
    refine le_trans (mean_mono _ fun s _ => ?_) ((mean_mul_const ..).trans_le (mul_le_mul_left ((mean_add ..).trans_le (hβ U (by omega))) _))
    have n₁ : ∀ b ∈ l, update T (pt a) (some s) (pt b) = none := fun b hb => by
      rw [update_of_ne fun e : pt b = pt a => nd.1 (e ▸ List.mem_map_of_mem hb), new b (List.mem_cons_of_mem _ hb)]
    have c₁ := Finset.card_insert_le (pt a) U
    have e₁ c : under (update T (pt a) (some s)) c (pt a) = s := by simp [under]
    simp only [under_update (new a List.mem_cons_self), List.forall_mem_cons, e₁]
    by_cases h : next s ∈ U
    · refine ((mean_ind_mono _ fun c _ => And.right).trans (ih nd.2 _ _ (step hU _ s) n₁ (by omega))).trans ?_
      rw [ind_pos h]; exact le_mul_of_one_le_left' le_self_add
    · have n₂ : update T (pt a) (some s) (next s) = none := by rw [update_of_ne (ne a s).symm, hU _ h]
      rw [ind_neg h, zero_add, mean_update (next s), ← mean_mul_const]
      refine mean_mono _ fun v _ => ?_
      have e₂ c : under (update (update T (pt a) (some s)) (next s) (some v)) c (next s) = v := by simp [under]
      simp only [under_update n₂, e₂, ind_and, mean_mul]
      refine mul_le_mul_right (ih nd.2 _ _ (step (step hU _ s) _ v) (fun b hb => ?_) ?_) _
      · rw [update_of_ne (ne b s), n₁ b hb]
      · have := Finset.card_insert_le (next s) (insert (pt a) U); omega
end Vrf.Regroup
