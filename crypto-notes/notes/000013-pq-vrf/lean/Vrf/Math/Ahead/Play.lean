import Vrf.Math.Ahead.Tables
import Common.Tools.Law
import Common.OracleGames.Proof.HidePlainTop
import Common.OracleGames.Proof.Chains
/-! Players against hosts that are plain functions of tables drawn ahead: the rule on hiding, unseen values, search. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Ahead
open Classical Common Common.Ahead Function Common.Subgaussian
open scoped ENNReal
section Val
variable {Q α β σ τ : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ)
theorem val_eq (g : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h g p s = mean (lawWith (fun x s => PMF.pure (h x s)) p s) fun u => g u.1 u.2 := by
  induction p generalizing s with
  | ret a => exact (mean_pure (a, s) fun u => g u.1 u.2).symm
  | draw p k ih => exact (mean_congr _ fun b _ => ih b s).trans (mean_bind ..).symm
  | ask x k ih => rw [val_ask, ih, lawWith, PMF.pure_bind]
theorem val_mono {g g' : α → σ → ℝ≥0∞} (e : ∀ a s, g a s ≤ g' a s) (p : Prog Q R α) (s : σ) : val h g p s ≤ val h g' p s := by
  simp only [val_eq]; exact mean_mono _ fun _ _ => e ..
theorem val_le {g : α → σ → ℝ≥0∞} {c : ℝ≥0∞} (e : ∀ a s, g a s ≤ c) (p : Prog Q R α) (s : σ) : val h g p s ≤ c := by
  simp only [val_eq]; exact mean_le _ fun _ _ => e ..
theorem val_add (g g' : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a s => g a s + g' a s) p s = val h g p s + val h g' p s := by simp only [val_eq, mean_add]
theorem val_mul (c : ℝ≥0∞) (g : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a s => c * g a s) p s = c * val h g p s := by simp only [val_eq, mean_mul]
theorem val_sum {ι : Type} (I : Finset ι) (g : ι → α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a s => ∑ i ∈ I, g i a s) p s = ∑ i ∈ I, val h (g i) p s := by simp only [val_eq, mean_sum]
theorem val_mean (ν : PMF β) (g : β → α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    (mean ν fun b => val h (g b) p s) = val h (fun a s => mean ν fun b => g b a s) p s := by
  simp only [val_eq]; exact mean_comm ..
variable {h}
/-- Two hosts that answer alike on related states. -/
theorem val_sim {h' : (x : Q) → τ → R x × τ} {r : σ → τ → Prop} {g : α → σ → ℝ≥0∞} {g' : α → τ → ℝ≥0∞}
    (hh : ∀ x s t, r s t → (h x s).1 = (h' x t).1 ∧ r (h x s).2 (h' x t).2) (hg : ∀ a s t, r s t → g a s ≤ g' a t)
    (p : Prog Q R α) {s t} (e : r s t) : val h g p s ≤ val h' g' p t := by
  induction p generalizing s t with
  | ret a => exact hg a s t e
  | draw p k ih => exact mean_mono _ fun b _ => ih b e
  | ask x k ih => rw [val_ask, val_ask, ← (hh x s t e).1]; exact ih _ (hh x s t e).2
/-- Hosts that agree as long as N holds give one value to a pay that needs N. -/
theorem val_unseen {h' : (x : Q) → σ → R x × σ} {N : σ → Prop} {g : α → σ → ℝ≥0∞} (back : ∀ x s, N (h x s).2 → N s)
    (same : ∀ x s, N (h x s).2 → h' x s = h x s) (p : Prog Q R α) (s : σ) :
    val h (fun a s => ind (N s) * g a s) p s ≤ val h' (fun a s => ind (N s) * g a s) p s := by
  have zero : ∀ (p : Prog Q R α) s, ¬ N s → val h (fun a s => ind (N s) * g a s) p s ≤ 0 := fun p s n =>
    (val_sim (h' := h) (r := fun s t => s = t ∧ ¬ N s) (g' := fun _ _ => 0) (fun x s t e => by
      obtain ⟨rfl, e⟩ := e; exact ⟨rfl, rfl, fun k => e (back _ _ k)⟩) (fun _ _ _ e => by simp [ind_neg e.2]) p ⟨rfl, n⟩).trans
      (val_le h (fun _ _ => le_rfl) p s)
  induction p generalizing s with
  | ret a => exact le_rfl
  | draw p k ih => exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    rw [val_ask, val_ask]
    by_cases n : N (h x s).2
    · rw [same x s n]; exact ih ..
    · exact (zero _ _ n).trans zero_le
variable {Z Y : Type} [Finite Z] [DecidableEq Z] [Finite Y] [Nonempty Y]
/-- **A guess at a value that was never read.** N z says that the value at z is unseen. -/
theorem guess [Fintype Z] (h : (Z → Y) → (x : Q) → σ → R x × σ) (N : Z → σ → Prop) (test : (Z → Y) → α → σ → Z → Y → Prop)
    {μ : ℝ≥0∞} (back : ∀ y z x s, N z (h y x s).2 → N z s) (same : ∀ y z v x s, N z (h y x s).2 → h (update y z v) x s = h y x s)
    (blind : ∀ y z v a s, N z s → test (update y z v) a s z = test y a s z)
    (rare : ∀ y a s, ∑ z, ind (N z s) * mean (U Y) (fun v => ind (test y a s z v)) ≤ μ) (p : Prog Q R α) (s : σ) :
    (mean (U (Z → Y)) fun y => val (h y) (fun a s => ind (∃ z, N z s ∧ test y a s z (y z))) p s) ≤ μ := by
  calc _ ≤ mean (U (Z → Y)) fun y => ∑ z, val (h y) (fun a s => ind (N z s) * ind (test y a s z (y z))) p s := by
        refine mean_mono _ fun y _ => ?_
        rw [← val_sum]
        refine val_mono _ (fun a s => ?_) p s
        simpa only [ind_and, Finset.mem_univ, true_and] using ind_exists_mem_le Finset.univ fun z => N z s ∧ test y a s z (y z)
    _ ≤ ∑ z, mean (U (Z → Y)) fun y => val (h y) (fun a s => ind (N z s) * mean (U Y) fun v => ind (test y a s z v)) p s := by
        rw [mean_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← U_update z]
        refine mean_mono _ fun y _ => ?_
        simp only [← mean_mul, ← val_mean, update_self]
        refine mean_mono _ fun v _ => le_trans (val_mono _ (fun a s => ?_) p s) (val_unseen (back _ z) (fun x s n => ?_) p s)
        · by_cases n : N z s
          · rw [blind y z v a s n]
          · simp [ind_neg n]
        · simpa using same (update y z v) z (y z) x s n
    _ ≤ μ := by
        rw [← mean_sum]
        refine mean_le _ fun y _ => ?_
        rw [← val_sum]; exact val_le _ (rare y) p s
end Val

variable {M P Y α σ Ω : Type} {R : M → Type}
abbrev Player (R : M → Type) (P Y α : Type) := Hide.Player R (fun _ : P => Y) α
/-- A host from its answers to messages and its present table. -/
def host (send : (x : M) → σ → R x × σ) (read : σ → P → Y) : (c : Hide.Call M P) → σ → c.Reply R (fun _ => Y) × σ
  | .send x, s => send x s
  | .ask p, s | .look p, s => (read s p, s)
/-- The rule on hiding for tables drawn ahead. -/
def Rule (D : Player R P Y α) (μ x e : ℝ) : Prop := ∀ (Ω σ : Type) (ν : PMF Ω) (s : σ) (send : Ω → (x : M) → σ → R x × σ)
  (read : Bool → Ω → σ → P → Y) (hit : Ω → σ → P → Prop) (out : Ω → α → σ → Prop) (b : ℝ), 0 ≤ b →
  (∀ ω s p, ¬ hit ω s p → read true ω s p = read false ω s p) →
  (∀ D' : Player R P Y (Option P),
    (mean ν fun ω => val (host (send ω) (read false ω)) (fun r s => ind (∃ p ∈ r, hit ω s p)) D' s) ≤ .ofReal μ) →
  (mean ν fun ω => val (host (send ω) (read false ω)) (fun r s => ind (out ω r s)) D s) ≤ .ofReal b →
  (mean ν fun ω => val (host (send ω) (read true ω)) (fun r s => ind (out ω r s)) D s) ≤ .ofReal ((√(b + e) + x) ^ 2)
theorem rule {D : Player R P Y α} {μ x e : ℝ} (hμ : 0 ≤ μ) (hD : Hide.Resists D μ x e) : Rule D μ x e := by
  intro Ω σ ν s send read hit out b hb same hid low
  let C : Hide.Host R (fun _ : P => Y) fun _ : Empty => Unit :=
    { σ := Ω × σ, ν := fun z => z.elim, start := (·, s) <$> sample ν, send := fun x u => pure ((send u.1 x u.2).map id (u.1, ·)),
      read := fun b u p => pure (read b u.1 u.2 p), hit := fun u p => pure (decide (hit u.1 u.2 p)) }
  have ch : ∀ {β : Type} b (D : Player R P Y β) (out : Ω → β → σ → Prop),
      Hide.chance C b D (fun r u => pure (decide (out u.1 r u.2))) =
      (mean ν fun ω => val (host (send ω) (read b ω)) (fun r s => ind (out ω r s)) D s).toReal := fun b D out => by
    refine congrArg ENNReal.toReal ((PMF.bind_apply ..).trans (mean_congr _ fun ω _ => ?_))
    show lazy C.ν ((D.serve (C.answer b) (ω, s)).bind _) _ true = _
    generalize s = t
    induction D generalizing t with
    | ret a => show PMF.pure _ true = ind _; by_cases e : out ω a t <;> simp [ind, e]
    | draw p k ih => exact (PMF.bind_apply ..).trans (mean_congr _ fun c _ => ih c t)
    | ask c k ih => rw [val_ask]; cases c <;> exact ih _ _
  have key := hD _ _ C (fun r u => pure (decide (out u.1 r u.2))) ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun g u p e => ?_⟩
    fun D' => ?_
  · rw [ch, ch] at key
    have fin : ∀ b, (mean ν fun ω => val (host (send ω) (read b ω)) (fun r s => ind (out ω r s)) D s) ≠ ⊤ := fun b =>
      mean_ne_top _ fun ω => val_le _ (fun _ _ => ind_le_one _) _ _
    refine ENNReal.le_ofReal_iff_toReal_le (fin _) (sq_nonneg _) |>.2 (chains.2.2.2 _ _ _ _ ENNReal.toReal_nonneg
      (chains.2.2.1 _ _ _ _ _ _ _ ?_ le_rfl key))
    exact add_le_add_left (ENNReal.toReal_le_of_le_ofReal hb low) _
  · have n : ¬ hit u.1 u.2 p := fun k => by
      have : PMF.pure (decide (hit u.1 u.2 p)) true = PMF.pure false true := congrArg (· true) e
      simp [k] at this
    show PMF.pure _ = PMF.pure _
    rw [same _ _ _ n]
  · have e : (fun (r : Option P) u => r.elim (pure false) (C.hit u)) =
        fun r (u : Ω × σ) => pure (@decide (∃ p ∈ r, hit u.1 u.2 p) (propDecidable _)) := by
      funext r u; cases r <;> simp [C]
    exact ((congrArg (Hide.chance C false D') e).trans (ch false D' fun ω r s => ∃ p ∈ r, hit ω s p)).trans_le
      (ENNReal.toReal_le_of_le_ofReal hμ (hid D'))

/-- **Search.** The host holds w and a table T. Only oracle calls read T where its rare set A is not empty, at one point each.
The event E needs a rare value at one of n points, which a table with no rare values names. -/
theorem search {W P' : Type} [Finite P'] [Finite Y] [Nonempty Y] {D : Player R P Y α} {μ x e : ℝ} (hD : Rule D μ x e)
    (hμ : 0 ≤ μ) (ω : PMF W) (s : σ) (A : W → P' → Set Y) (send : W → (P' → Y) → (x : M) → σ → R x × σ)
    (read : W → (P' → Y) → σ → P → Y) (π : W → σ → P → P') (E : W → (P' → Y) → α → σ → Prop)
    (pts : W → (P' → Y) → α → σ → List P') (n : ℕ) (small : ∀ w p, ∃ y, y ∉ A w p)
    (rare : ∀ w p, mean (U Y) (fun y => ind (y ∈ A w p)) ≤ .ofReal μ)
    (hs : ∀ w T T', (∀ p, A w p = ∅ → T p = T' p) → send w T = send w T')
    (hr : ∀ w T T' s p, (∀ p, A w p = ∅ → T p = T' p) → T (π w s p) = T' (π w s p) → read w T s p = read w T' s p)
    (hn : ∀ w T a s, (pts w T a s).length ≤ n)
    (hE : ∀ w T T' a s, (∀ p, T' p ∉ A w p) → (∀ p, A w p = ∅ ∨ p ∈ pts w T' a s → T p = T' p) → ¬ E w T a s) :
    (mean ω fun w => mean (U (P' → Y)) fun T => val (host (send w T) (read w T)) (fun a s => ind (E w T a s)) D s) ≤
      .ofReal ((√(n * μ + e) + x) ^ 2) := by
  have := Fintype.ofFinite P'
  let mix w (B T : P' → Y) p := if B p ∈ A w p then B p else T p
  let ν : PMF (W × (P' → Y) × (P' → Y)) :=
    ω.bind fun w => (pi fun p => other (A w p)).bind fun T => (U (P' → Y)).map fun B => (w, T, B)
  have em : ∀ w B T p, A w p = ∅ → mix w B T p = T p := fun w B T p e => if_neg (by simp [e])
  have pt : ∀ w p, (mean (U (P' → Y)) fun B => ind (B p ∈ A w p)) ≤ .ofReal μ := fun w p =>
    (U_eval p fun y => ind (y ∈ A w p)).trans_le (rare w p)
  have key := hD _ σ ν s (fun u => send u.1 u.2.1) (fun b u => read u.1 (if b then mix u.1 u.2.2 u.2.1 else u.2.1))
    (fun u s p => u.2.2 (π u.1 s p) ∈ A u.1 (π u.1 s p)) (fun u => E u.1 (mix u.1 u.2.2 u.2.1)) (n * μ) (by positivity)
    (fun u s p k => hr _ _ _ _ _ (em _ _ _) (if_neg k)) (fun D' => ?_) ?_
  · refine le_trans (le_of_eq ?_) key
    simp only [ν, mean_bind, mean_map, if_true]
    refine mean_congr _ fun w _ => ?_
    rw [← other_table (A w), mean_comm]
    exact mean_congr _ fun T _ => mean_congr _ fun B _ => by rw [hs w _ T (em w B T)]
  all_goals
    simp only [ν, mean_bind, mean_map, Bool.false_eq_true, if_false, val_mean]
    refine mean_le _ fun w _ => mean_le _ fun T hT => val_le _ (fun a s => ?_) _ _
  · cases a with
    | none => simp
    | some p => simpa using pt w _
  · calc _ ≤ mean (U (P' → Y)) fun B => ∑ p ∈ (pts w T a s).toFinset, ind (B p ∈ A w p) := by
          refine mean_mono _ fun B _ => le_trans (ind_mono fun k => ?_) (ind_exists_mem_le _ _)
          by_contra c
          refine hE w _ T a s (other_avoids (small w) hT) (fun p i => i.elim (em w B T p) fun i => if_neg fun j => c ?_) k
          exact ⟨p, List.mem_toFinset.2 i, j⟩
      _ ≤ _ := by
          rw [mean_sum, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => pt w p).trans ?_
          rw [nsmul_eq_mul]; gcongr
          exact (List.toFinset_card_le _).trans (hn ..)
end Vrf.Ahead
