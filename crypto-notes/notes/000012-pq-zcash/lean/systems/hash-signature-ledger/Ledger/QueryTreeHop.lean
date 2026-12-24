import Ledger.PrfAndPreimageGames
import Ledger.Averages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! The hop, on query trees -/
namespace KeyedHops
open Hide Finset Function
open scoped BigOperators
variable {X ν : Type} [DecidableEq X] [DecidableEq ν] {N : Nat}
theorem ind_nn (b) : 0 ≤ ind b := by cases b <;> simp [ind]
theorem ind_le (b) : ind b ≤ 1 := by cases b <;> simp [ind]
theorem ind_mono {a b : Bool} (h : a → b) : ind a ≤ ind b := by cases a <;> cases b <;> simp_all [ind]
theorem avg_fin (f : Nat → ℚ) : avg N f = 𝔼 v : Fin N, f v := by
  simp [avg, expect, Finset.sum_range, div_eq_inv_mul, NNRat.smul_def]
theorem resample [Fintype ν] (hN : 0 < N) (c : ν) (g : (ν → Fin N) → ℚ) :
    𝔼 ρ, g ρ = 𝔼 v : Fin N, 𝔼 ρ, g (update ρ c v) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let s : Fin N × (ν → Fin N) → Fin N × (ν → Fin N) := fun x => (x.2 c, update x.2 c x.1)
  have inv : Involutive s := fun x => by simp [s]
  rw [← expect_product' , univ_product_univ]
  have := Fintype.expect_bijective s inv.bijective (fun x => g (s x).2) (fun x => g x.2) fun _ => rfl
  rw [this, ← univ_product_univ, expect_product' univ univ fun _ a => g a]
  simp
theorem coord [Fintype ν] (hN : 0 < N) (c : ν) (g : Nat → ℚ) : 𝔼 ρ : ν → Fin N, g (ρ c) = avg N g := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [resample hN c, avg_fin]; simp

def Qt.run (a : ν → X → Nat) (g : Nat → Bool) (ρ : ν → Nat) : Qt ν X → Bool
  | .ret b => b | .call c x k => (k (a c x)).run a g ρ | .test w k => g w || k.run a g ρ
  | .read c k => (k (ρ c)).run a g ρ
theorem Qt.run_mono {a ρ} {g g' : Nat → Bool} (h : ∀ w, g w → g' w) : ∀ q : Qt ν X, q.run a g ρ → q.run a g' ρ
  | .ret _ => id
  | .call _ _ k => (k _).run_mono h
  | .read _ k => (k _).run_mono h
  | .test w k => by simp only [Qt.run, Bool.or_eq_true]; exact Or.imp (h w) (k.run_mono h)
theorem Qt.dist_run (f : X → Nat) (g ρ) : ∀ q : Qt ν X, (q.dist g ρ).run f = q.run (fun _ => f) g ρ
  | .ret _ => rfl
  | .call _ _ k => (k _).dist_run f g ρ
  | .read _ k => (k _).dist_run f g ρ
  | .test w k => by cases h : g w <;> simp [Qt.dist, Qt.run, h, Dist.run, k.dist_run f g]
theorem lazy_nn (hN : 0 < N) : ∀ (D : Dist X) T, 0 ≤ D.lazy N T
  | .ret _, _ => ind_nn _
  | .ask x k, T => by
    simp only [Dist.lazy]; split
    · exact lazy_nn hN _ _
    · rw [← avg_const hN 0]; exact avg_mono fun v _ => lazy_nn hN _ _
abbrev Log (ν X : Type) := List (ν × Option X × Nat)
def ov : Log ν X → (ν → Nat) → ν → Nat | [], ρ => ρ | e :: l, ρ => update (ov l ρ) e.1 e.2.2
def tab : Log ν X → X → Option Nat
  | [] => fun _ => none | (_, none, _) :: l => tab l | (_, some x, v) :: l => update (tab l) x (some v)
def rds (l : Log ν X) : Log ν X := l.filter (·.2.1.isNone)
theorem ov_get {c v ρ} : ∀ l : Log ν X, (∀ e ∈ l, e.1 = c → e.2.2 = v) → (∃ e ∈ l, e.1 = c) → ov l ρ c = v
  | e :: l, h, g => by
    by_cases a : e.1 = c
    · simp [ov, a, h e (by simp) a]
    · simpa [ov, Ne.symm a] using ov_get l (fun e m => h e (by simp [m])) (by simpa [a] using g)
theorem tab_get {x} : ∀ l : Log ν X, (∀ v, tab l x = some v → ∃ e ∈ l, e.2 = (some x, v)) ∧
    (tab l x = none → ∀ e ∈ l, e.2.1 ≠ some x)
  | [] => by simp [tab]
  | (c, none, u) :: l => by simpa [tab] using tab_get l
  | (c, some y, u) :: l => by
    by_cases h : x = y
    · simp [tab, h]
    · simpa [tab, h, Ne.symm h] using tab_get l
theorem ov_upd {c v ρ} : ∀ l : Log ν X, (∀ e ∈ l, e.1 ≠ c) → ov l (update ρ c v) = update (ov l ρ) c v
  | [], _ => rfl
  | e :: l, h => by
    rw [ov, ov, ov_upd l fun e m => h e (by simp [m]), update_comm (h e (by simp))]
theorem coe_upd (ρ : ν → Fin N) (c v) :
    (fun c' => ((update ρ c v c' : Fin N) : Nat)) = update (fun c => (ρ c : Nat)) c v := by
  ext c'; by_cases h : c' = c <;> simp [h]
theorem add_le {ι} [Fintype ι] [Nonempty ι] {f g : ι → ℚ} {c} (h : ∀ i, f i ≤ g i + c) : 𝔼 i, f i ≤ (𝔼 i, g i) + c := by
  rw [← expect_const (s := (univ : Finset ι)) univ_nonempty c, ← expect_add_distrib]
  exact expect_le_expect fun v _ => h v
theorem up {α β : Type} [DecidableEq α] {f : α → β} {a b} (h : f a = b) : update f a b = f := h ▸ update_eq_self ..
theorem ideal_le [Fintype ν] (hN : 0 < N) (G : Nat → Nat) (x₀ : X) (q : Qt ν X) : ∀ Q l, q.Ok x₀ Q l →
    (∀ e ∈ l, ∀ e' ∈ l, e.1 = e'.1 → e.2.2 = e'.2.2) →
    (𝔼 ρ : ν → Fin N, avg N fun y =>
      (q.dist (fun w => G w = y) (ov (rds l) fun c => ρ c)).lazy N (update (tab l) x₀ (some y))) ≤
      (𝔼 ρ : ν → Fin N, ind (q.run (fun c _ => ov l (fun c => ρ c) c) (fun _ => false) (ov l fun c => ρ c)))
        + Q / N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have fn : ∀ {l : Log ν X} {c x v}, (∀ e ∈ l, ∀ e' ∈ l, e.1 = e'.1 → e.2.2 = e'.2.2) →
      (∀ e ∈ l, e.1 = c → e.2.2 = v) → ∀ e ∈ (c, x, v) :: l, ∀ e' ∈ (c, x, v) :: l,
      e.1 = e'.1 → e.2.2 = e'.2.2 := by
    intro l c x v f h e m e' m' r
    rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
    exacts [rfl, (h _ m' r.symm).symm, h _ m r, f _ m _ m' r]
  induction q with
  | ret b => intro Q l _ _; simp [Qt.dist, Dist.lazy, Qt.run, avg_const hN]; positivity
  | test w k ih =>
    intro Q l ok f
    obtain ⟨Q, rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by have := ok.1; omega⟩
    have a := ih Q l ok.2 f
    have b := avg_mem (N := N) {G w}
    refine (add_le (c := 1 / N) fun ρ => (avg_mono fun y _ => ?_).trans
      ((avg_add _ _).le.trans (add_le_add le_rfl (by simpa using b)))).trans
      ((add_le_add a le_rfl).trans (le_of_eq ?_))
    · by_cases h : G w = y
      · simpa [Qt.dist, h, Dist.lazy, ind] using lazy_nn hN _ _
      · simp [Qt.dist, h, Ne.symm h]
    · simp only [Qt.run, Bool.false_or]; push_cast; ring
  | call c x k ih =>
    intro Q l ⟨ne, bij, ok⟩ f
    simp only [Qt.dist, Dist.lazy, Qt.run, update_of_ne ne]
    cases s : tab l x with
    | some v =>
      obtain ⟨e, m, r⟩ := (tab_get l).1 v s
      have r1 := (bij e m).2 (by rw [r])
      have h := fun e' m' (r' : e'.1 = c) => (f e' m' e m (r'.trans r1.symm)).trans (show e.2.2 = v by rw [r])
      have t := fun ρ => ov_get (ρ := ρ) l h ⟨e, m, r1⟩
      have := ih _ Q _ (ok _ h) (fn f h)
      simpa only [tab, ov, rds, List.filter_cons, Option.isNone_some, Bool.false_eq_true, if_false, up s, fun ρ => up (t ρ), t] using this
    | none =>
      have t : ∀ e ∈ l, e.1 ≠ c := fun e m r => (tab_get l).2 s e m ((bij e m).1 r)
      simp only []
      rw [resample hN c fun ρ => ind _, expect_congr rfl fun ρ _ => (avg_comm _).trans (avg_fin _), expect_comm]
      refine add_le fun v => ?_
      have h : ∀ e ∈ l, e.1 = c → e.2.2 = v := fun e m r => absurd r (t e m)
      have := ih v Q _ (ok _ h) (fn f h)
      simpa only [tab, ov, rds, List.filter_cons, Option.isNone_some, Bool.false_eq_true, if_false,
        update_comm ne, coe_upd, ov_upd l t, update_self] using this
  | read c k ih =>
    intro Q l ⟨rd, ok⟩ f
    simp only [Qt.dist, Qt.run]
    by_cases s : ∃ e ∈ l, e.1 = c
    · obtain ⟨e, m, r⟩ := s
      have h := fun e' m' (r' : e'.1 = c) => f e' m' e m (r'.trans r.symm)
      have t := fun ρ => ov_get (ρ := ρ) l h ⟨e, m, r⟩
      have t' := fun ρ => ov_get (ρ := ρ) (rds l) (fun e m => h e (List.mem_filter.1 m).1)
        ⟨e, List.mem_filter.2 ⟨m, by simp [rd e m r]⟩, r⟩
      have := ih _ Q _ (ok _ h) (fn f h)
      rw [show rds ((c, none, e.2.2) :: l) = (c, none, e.2.2) :: rds l from rfl] at this
      simpa only [tab, ov, fun ρ => up (t ρ), fun ρ => up (t' ρ), t, t'] using this
    · have t : ∀ e ∈ l, e.1 ≠ c := fun e m r => s ⟨e, m, r⟩
      rw [resample hN c fun ρ => ind _, resample hN c]
      refine add_le fun v => ?_
      have h : ∀ e ∈ l, e.1 = c → e.2.2 = v := fun e m r => absurd r (t e m)
      have := ih v Q _ (ok _ h) (fn f h)
      rw [show rds ((c, none, (v : Nat)) :: l) = (c, none, (v : Nat)) :: rds l from rfl] at this
      simpa only [tab, ov, coe_upd, ov_upd l t, update_self,
        ov_upd (rds l) fun e m => t e (List.mem_filter.1 m).1] using this
theorem Qt.noUse {a a' g g' ρ} : ∀ q : Qt ν X, q.NoUse → q.run a g ρ = q.run a' g' ρ
  | .ret _, _ => rfl | .read _ k, h => (k _).noUse (h _)
theorem Qt.noRead {a g ρ K r} : ∀ q : Qt ν X, q.NoRead K → q.run a g (update ρ K r) = q.run a g ρ
  | .ret _, _ => rfl
  | .read c k, h => by simp only [Qt.run, update_of_ne h.1, (k _).noRead (h.2 _)]
  | .call _ _ k, h => (k _).noRead (h _)
  | .test _ k, h => by simp only [Qt.run, k.noRead h]
theorem Qt.sep (hN : 0 < N) {a : Nat → ν → X → Nat} {g : Nat → Nat → Bool} {ρ K} (q : Qt ν X) (h : q.Sep K) :
    avg N (fun k => ind (q.run (a k) (g k) (update ρ K k))) =
      avg N fun r => avg N fun k => ind (q.run (a k) (g k) (update ρ K r)) := by
  induction q with
  | read c k ih =>
    by_cases e : c = K
    · refine avg_congr fun r _ => (avg_const hN _).symm.trans (avg_congr fun _ _ => congrArg ind ?_)
      exact Qt.noUse (.read c k) fun v => by simpa [e] using h v
    · simp only [Qt.run, update_of_ne e]; exact ih _ (by simpa [e] using h _)
  | _ => simp only [Qt.noRead _ h, avg_const hN]
/-- one hop: the key is tested and called, against outputs by name -/
theorem Qt.hop [Fintype ν] (hN : 0 < N) (F : Nat → X → Nat) (x₀ : X) (q : Qt ν X) {Q} (ok : q.Ok x₀ Q []) :
    (𝔼 ρ : ν → Fin N, avg N fun k => ind (q.run (fun _ => F k) (· = k) fun c => ρ c)) ≤
      (𝔼 ρ : ν → Fin N, ind (q.run (fun c _ => ρ c) (fun _ => false) fun c => ρ c)) + Q / N +
      𝔼 ρ : ν → Fin N, adv N F (.ask x₀ fun y => q.dist (fun w => F w x₀ = y) fun c => ρ c) := by
  have a := ideal_le hN (F · x₀) x₀ q Q [] ok (by simp)
  have b : (𝔼 ρ : ν → Fin N, avg N fun k => ind (q.run (fun _ => F k) (· = k) fun c => ρ c)) ≤ 𝔼 ρ : ν → Fin N,
      avg N fun k => ind ((Dist.ask x₀ fun y => q.dist (fun w => F w x₀ = y) fun c => ρ c).run (F k)) :=
    expect_le_expect fun ρ _ => avg_mono fun k _ => ind_mono (by
      rw [Dist.run, Qt.dist_run]; exact Qt.run_mono (fun w h => by simp_all) q)
  simp only [adv, Dist.lazy, tab, ov, rds, List.filter_nil, expect_sub_distrib] at a ⊢; linarith
end KeyedHops
