import Vrf.Core.Statement.Work
import Vrf.Vole.Proof.Val
/-! # Rare digests

Each key h has a test `bad h` that reads points of its own and comes out true with chance at most ε. A program that
makes q calls, and then works its way to a key with no call to such points, meets a true test with chance at most (q + 1) ε. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Function
open scoped ENNReal
variable {Z α H : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The chance that p returns a true proposition, from the table T. -/
def odds (p : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p T) fun r => ind r.1
theorem odds_step (p : Prog Z V Prop) (z : Z) (T : Tab V) : mean (ro ν z T) (fun r => odds ν p r.2) = odds ν p T := by
  cases h : T z with
  | some v => rw [ro_some ν h, mean_pure]
  | none => rw [ro_none ν h, mean_map]; exact (ro_early ν z p T h fun _ _ _ => rfl).symm
theorem odds_run (p : Prog Z V Prop) (r : Prog Z V α) (T : Tab V) :
    mean (lawWith (ro ν) r T) (fun y => odds ν p y.2) ≤ odds ν p T :=
  mean_lawWith_le_potential (fun z T => (odds_step ν p z T).le) r T
theorem odds_local {o : Z → Bool} {p : Prog Z V Prop} (hp : p.Calls o 0) {T T' : Tab V} (e : ∀ z, o z = false → T z = T' z) :
    odds ν p T = odds ν p T' := by
  induction p generalizing T T' with
  | ret a => simp [odds, lawWith]
  | draw l k ih => simp only [odds, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b (hp b) e
  | ask z k ih =>
    have hz : o z = false := by simpa using hp.1
    have hk : ∀ v, (k v).Calls o 0 := fun v => by simpa using hp.2 v
    simp only [odds, lawWith, mean_bind]
    cases h : T z with
    | some v => rw [ro_some ν h, ro_some ν (e z hz ▸ h), mean_pure, mean_pure]; exact ih v (hk v) e
    | none =>
      rw [ro_none ν h, ro_none ν (e z hz ▸ h), mean_map, mean_map]
      refine mean_congr _ fun v _ => ih v (hk v) fun y hy => ?_
      by_cases c : y = z
      · subst c; simp
      · simp [update_of_ne c, e y hy]
theorem odds_one {p : Prog Z V Prop} {T : Tab V} (hp : NoDraw p) (h : ∀ g, Extends g T → val g p) : 1 ≤ odds ν p T :=
  le_mean _ fun r hr => by
    obtain ⟨g, e⟩ := exists_extends ν r.2
    rw [eq_val_of_ro ν hp hr e, ind_pos (h g (mem_fixed_of_ro ν hr e).1)]

theorem ro_keeps_marked {o : Z → Bool} {p : Prog Z V α} (hp : p.Calls o 0) {T : Tab V} {r}
    (hr : r ∈ (lawWith (ro ν) p T).support) (z : Z) (hz : o z = true) : r.2 z = T z := by
  induction p generalizing T with
  | ret a => obtain rfl : r = (a, T) := by simpa [lawWith] using hr
             rfl
  | draw l k ih => obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) h
  | ask y k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hy : o y = false := by simpa using hp.1
    rw [ih _ (by simpa using hp.2 _) h, (mem_ro ν hb).1, update_of_ne fun e => by simp_all]

/-! ## All tests of a list -/
section All
variable {ι : Type} (t : ι → Prog Z V Prop)
def allOf : List ι → Prog Z V Prop
  | [] => pure True
  | i :: l => do let a ← t i; (a ∧ ·) <$> allOf l
theorem val_allOf (g : (z : Z) → V z) (l : List ι) : val g (allOf t l) ↔ ∀ i ∈ l, val g (t i) := by
  induction l <;> simp [allOf, *]
variable {t}
theorem noDraw_allOf (h : ∀ i, NoDraw (t i)) : ∀ l, NoDraw (allOf t l)
  | [] => trivial
  | i :: l => noDraw_bind (h i) fun _ => noDraw_map _ (noDraw_allOf h l)
theorem calls_allOf {o : Z → Bool} : ∀ {l}, (∀ i ∈ l, (t i).Calls o 0) → (allOf t l).Calls o 0
  | [], _ => trivial
  | i :: _, h => (h i (by simp)).bind (b := 0) fun _ => (calls_allOf fun j hj => h j (by simp [hj])).map
/-- Tests on points of their own are independent. -/
theorem odds_allOf (tag : Z → Option ι) (loc : ∀ i, (t i).Calls (fun z => tag z ≠ some i) 0) {l : List ι} (hl : l.Nodup) (T : Tab V) :
    odds ν (allOf t l) T = (l.map fun i => odds ν (t i) T).prod := by
  induction l with
  | nil => simp [odds, allOf, lawWith]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ← ih hl.2, odds, allOf, mean_lawWith_seq, odds, ← mean_mul_const]
    refine mean_congr _ fun r hr => ?_
    simp only [mean_lawWith_map, ind_and, mean_mul]
    congr 1
    refine odds_local ν (o := fun z => tag z = some i) (calls_allOf fun j hj => (loc j).of_le fun z hz => ?_)
      fun z hz => ro_keeps_marked ν (loc i) hr z (by simpa using hz)
    have : tag z = some i := by simpa using hz
    simpa [this] using fun e : i = j => hl.1 (e ▸ hj)
end All

variable (own : Z → Option H) (bad : H → Prog Z V Prop)
/-- The chances of the tests at all keys that were touched. -/
def load (T : Tab V) : ℝ≥0∞ := ∑' h, if ∃ z, own z = some h ∧ T z ≠ none then odds ν (bad h) T else 0
variable {own bad} {ε : ℝ≥0∞} (loc : ∀ h, (bad h).Calls (fun z => own z ≠ some h) 0) (rare : ∀ h, odds ν (bad h) (fun _ => none) ≤ ε)
include loc rare
theorem odds_le_load (h : H) (T : Tab V) : odds ν (bad h) T ≤
    (if ∃ z, own z = some h ∧ T z ≠ none then odds ν (bad h) T else 0) + ε := by
  split
  · exact le_self_add
  · next c =>
    rw [zero_add, odds_local ν (loc h) (T' := fun _ => none) fun z hz => by_contra fun n => c ⟨z, by simpa using hz, n⟩]
    exact rare h
theorem load_step (z : Z) (T : Tab V) :
    mean (ro ν z T) (fun r => load ν own bad r.2) ≤ load ν own bad T + (own z).isSome.toNat * ε := by
  have : ((own z).isSome.toNat * ε : ℝ≥0∞) = ∑' h, if own z = some h then ε else 0 := by
    cases own z with
    | none => simp
    | some h => rw [tsum_eq_single h fun _ n => if_neg fun e => n (Option.some.inj e).symm]; simp
  rw [this, load, ← ENNReal.tsum_add]
  simp only [load, mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun h => ?_
  have top : mean (ro ν z T) (fun r => if ∃ y, own y = some h ∧ r.2 y ≠ none then odds ν (bad h) r.2 else 0) ≤ odds ν (bad h) T :=
    (mean_mono _ fun r _ => by split <;> simp).trans (odds_step ν _ z T).le
  by_cases c : own z = some h
  · rw [if_pos c]; exact top.trans (odds_le_load ν loc rare h T)
  · rw [if_neg c, add_zero]
    split
    · exact top
    · next n =>
      refine mean_le _ fun r hr => (if_neg fun ⟨y, hy, e⟩ => n ⟨y, hy, ?_⟩).le
      rwa [(mem_ro ν hr).1, update_of_ne fun e' : y = z => c (e' ▸ hy)] at e
/-- From the table T, a run with no call to owned points ends at a key whose test has this chance in the mean. -/
theorem odds_after {p : Prog Z V α} (hp : Law.Calls (fun z => (own z).isSome) p 0) (key : α → H) (T : Tab V) :
    mean (lawWith (ro ν) p T) (fun r => odds ν (bad (key r.1)) r.2) ≤ load ν own bad T + ε := by
  refine (mean_mono _ (g' := fun r => load ν own bad r.2 + ε) fun r _ =>
    (odds_le_load ν loc rare _ _).trans (add_le_add_left (le_trans (by exact le_rfl) (ENNReal.le_tsum (key r.1))) ε)).trans ?_
  rw [mean_add_const]
  gcongr
  simpa using mean_lawWith_le_calls (Inv := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (fun z T _ _ _ => load_step ν loc rare z T) hp hp (s := T) trivial
omit loc rare in
/-- The same by a sum over all keys. -/
theorem odds_after_all [Fintype H] (p : Prog Z V α) (key : α → H) (T : Tab V) :
    mean (lawWith (ro ν) p T) (fun r => odds ν (bad (key r.1)) r.2) ≤ ∑ h, odds ν (bad h) T := by
  refine (mean_mono _ fun r _ => Finset.single_le_sum (f := fun h => odds ν (bad h) r.2) (fun _ _ => zero_le) (Finset.mem_univ _)).trans ?_
  rw [mean_sum]
  exact Finset.sum_le_sum fun h _ => odds_run ν _ p T

/-! ## Beside other calls -/
variable {G : Type} {RG : G → Type} (E : Env G RG)
omit loc rare in
theorem rom_answer : (Nizk.rom E ν).answer = (Core.beside E (.random ν)).answer := by funext x; cases x <;> rfl
omit loc rare in
theorem lawWith_beside_own (F : Env Z V) (p : Prog Z V α) (u : E.σ × F.σ) (φ : α × F.σ → ℝ≥0∞) :
    mean (lawWith (Core.beside E F).answer (Nizk.own p) u) (fun r => φ (r.1, r.2.2)) = mean (lawWith F.answer p u.2) φ := by
  induction p generalizing u with
  | ret a => simp [Nizk.own, Prog.via, lawWith]
  | draw l k ih => simp only [Nizk.own, Prog.via, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b u
  | ask z k ih =>
    simp only [Nizk.own, Prog.via, lawWith, mean_bind, call, Prog.bind, Core.beside, mean_map]
    exact mean_congr _ fun r _ => ih _ (u.1, r.2)
omit loc rare in
theorem rom_potential {Ψ : Tab V → ℝ≥0∞} {δ : ℝ≥0∞} (step : ∀ z T, mean (ro ν z T) (fun r => Ψ r.2) ≤ Ψ T + δ)
    {B : Nizk.World RG V α} {q : ℕ} (hB : Law.Calls Sum.isRight B q) (u : E.σ × Tab V) :
    mean (lawWith (Nizk.rom E ν).answer B u) (fun r => Ψ r.2.2) ≤ Ψ u.2 + q * δ := by
  refine mean_lawWith_le_calls (Ψ := fun u : E.σ × Tab V => Ψ u.2) (Inv := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (fun x u _ _ _ => ?_) hB hB trivial
  cases x with
  | inl x => simp [Nizk.rom]
  | inr z => exact (mean_map _ _ _).le.trans ((step z u.2).trans (by simp))
/-- After B, a potential φ that the load or the sum over all keys bounds. -/
theorem rare_key [Fintype H] {B : Nizk.World RG V α} {q : ℕ} (hB : Law.Calls Sum.isRight B q) (φ : α → Tab V → ℝ≥0∞)
    (h1 : ∀ a T, φ a T ≤ load ν own bad T + ε) (h2 : ∀ a T, φ a T ≤ ∑ h, odds ν (bad h) T) (s : E.σ) :
    mean (lawWith (Nizk.rom E ν).answer B (s, fun _ => none)) (fun r => φ r.1 r.2.2) ≤ (min (q + 1) (Fintype.card H) : ℕ) * ε := by
  rcases min_choice (q + 1) (Fintype.card H) with e | e <;> rw [e]
  · refine (mean_mono _ fun r _ => h1 _ _).trans ?_
    rw [mean_add_const, Nat.cast_succ, add_mul, one_mul]
    gcongr
    simpa [load] using rom_potential ν E (δ := ε) (fun z T => (load_step ν loc rare z T).trans
      (by gcongr; cases (own z).isSome <;> simp)) hB (s, fun _ => none)
  · refine (mean_mono _ fun r _ => h2 _ _).trans ((rom_potential ν E (δ := 0) (Ψ := fun T => ∑ h, odds ν (bad h) T)
      (fun z T => by rw [mean_sum]; simp [odds_step]) hB _).trans ?_)
    rw [mul_zero, add_zero, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun h _ => rare h
end Vrf.Vole
