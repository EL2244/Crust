import Vrf.Vole.Quantum.Proof.Links
import Vrf.Vole.Statement.EndingsQuantum
import Vrf.Vole.Sound.Proof.Ok
/-! # Lucky last calls and chains, for each ending -/
noncomputable section
namespace Vrf.Vole.Ending
open Classical Common Qrom Select Vole.Count Function View
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (μ : Ending X)

/-- The last state of a run. -/
def lastAt (R : Rel S.K S.Wit S.Pad) : ℕ := if μ.brief then R.more + 1 else R.more + 2
/-- With no third hash, a counter follows the state that χ would follow. -/
def proxy : Pt R X → Pt R X | .grind h i => if μ.brief then .chi h else .grind h i | k => k
/-- The points that a run reads in the cells of its last calls. -/
def reads : Pt R X → Prop | .chi _ => ¬ μ.brief | .delta .. => ¬ μ.single | _ => True
def chiAt (g : Tab R X) (h : X.D) : R.NH → S.K := val g ((μ.chain R).chi h)
def kept {α : Type} [Zero α] (a : α) : α := if μ.brief then 0 else a
variable (g : Tab R X) (v : View R X) (P : Set (Point S)) {ε : ℝ} (D : R.Doom ε)
def passed : Set (Point S) := R.passOn v.s v.m0 μ.takes P (g (.one (v.nm 0))).1 v.α v.β
def Wins : Pt R X → Prop
  | .one h => R.LuckyLine v.s v.m0 P (g (.one h)).1
  | .ask j h => j.val < R.more ∧ D.LuckyAsk v.s v.m0 (μ.passed g v P) (v.list g (R.more - 1 - j)) (g (.ask j h))
  | .chi h => ¬ μ.brief ∧ R.LuckyChi v.s v.m0 (μ.passed g v P) (v.list g R.more) (g (.chi h))
  | .grind h i => (g (.grind h i)).val < X.num ∧ LuckyLast (μ.passed g v P)
      (R.batch v.s v.m0 (v.list g R.more) (μ.chiAt g (v.nm (R.more + 1)))) (μ.kept v.a) (μ.kept v.a0) (μ.chal (g (.grind h i), g (.delta h i)))
  | _ => False
theorem proxy_inp (k : Pt R X) : (μ.proxy k).inp = k.inp := by cases k <;> simp only [proxy]; split <;> rfl
theorem lastAt_le : R.more + 1 ≤ μ.lastAt R ∧ μ.lastAt R ≤ R.more + 2 := by unfold lastAt; split <;> omega
theorem top_grind (h : X.D) (i) : (μ.proxy (R := R) (.grind h i)).top = μ.lastAt R := by simp only [proxy, lastAt]; split <;> rfl
theorem proxy_le (k : Pt R X) : (μ.proxy k).top ≤ μ.lastAt R := by
  have := μ.lastAt_le (R := R)
  cases k <;> first | exact (μ.top_grind ..).le | (simp only [proxy, Pt.top]; omega)
theorem chiAt_congr {g g' : Tab R X} {h} (e : ¬ μ.brief → g' (.chi h) = g (.chi h)) : μ.chiAt g' h = μ.chiAt g h := by
  cases μ <;> first | exact e id | rfl
theorem chiAt_eq {h} (b : ¬ μ.brief) : μ.chiAt g h = g (.chi h) := by cases μ <;> first | rfl | exact (b trivial).elim
theorem chal_congr {y : Fin X.den} {c c'} (e : ¬ μ.single → c' = c) : μ.chal (y, c') = μ.chal (y, c) := by
  cases μ <;> first | exact e id | rfl

variable {μ g v P D} {g' : Tab R X} {v' : View R X}
theorem passed_congr {t} (A : Agree t v v') (ht : 1 ≤ t) (e : g' (.one (v.nm 0)) = g (.one (v.nm 0))) : μ.passed g' v' P = μ.passed g v P := by
  rw [passed, passed, ← A.nm 0 (Nat.zero_le _), e, A.s, A.m0, (A.two ht).1, (A.two ht).2.1]
theorem Wins.agree {k} (A : Agree (μ.proxy k).top v v') (w : μ.Wins g v P D k) : μ.Wins g v' P D k := by
  cases k with
  | one h => simpa only [Wins, A.s, A.m0] using w
  | ask j h =>
    have := w.1
    refine ⟨this, ?_⟩
    rw [passed_congr A (by simp [Pt.top, proxy]; omega) rfl, list_congr A _ (by simp [Pt.top, proxy]; omega) rfl fun _ _ _ => rfl, ← A.s, ← A.m0]
    exact w.2
  | chi h =>
    rw [Wins, passed_congr A (by simp [Pt.top, proxy]) rfl, list_congr A _ (by simp [Pt.top, proxy]) rfl fun _ _ _ => rfl, ← A.s, ← A.m0]
    exact w
  | grind h i =>
    rw [top_grind] at A
    have l := μ.lastAt_le (R := R)
    have e : μ.kept v'.a = μ.kept v.a ∧ μ.kept v'.a0 = μ.kept v.a0 := by
      unfold kept; split_ifs with b
      · exact ⟨rfl, rfl⟩
      · have := A.three (by rw [lastAt, if_neg b]); exact ⟨this.1.symm, this.2.symm⟩
    refine ⟨w.1, ?_⟩
    rw [passed_congr A (by omega) rfl, list_congr A _ l.1 rfl fun _ _ _ => rfl, ← A.s, ← A.m0, e.1, e.2, ← A.nm _ l.1]
    exact w.2
  | _ => exact w
theorem Wins.table {k} (hk : k ∈ v.names) (e : ∀ z, z.cell ∈ v.names → μ.reads z → g' z = g z) (w : μ.Wins g v P D k) :
    μ.Wins g' v P D k := by
  have e1 := e (.one (v.nm 0)) (by simp [names, Pt.cell]) trivial
  have eP : μ.passed g' v P = μ.passed g v P := passed_congr (.refl 1 v) le_rfl e1
  have eL (r) : v.list g' r = v.list g r := list_congr (.refl _ v) r le_rfl e1 fun i _ hi => e _ (by
    simp only [names, Finset.mem_insert, Finset.mem_image, Finset.mem_range]; exact .inr (.inr (.inr ⟨i, hi, rfl⟩))) trivial
  have eC := μ.chiAt_congr (e (.chi (v.nm (R.more + 1))) (by simp [names, Pt.cell]))
  cases k with
  | one h => rw [Wins, e (.one h) hk trivial]; exact w
  | ask j h => rw [Wins, e (.ask j h) hk trivial, eP, eL]; exact w
  | chi h => rw [Wins, e (.chi h) hk w.1, eP, eL]; exact w
  | grind h i => rw [Wins, e (.grind h i) hk trivial, μ.chal_congr (e (.delta h i) hk), eP, eL, eC]; exact w
  | _ => exact w.elim
theorem Wins.counts {k} (w : μ.Wins g v P D k) : k.free = false ∧ k.cell = k ∧ k.rank = none := by
  cases k <;> first | exact ⟨rfl, rfl, rfl⟩ | exact w.elim

theorem mean_pair {X : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x)) (u w : X) (ne : u ≠ w)
    (φ : V u → V w → ℝ≥0∞) : mean (tables ν) (fun g => φ (g u) (g w)) = mean (ν u) fun a => mean (ν w) (φ a) := by
  rw [tables_redraw ν w]
  simp only [update_self, update_of_ne ne]
  rw [← Common.mean_map _ (fun g : (x : X) → V x => g u) fun a => mean (ν w) (φ a), tables_eval]
theorem cell_pair (h : X.D) (i) (E : Fin X.den × S.Chal → Prop) : mean (cellLaw Pt.cell Pt.law (Pt.grind (R := R) h i))
    (fun w => ind (E (w ⟨.grind h i, rfl⟩, w ⟨.delta h i, rfl⟩))) = .ofReal (portion E) := by
  rw [← mean_portion, mean_unif_prod]
  exact mean_pair (fun y : Fib Pt.cell (Pt.grind (R := R) h i) => Pt.law y.1) ⟨.grind h i, rfl⟩ ⟨.delta h i, rfl⟩ (fun e => by cases e)
    fun a c => ind (E (a, c))
variable {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops] {μ : Ending (z.space S N NO Tops)}
/-- Each cell is lucky for a share roundErr at most. -/
theorem wins_rare (g : Tab R (z.space S N NO Tops)) (v : View R _) {P : Set (Point S)} {n : ℝ} (D : R.Doom ε) (hP : P.ncard ≤ n) (k) :
    mean (cellLaw Pt.cell Pt.law k) (fun w => ind (μ.Wins (putCell Pt.cell g k w) v P D k)) ≤ .ofReal (roundErr S z n ε) := by
  have sh (A l φ a a0) := (shares S R ε n D v.s v.m0 P A l φ a a0 z hP).2.2.2.2.2
  have eP (w) (e : Pt.cell (.one (v.nm 0)) ≠ k) : μ.passed (putCell Pt.cell g k w) v P = μ.passed g v P :=
    passed_congr (.refl 1 v) le_rfl (put_off g e w)
  have eL (w r) (e : Pt.cell (.one (v.nm 0)) ≠ k) (e' : ∀ i < r, i < R.more → Pt.cell (askAt i (v.nm (i + 1))) ≠ k) :
      v.list (putCell Pt.cell g k w) r = v.list g r :=
    list_congr (.refl _ v) r le_rfl (put_off g e w) fun i a b => put_off g (e' i a b) w
  cases k with
  | one h =>
    simp only [Wins, putCell_at g (k := .one h) (z := .one h) rfl]
    exact (cell_one (.one h) (.one h) rfl fun y => R.LuckyLine v.s v.m0 P y.1).trans_le
      (ENNReal.ofReal_le_ofReal (le_trans (le_max_of_le_left (le_max_left ..)) (sh ∅ [] 0 0 0)))
  | ask j h =>
    by_cases hj : j.val < R.more
    · simp only [Wins, putCell_at g (k := .ask j h) (z := .ask j h) rfl, hj, true_and, eP _ nofun, eL _ (R.more - 1 - j) nofun fun i a b e => by
        have := congrArg Pt.top e; simp only [askAt, Pt.cell, Pt.top, View.ofNat_val] at this; omega]
      exact (cell_one (.ask j h) (.ask j h) rfl _).trans_le (ENNReal.ofReal_le_ofReal (le_trans (le_max_of_le_left (le_max_right ..)) (sh _ _ 0 0 0)))
    · simp [Wins, hj]
  | chi h =>
    simp only [Wins, putCell_at g (k := .chi h) (z := .chi h) rfl, eP _ nofun, eL _ _ nofun fun _ _ _ => nofun]
    exact (mean_mono _ fun _ _ => ind_mono And.right).trans ((cell_one (.chi h) (.chi h) rfl _).trans_le
      (ENNReal.ofReal_le_ofReal (le_trans (le_max_of_le_right (le_max_left ..)) (sh _ _ 0 0 0))))
  | grind h i =>
    simp only [Wins, putCell_at g (k := .grind h i) (z := .grind h i) rfl, putCell_at g (k := .grind h i) (z := .delta h i) rfl, eP _ nofun,
      eL _ _ nofun fun _ _ _ => nofun, fun w => μ.chiAt_congr fun _ => put_off g (k := .grind h i) (z := .chi (v.nm (R.more + 1))) nofun w]
    generalize μ.passed g v P = A
    generalize R.batch v.s v.m0 _ _ = φ
    generalize μ.kept v.a = a
    generalize μ.kept v.a0 = a0
    refine (cell_pair h i fun y => y.1.val < z.num ∧ LuckyLast A φ a a0 (μ.chal y)).trans_le (ENNReal.ofReal_le_ofReal ?_)
    cases μ
    iterate 2 exact le_trans ((le_max_right _ _).trans (le_max_right _ _)) (sh A [] φ a a0)
    all_goals exact (Sound.one_le ..).trans ((le_max_right _ _).trans (le_max_right _ _))
  | _ => simp [Wins]

section Chains
variable {X : Space (S := S)} (μ : Ending X) (D) (PS : Tab R X → X.Salt → S.First → Set (Point S)) (n : ℝ)
def Hits (g : Tab R X) (v : View R X) (k : Pt R X) : Prop :=
  (μ.proxy k).inp = v.nm (μ.proxy k).top ∧ ((PS g v.σ v.F).ncard : ℝ) ≤ n ∧ μ.Wins g v (PS g v.σ v.F) D k
def runChain (e : Script R X.Salt ↪ X.D) : Select.Chain (Pt.Ans (R := R) (X := X)) (Pt R X) (J := 0) fun _ => Unit :=
  ⟨Pt.cell, nofun, nofun, nofun, nofun, fun g _ k => ∃ v : View R X, (∀ i ≤ μ.lastAt R, v.nm i = e (v.script i)) ∧ μ.Hits D PS n g v k⟩
instance (e : Script R X.Salt ↪ X.D) (k) : Fintype ((μ.runChain D PS n e).Cell k) := inferInstanceAs (Fintype (Fib Pt.cell k))
variable (use : Prop) {D₀ : Type} (κ : X.Salt → D₀) (sa : Salting R.St X.Sent X.Salt)
def digChain : Select.Chain (Pt.Ans (R := R) (X := X)) (Pt R X) (J := R.more + 4) (Fin.cases D₀ fun _ => X.D) :=
  { Vole.digChain D PS n use κ sa with
    uses k i := uses use (μ.proxy k) i
    want i m k := (Vole.digChain D PS n use κ sa).want i m (μ.proxy k)
    lucky g m k := ∃ v : View R X, (v.Salted sa ∧ ∀ i : Fin _, uses use (μ.proxy k) i → m i = v.link i) ∧ μ.Hits D PS n g v k }
instance (k) : Fintype ((μ.digChain D PS n use κ sa).Cell k) := inferInstanceAs (Fintype (Fib Pt.cell k))
theorem digChain_hit {use : Prop} {g : Tab R X} {v : View R X} {k} (s : v.Salted sa) (salt : use → g (.salt v.s v.sent) = v.σ)
    (out : ∀ i ≤ μ.lastAt R, (v.link (i + 1)).out (g (v.link (i + 1))) = v.nm i) (u : μ.Hits D PS n g v k) :
    (μ.digChain D PS n use κ sa).Hit g (fun i => v.link i) k := by
  refine ⟨fun i hi => ⟨⟨link_rank v i.2, hi.2⟩, ?_⟩, v, ⟨s, fun _ _ => rfl⟩, u⟩
  cases i using Fin.cases with
  | zero => exact congrArg κ (salt (hi.2 rfl))
  | succ i =>
    have l : i.val + 1 ≤ (μ.proxy k).top + 1 := hi.1
    refine (out i (by have := μ.proxy_le k; omega)).trans ?_
    show _ = dite _ _ _
    split_ifs with e
    · exact (link_inp v i).symm
    · rw [u.1, show (μ.proxy k).top = i from le_antisymm (not_lt.1 e) (by omega)]
end Chains
variable (D) {PS : Tab R (z.space S N NO Tops) → z.Salt → S.First → Set (Point S)} (n : ℝ) (fr : Free PS)
include fr
theorem hits_rare {M : View R _ → Prop} (k) (one : ∀ v v', M v → M v' → v.nm (μ.proxy k).top = v'.nm (μ.proxy k).top →
    Agree (μ.proxy k).top v v') (g) :
    mean (cellLaw Pt.cell Pt.law k) (fun w => ind (∃ v, M v ∧ μ.Hits D PS n (putCell Pt.cell g k w) v k)) ≤ .ofReal (roundErr S z n ε) := by
  by_cases e : ∃ w v, M v ∧ μ.Hits D PS n (putCell Pt.cell g k w) v k
  · obtain ⟨w₀, v₀, m₀, i₀, c₀, w₀'⟩ := e
    have k0 := w₀'.counts
    have eP (w) : PS (putCell Pt.cell g k w) = PS g := fr _ _ fun y hy => put_off g (fun e => by
      have : y.cell.free = true := by cases y <;> exact hy
      rw [e, k0.1] at this; cases this) w
    rw [eP] at c₀
    refine le_trans (mean_mono _ fun w _ => ind_mono ?_) (wins_rare (μ := μ) g v₀ D c₀ k)
    rintro ⟨v, m, i, -, u⟩
    have A := one v v₀ m m₀ (i.symm.trans i₀)
    rw [eP, A.σ, A.F] at u
    exact u.agree A
  · simp [fun w => ind_neg fun u => e ⟨w, u⟩]
theorem runChain_ok (e) : (μ.runChain D PS n e).Ok Pt.law (fun k => !k.free) (roundErr S z n ε) :=
  ⟨fun _ => nofun, nofun, fun _ _ _ _ _ => id, fun _ _ _ ⟨_, _, u⟩ => ⟨by simp [u.2.2.counts.1], nofun⟩,
    fun g _ k => hits_rare D n fr k (fun _ _ m m' => agree_upTo e (fun i l => m i (l.trans (μ.proxy_le k)))
      (fun i l => m' i (l.trans (μ.proxy_le k))) (Vole.top_le _)) g⟩
theorem digChain_ok {use : Prop} {D₀ : Type} [Fintype D₀] [Nonempty D₀] {κ : z.Salt → D₀} {sa}
    (hκ : use → (unif z.Salt).map κ = unif D₀) (bind : z.binds ∨ use ∨ ∃ e, sa = .direct e) :
    (μ.digChain D PS n use κ sa).Ok Pt.law (fun k => !k.free) (roundErr S z n ε) where
  counts := (Vole.digChain_ok D n fr hκ bind).counts
  later i m m' k := (Vole.digChain_ok D n fr hκ bind).later i m m' (μ.proxy k)
  used g m m' k h := fun ⟨v, ⟨s, a⟩, u⟩ => ⟨v, ⟨s, fun i hi => (h i hi).symm.trans (a i hi)⟩, u⟩
  last g m k := fun ⟨v, ⟨_, a⟩, u⟩ => ⟨by simp [u.2.2.counts.1], fun i hi e => by
    have r := link_rank v i.2
    have w := u.2.2.counts.2.2
    rw [← a i hi] at r
    change (m i).cell = k at e
    rw [← e] at w
    generalize m i = y at r w
    cases y <;> first | cases r | cases w⟩
  rare g m k := hits_rare D n fr k (fun v v' a b => agree_links bind a.1 b.1 fun i hi =>
    have l : i < R.more + 4 := by have := Vole.top_le (μ.proxy k); have := hi.1; omega
    (a.2 ⟨i, l⟩ hi).symm.trans (b.2 ⟨i, l⟩ hi)) g
end Vrf.Vole.Ending
