import Vrf.Vole.Quantum.Proof.Chained
import Vrf.Vole.Rounds.Main
/-! # Transcripts, and the lucky answers at their last calls -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}

variable (R X) in
/-- A transcript. nm i names the state after message i + 1 among the points. -/
structure View where
  (s : R.St) (sent : X.Sent) (σ : X.Salt) (F : S.First) (m0 : R.M0) (α β : Fin S.ln → S.K) (m1 : R.Msg)
  (msgs : Fin R.more → R.Msg) (a : Fin S.dm → S.K) (a0 : S.K) (nm : ℕ → X.D) (ctr : Fin X.counters)
/-- The state that a last call follows. -/
def Pt.top : Pt R X → ℕ | .ask j _ => R.more - j | .chi _ => R.more + 1 | .grind .. => R.more + 2 | _ => 0
/-- The digest in the input of a point. -/
def Pt.inp : Pt R X → X.D
  | .second h .. | .next _ h _ | .third h .. | .one h | .ask _ h | .chi h | .grind h _ => h
  | _ => Classical.arbitrary _
def Pt.cell : Pt R X → Pt R X | .delta h i => .grind h i | z => z
def Pt.free : Pt R X → Bool | .leaf .. | .node .. | .label .. => true | _ => false
instance (k : Pt R X) : Fintype (Fib Pt.cell k) := by
  refine Set.Finite.fintype (s := {z | Pt.cell z = k}) ?_
  cases k with
  | grind h i => exact (Set.toFinite {Pt.grind h i, .delta h i}).subset fun z e => by cases z <;> simp_all [Pt.cell]
  | _ => exact (Set.finite_singleton _).subset fun z e => by cases z <;> first | exact e | cases e
def askAt (r : ℕ) (h : X.D) : Pt R X := .ask (Fin.ofNat _ (R.more - 1 - r)) h

namespace View
variable (g : Tab R X) (v : View R X) (P : Set (Point S)) {ε : ℝ} (D : R.Doom ε)
def passed : Set (Point S) := R.passLine v.s v.m0 P (g (.one (v.nm 0))).1 v.α v.β
def list : ℕ → List (R.Ch × R.Msg)
  | 0 => [((g (.one (v.nm 0))).2, v.m1)]
  | r + 1 => if h : r < R.more then (g (askAt r (v.nm (r + 1))), v.msgs ⟨r, h⟩) :: list r else list r
/-- The answers in the cell k are lucky. -/
def Wins : Pt R X → Prop
  | .one h => R.LuckyLine v.s v.m0 P (g (.one h)).1
  | .ask j h => j.val < R.more ∧ D.LuckyAsk v.s v.m0 (v.passed g P) (v.list g (R.more - 1 - j)) (g (.ask j h))
  | .chi h => R.LuckyChi v.s v.m0 (v.passed g P) (v.list g R.more) (g (.chi h))
  | .grind h i => (g (.grind h i)).val < X.num ∧
      LuckyLast (v.passed g P) (R.batch v.s v.m0 (v.list g R.more) (g (.chi (v.nm (R.more + 1))))) v.a v.a0 (g (.delta h i))
  | _ => False
/-- The two transcripts agree up to state t. -/
structure Agree (t : ℕ) (v v' : View R X) : Prop where
  (s : v.s = v'.s) (σ : v.σ = v'.σ) (F : v.F = v'.F) (m0 : v.m0 = v'.m0) (nm : ∀ i ≤ t, v.nm i = v'.nm i)
  (two : 1 ≤ t → v.α = v'.α ∧ v.β = v'.β ∧ v.m1 = v'.m1) (msgs : ∀ r : Fin R.more, r + 2 ≤ t → v.msgs r = v'.msgs r)
  (three : R.more + 2 ≤ t → v.a = v'.a ∧ v.a0 = v'.a0)
/-- The last calls of the transcript. -/
def names : Finset (Pt R X) := insert (.one (v.nm 0)) (insert (.chi (v.nm (R.more + 1))) (insert (.grind (v.nm (R.more + 2)) v.ctr)
  ((Finset.range R.more).image fun r => askAt r (v.nm (r + 1)))))
theorem names_card : v.names.card ≤ R.more + 3 :=
  (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_image_le.trans (Finset.card_range _).le))))))
theorem ofNat_val (r : ℕ) : (Fin.ofNat (R.more + 1) (R.more - 1 - r)).val = R.more - 1 - r := Nat.mod_eq_of_lt (by omega)
theorem names_at {k} (h : k ∈ v.names) : k.inp = v.nm k.top := by
  simp only [names, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at h
  rcases h with rfl | rfl | rfl | ⟨r, hr, rfl⟩
  any_goals rfl
  simp only [askAt, Pt.inp, Pt.top, ofNat_val]; congr 1; omega

variable {g v P D} {g' : Tab R X} {v' : View R X}
theorem list_congr {t} (A : Agree t v v') (r : ℕ) (hr : r + 1 ≤ t) (e : g' (.one (v.nm 0)) = g (.one (v.nm 0)))
    (e' : ∀ i < r, i < R.more → g' (askAt i (v.nm (i + 1))) = g (askAt i (v.nm (i + 1)))) : v'.list g' r = v.list g r := by
  induction r with
  | zero => rw [list, list, ← A.nm 0 (Nat.zero_le _), e, (A.two hr).2.2]
  | succ r ih =>
    simp only [list, ih (by omega) fun i hi => e' i (by omega)]
    split_ifs with h
    · rw [← A.nm _ (by omega : r + 1 ≤ t), e' r (by omega) h, A.msgs ⟨r, h⟩ hr]
    · rfl
theorem passed_congr {t} (A : Agree t v v') (ht : 1 ≤ t) (e : g' (.one (v.nm 0)) = g (.one (v.nm 0))) : v'.passed g' P = v.passed g P := by
  rw [passed, passed, ← A.nm 0 (Nat.zero_le _), e, A.s, A.m0, (A.two ht).1, (A.two ht).2.1]
theorem Agree.refl (t) (v : View R X) : Agree t v v :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem wins_agree {k} (A : Agree k.top v v') (w : v.Wins g P D k) : v'.Wins g P D k := by
  cases k with
  | one h => simpa only [Wins, A.s, A.m0] using w
  | ask j h =>
    have := w.1
    refine ⟨this, ?_⟩
    rw [passed_congr A (by simp [Pt.top]; omega) rfl, list_congr A _ (by simp [Pt.top]; omega) rfl fun _ _ _ => rfl, ← A.s, ← A.m0]
    exact w.2
  | chi h =>
    rw [Wins, passed_congr A (by simp [Pt.top]) rfl, list_congr A _ (by simp [Pt.top]) rfl fun _ _ _ => rfl, ← A.s, ← A.m0]
    exact w
  | grind h i =>
    refine ⟨w.1, ?_⟩
    rw [passed_congr A (by simp [Pt.top]) rfl, list_congr A _ (by simp [Pt.top]) rfl fun _ _ _ => rfl, ← A.s, ← A.m0,
      ← (A.three le_rfl).1, ← (A.three le_rfl).2, ← A.nm _ (by simp [Pt.top])]
    exact w.2
  | _ => exact w
/-- Tables that agree on the cells of the last calls have the same lucky ones. -/
theorem wins_table {k} (hk : k ∈ v.names) (e : ∀ z, z.cell ∈ v.names → g' z = g z) (w : v.Wins g P D k) : v.Wins g' P D k := by
  have e1 := e (.one (v.nm 0)) (by simp [names, Pt.cell])
  have eP : v.passed g' P = v.passed g P := passed_congr (.refl 1 v) le_rfl e1
  have eL (r) : v.list g' r = v.list g r := list_congr (.refl _ v) r le_rfl e1 fun i _ hi => e _ (by
    simp only [names, Finset.mem_insert, Finset.mem_image, Finset.mem_range]; exact .inr (.inr (.inr ⟨i, hi, rfl⟩)))
  have eC := e (.chi (v.nm (R.more + 1))) (by simp [names, Pt.cell])
  cases k with
  | one h => rw [Wins, e (.one h) hk]; exact w
  | ask j h => rw [Wins, e (.ask j h) hk, eP, eL]; exact w
  | chi h => rw [Wins, e (.chi h) hk, eP, eL]; exact w
  | grind h i => rw [Wins, e (.grind h i) hk, e (.delta h i) hk, eP, eL, eC]; exact w
  | _ => exact w.elim
theorem Wins.counts {k} (w : v.Wins g P D k) : k.free = false ∧ k.cell = k := by cases k <;> first | exact ⟨rfl, rfl⟩ | exact w.elim
end View

theorem mean_portion {α} [Fintype α] [Nonempty α] (E : α → Prop) : mean (unif α) (fun a => ind (E a)) = .ofReal (portion E) := by
  rw [mean_unif, portion, ENNReal.ofReal_div_of_pos (by simpa using Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp [ind]
theorem cell_one (k z : Pt R X) (e : z.cell = k) (E : z.Ans → Prop) :
    mean (cellLaw Pt.cell Pt.law k) (fun w => ind (E (w ⟨z, e⟩))) = .ofReal (portion E) := by
  rw [← mean_portion, ← Common.mean_map _ (fun w : Ans Pt.cell Pt.Ans k => w ⟨z, e⟩) fun a => ind (E a), tables_eval]; rfl
theorem pair_share {X : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x)) (u w : X)
    (A : Set (V u)) (B : Set (V w)) (r ε : ℝ) (ne : u ≠ w) (hr : 0 ≤ r) (hA : mean (ν u) (fun v => ind (v ∈ A)) ≤ .ofReal r)
    (hB : mean (ν w) (fun v => ind (v ∈ B)) ≤ .ofReal ε) : mean (tables ν) (fun g => ind (g u ∈ A ∧ g w ∈ B)) ≤ .ofReal (r * ε) := by
  rw [tables_redraw ν w, ENNReal.ofReal_mul hr]
  refine (mean_mono _ (g' := fun g => ind (g u ∈ A) * .ofReal ε) fun g _ => ?_).trans ?_
  · simp only [update_self, update_of_ne ne, ind_and, Common.mean_mul]
    exact mul_le_mul_right hB _
  · rw [mean_mul_const, tables_redraw ν u]
    simp only [update_self, Common.mean_const]
    exact mul_le_mul_left hA _
theorem putCell_at (g : Tab R X) {k z : Pt R X} (e : z.cell = k) (w) : putCell Pt.cell g k w z = w ⟨z, e⟩ := dif_pos e
theorem put_off (g : Tab R X) {k z : Pt R X} (e : z.cell ≠ k) (w) : putCell Pt.cell g k w z = g z := dif_neg e

/-- Each cell is lucky for a share roundErr at most. -/
theorem wins_rare {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
    (g : Tab R (z.space S N NO Tops)) (v : View R _) {P : Set (Point S)} {ε n : ℝ} (D : R.Doom ε) (hP : P.ncard ≤ n) (k) :
    mean (cellLaw Pt.cell Pt.law k) (fun w => ind (v.Wins (putCell Pt.cell g k w) P D k)) ≤ .ofReal (roundErr S z n ε) := by
  have sh (A l φ) := (shares S R ε n D v.s v.m0 P A l φ v.a v.a0 z hP).2.2.2.2.2
  have eP (w) (e : Pt.cell (.one (v.nm 0)) ≠ k) : v.passed (putCell Pt.cell g k w) P = v.passed g P :=
    View.passed_congr (.refl 1 v) le_rfl (put_off g e w)
  have eL (w r) (e : Pt.cell (.one (v.nm 0)) ≠ k) (e' : ∀ i < r, i < R.more → Pt.cell (askAt i (v.nm (i + 1))) ≠ k) :
      v.list (putCell Pt.cell g k w) r = v.list g r :=
    View.list_congr (.refl _ v) r le_rfl (put_off g e w) fun i a b => put_off g (e' i a b) w
  cases k with
  | one h =>
    simp only [View.Wins, putCell_at g (k := .one h) (z := .one h) rfl]
    exact (cell_one (.one h) (.one h) rfl fun y => R.LuckyLine v.s v.m0 P y.1).trans_le
      (ENNReal.ofReal_le_ofReal (le_trans (le_max_of_le_left (le_max_left ..)) (sh ∅ [] 0)))
  | ask j h =>
    by_cases hj : j.val < R.more
    · simp only [View.Wins, putCell_at g (k := .ask j h) (z := .ask j h) rfl, hj, true_and, eP _ nofun, eL _ (R.more - 1 - j) nofun fun i a b e => by
        have := congrArg Pt.top e; simp only [askAt, Pt.cell, Pt.top, View.ofNat_val] at this; omega]
      exact (cell_one (.ask j h) (.ask j h) rfl _).trans_le (ENNReal.ofReal_le_ofReal (le_trans (le_max_of_le_left (le_max_right ..)) (sh _ _ 0)))
    · simp [View.Wins, hj]
  | chi h =>
    simp only [View.Wins, putCell_at g (k := .chi h) (z := .chi h) rfl, eP _ nofun, eL _ _ nofun fun _ _ _ => nofun]
    exact (cell_one (.chi h) (.chi h) rfl _).trans_le (ENNReal.ofReal_le_ofReal (le_trans (le_max_of_le_right (le_max_left ..)) (sh _ _ 0)))
  | grind h i =>
    simp only [View.Wins, putCell_at g (k := .grind h i) (z := .grind h i) rfl, putCell_at g (k := .grind h i) (z := .delta h i) rfl, eP _ nofun,
      eL _ _ nofun fun _ _ _ => nofun, put_off g (k := .grind h i) (z := .chi (v.nm (R.more + 1))) nofun]
    generalize v.passed g P = A
    generalize R.batch v.s v.m0 _ _ = φ
    have h1 := (shares S R ε n D v.s v.m0 P A [] φ v.a v.a0 z hP).2.2.2.1
    have h2 : portion (fun y : Fin z.den => y.val < z.num) ≤ z.num / z.den := by
      rw [portion, Fintype.card_fin]
      gcongr
      exact (Nat.card_le_card_of_injective (fun y : {y : Fin z.den // y.val < z.num} => (⟨y.1.val, y.2⟩ : Fin z.num)) fun a b e =>
        Subtype.ext (Fin.ext (Fin.mk.inj e))).trans (Nat.card_fin _).le
    have h3 := pair_share (fun y : Fib Pt.cell (Pt.grind (R := R) h i) => Pt.law y.1) ⟨.grind h i, rfl⟩ ⟨.delta h i, rfl⟩ {y | y.val < z.num}
      {c | LuckyLast A φ v.a v.a0 c} (z.num / z.den) ((max 2 (S.dm + 1) : ℕ) / Fintype.card S.Chal) (fun e => by cases e) (by positivity)
      ((mean_portion _).trans_le (ENNReal.ofReal_le_ofReal h2)) ((mean_portion _).trans_le (ENNReal.ofReal_le_ofReal h1))
    exact h3.trans (ENNReal.ofReal_le_ofReal ((mul_comm ..).trans_le (le_max_of_le_right (le_max_right ..))))
  | _ => simp [View.Wins]
end Vrf.Vole
