import WalkPrivacy.FixedAnswerRuns
import NodeHiding.SeededHops
import NodeHiding.LazyDraws
import MaskedHiding.ConditionalBounds
/-! The bound between the two sides: the hops. -/
open Classical
noncomputable section
namespace WalkPrivacy.World
open Reproofs Law MaskedHiding Adv NodeHiding
open PrunedLedger (Params Scheme Hash)
variable {U Q cap : ℕ} (P : Params) (S : Scheme ℕ) {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (N : ℕ) (H : Hash ℕ) {ν : Type} (atom : ℕ → ν)

def fin (hv : Prop) (g : Test U) (s : Bool) (ω : Tau × (ν → Fin N) × Ξ) (a : Rq Q St X Str Os × Fin cap → Rc) : End U Bk :=
  w.run P S hv g s ω.1 ω.2.2 (PrunedLedger.envR S (KeyedHops.om H fun i => ω.2.1 (atom i)))
    (fun q => stepD ((w.T ω.1).res q.2.1) (fun i => a (q, i)) (List.finRange cap)) (w.A ω.1)
    (.init (·.tx H)) ⟨[], [], []⟩ ⟨[], []⟩ 0
theorem tree_eval {Out} (hv g s) (v : End U Bk → Out) (ω a) :
    (w.tree P S N H atom cap hv g s v ω).eval id a = v (w.fin P S N H atom hv g s ω a) := by
  rw [tree, steps_eval, byte_eval]; rfl

variable [NeZero N] (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key]
  [Nonempty Key] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂] [Finite ν]
theorem pr0_eq : ∃ a : (Fin Q → Wd) → Rq Q St X Str Os × Fin cap → Rc, ∀ hv g s v, w.pr0 P S N H atom R hv g s v
    = (unif _).E fun κ => (w.draw N (unif Tau)).Pr fun ω => v (w.fin P S N H atom hv g s ω (a κ)) = true := by
  let g := w.side P S N H atom cap (unif Tau) False none' false End.isStop
  refine ⟨fun κ q => g.ans R w.att (R.tab (R.sd (g.strs R κ q) (g.inp q))) q, fun hv hl s v => ?_⟩
  rw [pr0, Side.real, w_bind]
  refine E_congr _ fun κ => ?_
  rw [← w_map]
  exact congrArg (fun f => (Law.map _ f).w true) (funext fun ω => w.tree_eval P S N H atom hv hl s v ω _)

theorem pr0_halt (g s v) : w.pr0 P S N H atom R False none' s v ≤ w.pr0 P S N H atom R True g s v
    + (w.pr0 P S N H atom R True g s End.isStop + w.pr0 P S N H atom R True g s End.isFound) := by
  obtain ⟨a, e⟩ := w.pr0_eq P S N H atom R
  rw [e, e, e, e, ← E_add, ← E_add]
  exact E_mono _ fun κ => Pr_le_or _ (fun ω c => (w.halts P S _ _ _ _ _).imp_left fun x => (congrArg v x).trans c) le_rfl
    (Pr_or _ _ _)

theorem pr0_stop (g s) : w.pr0 P S N H atom R True g s End.isStop ≤ w.pr0 P S N H atom R True none' s End.isStop := by
  obtain ⟨a, e⟩ := w.pr0_eq P S N H atom R
  rw [e, e]
  exact E_mono _ fun κ => Pr_le _ fun ω => w.stop_le P S _ _ _ _ _

theorem pr0_not (s) : w.pr0 P S N H atom R False none' s (End.is false)
    = 1 - w.pr0 P S N H atom R False none' s (End.is true) := by
  obtain ⟨a, e⟩ := w.pr0_eq P S N H atom R
  rw [e, e, ← E_const (unif (Fin Q → Wd)) 1, ← E_sub]
  refine E_congr _ fun κ => ?_
  rw [← Pr_not]
  refine congrArg _ (funext fun ω => propext ?_)
  obtain ⟨b, c⟩ : ∃ b, w.fin P S N H atom False none' s ω (a κ) = .bit b := w.never_bit P S _ _ _ _ _
  rw [c]; cases b <;> simp [End.is]

theorem mean_mono {f g} (h : ∀ td i F, (w.base td).w (some i) ≠ 0 → f td i F ≤ g td i F) :
    w.mean cap f ≤ w.mean cap g :=
  E_mono _ fun td => E_mono' _ fun o ho => by
    cases o; exacts [le_rfl, E_mono _ fun F => h td _ F ho]
theorem mean_add (f g) : w.mean cap (fun td i F => f td i F + g td i F) = w.mean cap f + w.mean cap g := by
  rw [mean, mean, mean, ← E_add]
  refine E_congr _ fun td => ?_
  rw [← E_add]
  exact E_congr _ fun o => by cases o; exacts [(add_zero 0).symm, E_add ..]
theorem mean_one : w.mean cap (fun _ _ _ => 1) ≤ 1 :=
  E_le _ fun td => E_le _ fun o => by cases o; exacts [zero_le_one, (E_const ..).le]

theorem fresh_bind (μ hv hl s v) : (w.side P S N H atom cap μ hv hl s v).fresh R w.att
    = μ.bind fun τ => (w.side P S N H atom cap (ret τ) hv hl s v).fresh R w.att :=
  ext_E fun f => by simp only [Side.fresh, side, draw, E_bind, E_ret, E_map]; rfl

theorem sim_hop {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) {τ L₁ L₂} (ok : (w.T τ).Ok L₁ L₂ δ₁ δ₂) (i : St → In)
    (hi : ∀ st, (w.T τ).Valid st (i st)) (hl : Test U) (s v) :
    ((w.side P S N H atom cap (ret τ) True hl s v).fresh R w.att).w true ≤ ((unif _).E fun F =>
      (w.draw N (ret τ)).Pr fun ω => (w.tree P S N H atom cap True hl s v ω).eval id
        (fun q => w.sim cap τ i F q.1.1 q.1.2.1 q.2) = true) + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) := by
  set g := w.side P S N H atom cap (ret τ) True hl s v
  unfold Pr
  rw [E_comm, Side.fresh, w_bind, ← E_const (w.draw (ν := ν) N (ret τ)) (√_), ← E_add]
  refine E_mono' _ fun ω hω => ?_
  obtain rfl : ω.1 = τ := by
    obtain ⟨t, a, b⟩ := supp_bind hω
    obtain ⟨ρ, -, b⟩ := supp_bind b
    obtain ⟨ξ, -, rfl⟩ := supp_map b
    exact (supp_ret a).symm
  let A := w.tree P S N H atom cap True hl s v ω
  let st := fun q : Rq Q St X Str Os × Fin cap => (w.dec q.1.2.2.1).2.1
  let j := fun x : X => if (w.T ω.1).Valid (w.dec x).2.1 (w.dec x).2.2 then (w.dec x).2.2 else i (w.dec x).2.1
  have hj : ∀ q, (w.T ω.1).Valid (st q) (j q.1.2.2.1) := fun q => by
    simp only [j]; split_ifs with c; exacts [c, hi _]
  have hA : A.Reqs (Q * cap) := by
    simpa [A, tree] using steps_reqs _ (List.finRange cap) _ _ (w.byte_reqs P S v (w.A ω.1) _ _ _ 0)
  have a := tab_dv id (fun _ => True) (fun q => (g.alike R q, g.idx q)) (fun q => (g.equal R q, g.idx q))
    (fun q => (w.T ω.1).att (st q) (j q.1.2.2.1)) (fun q => L₁ (st q)) (fun q => L₂ (st q))
    (fun q => (w.T ω.1).pt (st q) (j q.1.2.2.1)) h₁ h₂
    (fun q q' e => by simp only [st]; rw [show q.1.2.2.1 = q'.1.2.2.1 from congrArg (·.1.2.2) e])
    (fun q q' e => ⟨congrArg (fun a => (a.1.1, a.2)) e, by
      simp only [st]; rw [show q.1.2.2.1 = q'.1.2.2.1 from congrArg (·.1.1.2.2) e]⟩)
    (fun q => (ok.point _ _ (hj q)).dv) (fun q d => (ok.proof _ _ d (hj q)).dv) (fun _ _ n => (n trivial).elim) A _ hA
  have b := tab_dv id (fun _ => True) (fun q => ((q.1.1, st q), q.2)) (fun q => ((q.1.1, st q), q.2))
    (fun q => (w.T ω.1).att (st q) (i (st q))) (fun q => L₁ (st q)) (fun q => L₂ (st q))
    (fun q => (w.T ω.1).pt (st q) (i (st q))) h₁ h₂
    (fun q q' e => by rw [show st q = st q' from congrArg (·.1.2) e])
    (fun q q' e => ⟨e, by rw [show st q = st q' from congrArg (·.1.2) e]⟩)
    (fun q => (ok.point _ _ (hi _)).dv) (fun q d => (ok.proof _ _ d (hi _)).dv) (fun _ _ n => (n trivial).elim) A _ hA
  have hN : A.Always (fun a b => a.1.1 = b.1.1 → a.1 = b.1) [] :=
    steps_always _ _ (fun q' q : Rq Q St X Str Os => q'.1 = q.1 → q' = q) (fun _ _ => rfl) _ [] [] (by simp)
      (w.byte_new P S v (w.A ω.1) _ _ _ 0 [] (by simp))
  rw [lz2_pat _ _ _ _ (fun q => ((q.1.1, st q), q.2)) (fun q => ((q.1.1, st q), q.2)) _ _ A [] [] (by simp)
    (always_mono (fun ⟨x, y⟩ ⟨x', y'⟩ h => ?_) A _ hN)] at a
  swap
  · by_cases e : x.1 = x'.1
    · obtain rfl : x = x' := h e
      exact ⟨⟨fun c => by cases show y = y' from congrArg Prod.snd c; rfl,
        fun c => by cases show y = y' from congrArg Prod.snd c; rfl⟩, fun _ =>
        ⟨fun c => by cases show y = y' from congrArg Prod.snd c; rfl,
        fun c => by cases show y = y' from congrArg Prod.snd c; rfl⟩⟩
    · exact ⟨iff_of_false (fun c => e (congrArg (·.1.1.1) c)) fun c => e (congrArg (·.1.1) c),
        fun _ => iff_of_false (fun c => e (congrArg (·.1.1) c)) fun c => e (congrArg (·.1.1) c)⟩
  have c := (le_abs_self _).trans (adv_two a b)
  have k : ∀ a a' : Rq Q St X Str Os × Fin cap → Rc, (∀ q n, w.ok ω.1 q → a (q, n) = a' (q, n)) →
      A.eval id a = A.eval id a' := fun a a' e => by
    have : w.fin P S N H atom True hl s ω a = w.fin P S N H atom True hl s ω a' :=
      w.run_congr P S (fun q o => congrArg (stepD _ · _) (funext fun n => e q n o)) _ _ _ _ _
    rw [tree_eval, tree_eval, this]
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp c).trans (add_le_add (le_of_eq ?_) le_rfl))
  · refine congrArg (fun f => (Law.map _ f).w true) (funext fun F => k _ _ fun q n ⟨x, e, o⟩ => ?_)
    show w.att q.2.2.1 _ _ = _
    simp only [att, st, j, e, o, if_true]
  · refine (retape A hN (fun q => (w.dec q.2.2.1).2.1) fun q => (w.T ω.1).att (st q) (i (st q))).trans ?_
    rw [w_map, Pr]
    refine E_congr _ fun F => ?_
    rw [k _ (fun q => w.sim cap ω.1 i F q.1.1 q.1.2.1 q.2) fun q n ⟨x, e, o⟩ => by simp only [sim, st, e]]

omit [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Os]
  [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂] in
theorem is_bit {b} {e : End U Bk} (h : e.is b = true) : e = .bit b := by
  cases e <;> simp_all [End.is]
/-- the chance over the seeds that the ledger game against A ends with b -/
def led (A : PrunedLedger.Adv U) (b : Bool) : ℝ := (unif (ν → Fin N)).Pr fun ρ =>
  PrunedLedger.gameR P S (PrunedLedger.envR S (KeyedHops.om H fun i => ρ (atom i))) A ⟨[], [], []⟩ ⟨[], []⟩ = b

theorem to_led {δ₁ δ₂ prf col prg stop star : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) {g : Test U}
    (c : narrow P ≤ g) (t : w.Terms P S N H atom R g prf col prg stop star) (o s b) :
    w.pr0 P S N H atom R True g s (End.is b) ≤ w.mean cap (fun td i F =>
      led P S N H atom ((w.B cap td i F).side P (·.tx H) o s) (xor o b))
        + (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + ((unif Td).bind w.base).w none) := by
  have a3 := (le_abs_self _).trans ((w.side P S N H atom cap (unif Tau) True g s (End.is b)).seed_hop R w.att)
  have a4 := (le_abs_self _).trans (t.prg s b)
  have a5 : ((unif Td).bind fun td => (w.side P S N H atom cap (ret (w.Fn td)) True g s (End.is b)).fresh
      R w.att).w true ≤ w.mean cap (fun td i F => led P S N H atom ((w.B cap td i F).side P (·.tx H) o s) (xor o b))
        + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + ((unif Td).bind w.base).w none := by
    rw [w_bind, w_bind, mean, ← E_const (unif Td) (√_), ← E_add, ← E_add]
    refine E_mono _ fun td => ?_
    rw [← E_const (w.base td) (Law.w _ true), ← E_const (w.base td) (√_), w_eq (w.base td), ← E_add, ← E_add]
    refine E_mono' _ fun x ho => ?_
    obtain ⟨L₁, L₂, ok⟩ := hid.two td
    cases x with
    | none =>
      rw [if_pos rfl, w_eq]
      exact (E_le _ fun a => by split_ifs <;> norm_num).trans (le_add_of_nonneg_left (by rw [Option.elim, zero_add]; positivity))
    | some i =>
      rw [if_neg nofun, add_zero]
      refine (w.sim_hop P S N H atom R h₁ h₂ ok i (hid.base td i ho) g s _).trans
        (add_le_add (E_mono _ fun F => ?_) le_rfl)
      simp only [tree_eval, led, Pr, draw, E_bind, E_ret, E_map]
      refine E_mono _ fun ρ => E_le _ fun ξ => ?_
      split_ifs with x y
      exacts [le_rfl, absurd (w.drop P S c (hv := True) (ξ := ξ) (fun n st => stepD ((w.T (w.Fn td)).res st)
        (w.sim cap (w.Fn td) i F n st) (List.finRange cap)) _ _ _ _ _ (is_bit x)) y, zero_le_one, le_rfl]
  rw [fresh_bind] at a3
  have := t.prf s b; have := t.col s b
  unfold pr0 at *
  linarith

theorem main_aux {δ₁ δ₂ prf col prg stop star : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) {g : Test U}
    (c : narrow P ≤ g) (t : w.Terms P S N H atom R g prf col prg stop star) (e)
    (hL : ∀ td i F, (w.base td).w (some i) ≠ 0 → ∀ o, led P S N H atom ((w.B cap td i F).side P (·.tx H) o false) true
      + led P S N H atom ((w.B cap td i F).side P (·.tx H) o true) false ≤ 1 + e td i F) (p : Bool → ℝ)
    (hp : let q := w.pr0 P S N H atom R True g
      ∀ s, p s ≤ q s (End.is true) + (q s End.isStop + q s End.isFound) ∧
        1 - p s ≤ q s (End.is false) + (q s End.isStop + q s End.isFound)) :
    |p false - p true| ≤ w.mean cap e + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) := by
  have a := w.to_led P S N H atom R h₁ h₂ hid c t
  have k := fun o => (w.mean_add (cap := cap) _ _).ge.trans ((w.mean_mono fun td i F h => hL td i F h o).trans
    (w.mean_add (cap := cap) (fun _ _ _ => 1) e).le)
  have y := w.mean_one (cap := cap)
  have u := w.pr0_stop P S N H atom R g
  have a1 := a false false true; have a2 := a false true false; have a3 := a true false false; have a4 := a true true true
  simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] at a1 a2 a3 a4
  rw [abs_le]
  constructor <;> linarith [k false, k true, (hp false).1, (hp false).2, (hp true).1, (hp true).2, u false, u true,
    t.stop false, t.stop true, t.star false, t.star true]
end WalkPrivacy.World
