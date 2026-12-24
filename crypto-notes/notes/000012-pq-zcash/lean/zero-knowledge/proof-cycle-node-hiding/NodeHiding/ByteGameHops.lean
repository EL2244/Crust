import NodeHiding.ByteGameTerms
import NodeHiding.ByteGameRuns
import NodeHiding.SeededHops
import NodeHiding.LazyDraws
import MaskedHiding.ConditionalBounds
/-! The hops. -/
open Classical
noncomputable section
namespace NodeHiding.World
open Reproofs Law MaskedHiding Adv
open PrunedLedger (Params Scheme Hash)
variable {U Q cap : ℕ} (P : Params) (S : Scheme ℕ) {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (N : ℕ) (H : Hash ℕ) {ν : Type} (atom : ℕ → ν)

def fin (hl : Halt U) (s : Bool) (ω : Tau × (ν → Fin N) × Ξ) (a : Rq Q St X Str Os × Fin cap → Rc) : Option Bool :=
  w.run P S hl s ω.1 ω.2.2 (PrunedLedger.envR S (KeyedHops.om H fun i => ω.2.1 (atom i)))
    (fun q => stepD ((w.T ω.1).res q.2.1) (fun i => a (q, i)) (List.finRange cap)) (w.A ω.1)
    ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], []⟩ 0
theorem tree_eval (hl s v ω a) :
    (w.tree P S N H atom cap hl s v ω).eval id a = decide (w.fin P S N H atom hl s ω a = v) := by
  rw [tree, steps_eval, byte_eval]; rfl

theorem Pr_halt {α : Type} (μ : Law α) (f : α → _) (a : α → Rq Q St X Str Os × Fin cap → Rc) (hl g s b) :
    (μ.Pr fun x => w.fin P S N H atom hl s (f x) (a x) = some b)
      ≤ (μ.Pr fun x => w.fin P S N H atom (hl.or g) s (f x) (a x) = some b)
        + μ.Pr fun x => w.fin P S N H atom g s (f x) (a x) = none :=
  Pr_le_or μ (fun _ => w.halt_or P S _ _ _ _ _) le_rfl le_rfl

variable [NeZero N] (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key]
  [Nonempty Key] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
section
variable [Finite ν]
theorem pr0_eq : ∃ a : (Fin Q → Wd) → Rq Q St X Str Os × Fin cap → Rc, ∀ hl s v, w.pr0 P S N H atom R hl s v
    = (unif _).E fun κ => (w.draw N (unif Tau)).Pr fun ω => w.fin P S N H atom hl s ω (a κ) = v := by
  let g := w.side P S N H atom cap (unif Tau) never false none
  refine ⟨fun κ q => g.ans R w.att (R.tab (R.sd (g.strs R κ q) (g.inp q))) q, fun hl s v => ?_⟩
  rw [pr0, Side.real, w_bind]
  refine E_congr _ fun κ => ?_
  rw [← w_dec]
  exact congrArg (fun f => (Law.map _ f).w true) (funext fun ω => (w.tree_eval P S N H atom hl s v ω _).trans (by congr))

theorem pr0_halt (hl g s b) : w.pr0 P S N H atom R hl s (some b)
    ≤ w.pr0 P S N H atom R (hl.or g) s (some b) + w.pr0 P S N H atom R g s none := by
  obtain ⟨a, e⟩ := w.pr0_eq P S N H atom R
  rw [e, e, e, ← E_add]
  exact E_mono _ fun κ => w.Pr_halt P S N H atom _ id (fun _ => a κ) hl g s b

theorem pr0_not (s) : w.pr0 P S N H atom R never s (some false) = 1 - w.pr0 P S N H atom R never s (some true) := by
  obtain ⟨a, e⟩ := w.pr0_eq P S N H atom R
  rw [e, e, ← E_const (unif (Fin Q → Wd)) 1, ← E_sub]
  refine E_congr _ fun κ => ?_
  rw [← Pr_not]
  refine congrArg _ (funext fun ω => propext ?_)
  have : w.fin P S N H atom never s ω (a κ) ≠ none := w.never_some P S _ _ _ _ _
  generalize w.fin P S N H atom never s ω (a κ) = o at this
  rcases o with _ | _ | _ <;> simp at this ⊢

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

theorem pr1_halt (hl g s b) : w.pr1 P S N H atom cap hl s (some b)
    ≤ w.pr1 P S N H atom cap (hl.or g) s (some b) + w.pr1 P S N H atom cap g s none := by
  rw [pr1, pr1, pr1, ← mean_add]
  refine w.mean_mono fun td i F _ => ?_
  simp only [tree_eval, decide_eq_true_eq]
  exact w.Pr_halt P S N H atom _ id _ hl g s b

theorem never_zero (s) : w.pr0 P S N H atom R never s none = 0 ∧ w.pr1 P S N H atom cap never s none = 0 := by
  obtain ⟨a, e⟩ := w.pr0_eq P S N H atom R
  have n : ∀ ω a, ¬ w.fin (cap := cap) P S N H atom never s ω a = none := fun ω a => w.never_some P S _ _ _ _ _
  refine ⟨by simp only [e, Pr, n, if_false, E_const], ?_⟩
  simp only [pr1, mean, tree_eval, decide_eq_true_eq, Pr, n, if_false, E_const]
  rw [← E_const (unif Td) 0]
  refine E_congr _ fun td => ?_
  rw [← E_const (w.base td) 0]
  exact E_congr _ fun o => by cases o <;> simp

theorem fresh_bind (μ hl s v) : (w.side P S N H atom cap μ hl s v).fresh R w.att
    = μ.bind fun τ => (w.side P S N H atom cap (ret τ) hl s v).fresh R w.att :=
  ext_E fun f => by simp only [Side.fresh, side, draw, E_bind, E_ret, E_map]; rfl

theorem sim_hop {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) {τ L₁ L₂} (ok : (w.T τ).Ok L₁ L₂ δ₁ δ₂) (i : St → In)
    (hi : ∀ st, (w.T τ).Valid st (i st)) {hl : Halt U} (hv : hl.v) (s v) :
    ((w.side P S N H atom cap (ret τ) hl s v).fresh R w.att).w true ≤ ((unif _).E fun F =>
      (w.draw N (ret τ)).Pr fun ω => (w.tree P S N H atom cap hl s v ω).eval id
        (fun q => w.sim cap τ i F q.1.1 q.1.2.1 q.2) = true) + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) := by
  set g := w.side P S N H atom cap (ret τ) hl s v
  unfold Pr
  rw [E_comm, Side.fresh, w_bind, ← E_const (w.draw (ν := ν) N (ret τ)) (√_), ← E_add]
  refine E_mono' _ fun ω hω => ?_
  obtain rfl : ω.1 = τ := by
    obtain ⟨t, a, b⟩ := supp_bind hω
    obtain ⟨ρ, -, b⟩ := supp_bind b
    obtain ⟨ξ, -, rfl⟩ := supp_map b
    exact (supp_ret a).symm
  let A := w.tree P S N H atom cap hl s v ω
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
    have : w.fin P S N H atom hl s ω a = w.fin P S N H atom hl s ω a' :=
      w.run_congr P S hv (fun q o => congrArg (stepD _ · _) (funext fun n => e q n o)) _ _ _ _ _
    rw [tree_eval, tree_eval, this]
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp c).trans (add_le_add (le_of_eq ?_) le_rfl))
  · refine congrArg (fun f => (Law.map _ f).w true) (funext fun F => k _ _ fun q n ⟨x, e, o⟩ => ?_)
    show w.att q.2.2.1 _ _ = _
    simp only [att, st, j, e, o, if_true]
  · refine (retape A hN (fun q => (w.dec q.2.2.1).2.1) fun q => (w.T ω.1).att (st q) (i (st q))).trans ?_
    rw [w_map, Pr]
    refine E_congr _ fun F => ?_
    rw [k _ (fun q => w.sim cap ω.1 i F q.1.1 q.1.2.1 q.2) fun q n ⟨x, e, o⟩ => by simp only [sim, st, e]]

theorem to_one {δ₁ δ₂ prf col prg stop star : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) {g₀ g₁}
    (t : w.Terms P S N H atom R g₀ g₁ prf col prg stop star) (s b) : w.pr0 P S N H atom R never s (some b)
      ≤ w.pr1 P S N H atom cap ((invalid.or g₀).or g₁) s (some b)
        + (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) := by
  have a1 := w.pr0_halt P S N H atom R never invalid s b
  rw [show never.or invalid = invalid by simp [Halt.or, never, invalid]] at a1
  have a2 := w.pr0_halt P S N H atom R invalid g₀ s b
  have a3 := (le_abs_self _).trans ((w.side P S N H atom cap (unif Tau) (invalid.or g₀) s (some b)).seed_hop R w.att)
  have a4 := (le_abs_self _).trans (t.prg s b)
  have a5 : ((unif Td).bind fun td => (w.side P S N H atom cap (ret (w.Fn td)) (invalid.or g₀) s (some b)).fresh
      R w.att).w true ≤ w.pr1 P S N H atom cap (invalid.or g₀) s (some b)
        + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + ((unif Td).bind w.base).w none := by
    rw [w_bind, w_bind, pr1, mean, ← E_const (unif Td) (√_), ← E_add, ← E_add]
    refine E_mono _ fun td => ?_
    rw [← E_const (w.base td) (Law.w _ true), ← E_const (w.base td) (√_), w_eq (w.base td), ← E_add, ← E_add]
    refine E_mono' _ fun o ho => ?_
    obtain ⟨L₁, L₂, ok⟩ := hid.two td
    cases o with
    | none =>
      rw [if_pos rfl, w_eq]
      exact (E_le _ fun a => by split_ifs <;> norm_num).trans (le_add_of_nonneg_left (by rw [Option.elim, zero_add]; positivity))
    | some i =>
      rw [if_neg nofun, add_zero]
      exact w.sim_hop P S N H atom R h₁ h₂ ok i (hid.base td i ho) (hl := invalid.or g₀) (Or.inl trivial) s _
  have a6 := w.pr1_halt (cap := cap) P S N H atom (invalid.or g₀) g₁ s b
  rw [fresh_bind] at a3
  have := t.prf s b; have := t.col s b; have := t.stop s; have := t.star s
  unfold pr0 at *
  linarith
end

variable [Fintype ν] [DecidableEq ν]
theorem to_box {hl : Halt U} (c : hl.Covers P) (s b) : w.pr1 P S N H atom cap hl s (some b) ≤ w.mean cap fun td i F =>
    let r : ℝ := PrunedLedger.realFixed P S N H atom ((w.B cap td i F).side P s); if b then r else 1 - r := by
  refine w.mean_mono fun td i F _ => ?_
  have r : (PrunedLedger.realFixed P S N H atom ((w.B cap td i F).side P s) : ℝ) = (unif (ν → Fin N)).Pr fun ρ =>
      PrunedLedger.gameR P S (PrunedLedger.envR S (KeyedHops.om H fun i => ρ (atom i))) ((w.B cap td i F).side P s) ⟨[], [], []⟩ ⟨[], []⟩ = true := by
    rw [PrunedLedger.realFixed, Pr, E_unif, Finset.expect_eq_sum_div_card]
    push_cast [KeyedHops.ind, apply_ite (Rat.cast : ℚ → ℝ)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by congr
  have : ((w.draw N (ret (w.Fn td))).Pr fun ω => (w.tree P S N H atom cap hl s (some b) ω).eval id
      (fun q => w.sim cap (w.Fn td) i F q.1.1 q.1.2.1 q.2) = true) ≤ (unif (ν → Fin N)).Pr fun ρ =>
      PrunedLedger.gameR P S (PrunedLedger.envR S (KeyedHops.om H fun i => ρ (atom i))) ((w.B cap td i F).side P s) ⟨[], [], []⟩ ⟨[], []⟩ = b := by
    simp only [tree_eval, decide_eq_true_eq, Pr, draw, E_bind, E_ret, E_map]
    refine E_mono _ fun ρ => E_le _ fun ξ => ?_
    split_ifs with x y
    exacts [le_rfl, absurd (w.drop P S c (ξ := ξ) (fun n st => stepD ((w.T (w.Fn td)).res st)
      (w.sim cap (w.Fn td) i F n st) (List.finRange cap)) _ _ _ _ _ x) y, zero_le_one, le_rfl]
  refine this.trans (le_of_eq ?_)
  cases b
  · simp only [r, ← Pr_not, Bool.not_eq_true, Bool.false_eq_true, if_false]
  · simp only [r, if_true]

theorem ledger_privacy {δ₁ δ₂ prf col prg stop star : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) {g₀ g₁ : Halt U}
    (c : (g₀.or g₁).Covers P) (t : w.Terms P S N H atom R g₀ g₁ prf col prg stop star) (e)
    (hL : ∀ td i F, (w.base td).w (some i) ≠ 0 → ((|PrunedLedger.realFixed P S N H atom ((w.B cap td i F).side P false)
      - PrunedLedger.realFixed P S N H atom ((w.B cap td i F).side P true)| : ℚ) : ℝ) ≤ e td i F) :
    |w.pr0 P S N H atom R never false (some true) - w.pr0 P S N H atom R never true (some true)|
      ≤ w.mean cap e + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) := by
  have c' : ((invalid.or g₀).or g₁).Covers P := fun R cm B Y h => (c R cm B Y h).imp_left .inr
  have a := fun s b => (w.to_one P S N H atom R h₁ h₂ hid t s b).trans (add_le_add (w.to_box P S N H atom c' s b) le_rfl)
  have k : ∀ s, w.pr0 P S N H atom R never s (some true) - w.pr0 P S N H atom R never (!s) (some true)
      ≤ w.mean cap e + 2 * (prf + col + prg + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) + stop + star) := fun s => by
    have x := add_le_add (a s true) (a (!s) false)
    rw [pr0_not, add_add_add_comm, ← mean_add] at x
    have y := w.mean_one (cap := cap)
    have z := (w.mean_add (cap := cap) (fun _ _ _ => 1) e).le
    have u := x.trans (add_le_add (w.mean_mono (g := fun td i F => 1 + e td i F) fun td i F h => by
      have := hL td i F h
      push_cast at this
      have := abs_le.mp this
      cases s <;> simp only [if_true, Bool.false_eq_true, if_false, Bool.not_false, Bool.not_true] <;> linarith) le_rfl)
    linarith
  have k0 := k false; have k1 := k true
  rw [abs_le]; constructor <;> simp only [Bool.not_false, Bool.not_true] at k0 k1 <;> linarith
end NodeHiding.World
