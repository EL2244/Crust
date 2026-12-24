import NodeHiding.ByteGameHops
import NodeHiding.PremiseOrder
/-! The event "splice" through the hops. -/
open Classical
noncomputable section
namespace NodeHiding.World
open Reproofs Law MaskedHiding Adv
open PrunedLedger (Params Scheme Hash)
variable {U Q cap : ℕ} (P : Params) (S : Scheme ℕ) {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (N : ℕ) (H : Hash ℕ) {ν : Type} (atom : ℕ → ν)

theorem fewer {hl g : Halt U} {s τ ξ E a b} (A) : ∀ R h B n, w.run P S (hl.or g) s τ ξ E a A R h B n = some b →
    w.run P S g s τ ξ E a A R h B n = some b := by
  induction A with
  | out b => intro _ _ _ _ e; exact e
  | wit x y D k ih => intro _ _ _ _; exact ih _ _ _ _
  | move m o k ih =>
    intro R h B n
    simp only [run]
    generalize PrunedLedger.moveR P S E h B (m.move s) = r
    generalize cmOf _ _ = cm
    by_cases c : w.chk τ m o ∧ Agree P R cm m
    swap; · simp only [c, not_false_eq_true, if_true]; exact id
    by_cases c1 : ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, (hl.or g).f R cm B x.2
    · simp only [c, and_self, not_true, if_false, if_pos c1]; nofun
    have c2 : ¬ ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, g.f R cm B x.2 :=
      fun ⟨ch, m1, x, m2, e⟩ => c1 ⟨ch, m1, x, m2, .inr e⟩
    simp only [c, and_self, not_true, if_false, if_neg c1, if_neg c2]
    rcases r with ⟨_ | _ | _, h', B'⟩ <;> simp only []
    · exact ih _ _ _ _ _ _
    · exact ih _ _ _ _ _ _
    · split_ifs with d e1 e2 e2
      all_goals first
        | exact ih _ _ _ _ _ _ | exact id | exact absurd ⟨.inr e2.1, e2.2⟩ e1 | nofun

theorem Pr_both {α : Type} (μ : Law α) (f : α → _) (a : α → Rq Q St X Str Os × Fin cap → Rc) (hl g s) :
    let p := fun hl => μ.Pr fun x => w.fin P S N H atom hl s (f x) (a x) = none
    p g ≤ p (hl.or g) ∧ p (hl.or g) ≤ p hl + p g := by
  refine ⟨Pr_le μ fun x e => ?_, Pr_le_or μ (fun x e => ?_) le_rfl le_rfl⟩
  · cases k : w.fin P S N H atom (hl.or g) s (f x) (a x) with
    | none => rfl
    | some b => exact absurd (e.symm.trans (w.fewer P S _ _ _ _ _ k)) nofun
  · cases k : w.fin P S N H atom hl s (f x) (a x) with
    | none => exact .inl rfl
    | some b => exact .inr ((w.halt_or P S _ _ _ _ _ k).resolve_left fun c => absurd (e.symm.trans c) nofun)

variable [NeZero N] (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  [Finite Tau] [Nonempty Tau] [Finite Td] [Nonempty Td] [Finite St] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd]
  [Finite Dg] [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key]
  [Nonempty Key] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
variable [Finite ν]
theorem sim_back {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) {τ L₁ L₂} (ok : (w.T τ).Ok L₁ L₂ δ₁ δ₂) (i : St → In)
    (hi : ∀ st, (w.T τ).Valid st (i st)) {hl : Halt U} (hv : hl.v) (s v) :
    ((unif _).E fun F => (w.draw N (ret τ)).Pr fun ω => (w.tree P S N H atom cap hl s v ω).eval id
        (fun q => w.sim cap τ i F q.1.1 q.1.2.1 q.2) = true)
      ≤ ((w.side P S N H atom cap (ret τ) hl s v).fresh R w.att).w true + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) := by
  set g := w.side P S N H atom cap (ret τ) hl s v
  unfold Pr
  rw [E_comm, Side.fresh, w_bind, ← E_const g.μ (√_), ← E_add]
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
  have c := (le_abs_self _).trans (adv_two b a)
  have k : ∀ a a' : Rq Q St X Str Os × Fin cap → Rc, (∀ q n, w.ok ω.1 q → a (q, n) = a' (q, n)) →
      A.eval id a = A.eval id a' := fun a a' e => by
    have : w.fin P S N H atom hl s ω a = w.fin P S N H atom hl s ω a' :=
      w.run_congr P S hv (fun q o => congrArg (stepD _ · _) (funext fun n => e q n o)) _ _ _ _ _
    rw [tree_eval, tree_eval, this]
  refine le_trans (le_of_eq (Eq.symm ?_)) ((sub_le_iff_le_add'.mp c).trans (add_le_add (le_of_eq (Eq.symm ?_)) le_rfl))
  swap
  · refine congrArg (fun f => (Law.map _ f).w true) (funext fun F => k _ _ fun q n ⟨x, e, o⟩ => ?_)
    show w.att q.2.2.1 _ _ = _
    simp only [att, st, j, e, o, if_true]
  · refine (retape A hN (fun q => (w.dec q.2.2.1).2.1) fun q => (w.T ω.1).att (st q) (i (st q))).trans ?_
    rw [w_map, Pr]
    refine E_congr _ fun F => ?_
    rw [k _ (fun q => w.sim cap ω.1 i F q.1.1 q.1.2.1 q.2) fun q n ⟨x, e, o⟩ => by simp only [sim, st, e]]

theorem both_ways {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) {hl : Halt U} (hv : hl.v) (s v) :
    let t := w.hops P S N H atom R hl s v + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂)))
    w.pr0 P S N H atom R hl s v ≤ w.pr1 P S N H atom cap hl s v + t + ((unif Td).bind w.base).w none ∧
    w.pr1 P S N H atom cap hl s v ≤ w.pr0 P S N H atom R hl s v + t := by
  have a3 := abs_le.mp ((w.side P S N H atom cap (unif Tau) hl s v).seed_hop R w.att)
  have a4 := abs_le.mp (le_refl (NodeHiding.prg w.Fn fun τ => (w.side P S N H atom cap (ret τ) hl s v).fresh R w.att))
  have a5 : ((unif Td).bind fun td => (w.side P S N H atom cap (ret (w.Fn td)) hl s v).fresh
      R w.att).w true ≤ w.pr1 P S N H atom cap hl s v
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
      exact w.sim_hop P S N H atom R h₁ h₂ ok i (hid.base td i ho) hv s _
  have a6 : w.pr1 P S N H atom cap hl s v ≤ ((unif Td).bind fun td =>
      (w.side P S N H atom cap (ret (w.Fn td)) hl s v).fresh R w.att).w true + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂))) := by
    rw [w_bind, pr1, mean, ← E_const (unif Td) (√_), ← E_add]
    refine E_mono _ fun td => ?_
    rw [← E_const (w.base td) (_ + _)]
    refine E_mono' _ fun o ho => ?_
    obtain ⟨L₁, L₂, ok⟩ := hid.two td
    cases o with
    | none => exact add_nonneg (Law.nonneg _ _) (Real.sqrt_nonneg _)
    | some i => exact w.sim_back P S N H atom R h₁ h₂ ok i (hid.base td i ho) hv s _
  rw [fresh_bind] at a3
  unfold pr0 hops
  constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]

theorem moves {δ₁ δ₂ t stop : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (hid : w.Hides δ₁ δ₂) (g : Halt U) (s)
    (t1 : w.hops P S N H atom R invalid s none ≤ t) (t2 : w.hops P S N H atom R (invalid.or g) s none ≤ t)
    (st : w.pr0 P S N H atom R invalid s none + ((unif Td).bind w.base).w none ≤ stop) :
    w.pr0 P S N H atom R g s none ≤ w.pr1 P S N H atom cap g s none + 2 * (t + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂)))) + stop ∧
    w.pr1 P S N H atom cap g s none ≤ w.pr0 P S N H atom R g s none + (t + √(2 * ((Q * cap : ℕ) * (δ₁ + δ₂)))) + stop := by
  have a := w.both_ways P S N H atom R h₁ h₂ hid (hl := invalid) trivial s none
  have b := w.both_ways P S N H atom R h₁ h₂ hid (hl := invalid.or g) (Or.inl trivial) s none
  obtain ⟨z, e⟩ := w.pr0_eq P S N H atom R
  have c0 : w.pr0 P S N H atom R g s none ≤ w.pr0 P S N H atom R (invalid.or g) s none := by
    rw [e, e]; exact E_mono _ fun κ => (w.Pr_both P S N H atom _ id (fun _ => z κ) invalid g s).1
  have d0 : w.pr0 P S N H atom R (invalid.or g) s none
      ≤ w.pr0 P S N H atom R invalid s none + w.pr0 P S N H atom R g s none := by
    rw [e, e, e, ← E_add]; exact E_mono _ fun κ => (w.Pr_both P S N H atom _ id (fun _ => z κ) invalid g s).2
  have c1 : w.pr1 P S N H atom cap g s none ≤ w.pr1 P S N H atom cap (invalid.or g) s none :=
    w.mean_mono fun td i F _ => by
      simp only [tree_eval, decide_eq_true_eq]; exact (w.Pr_both P S N H atom _ id _ invalid g s).1
  have d1 : w.pr1 P S N H atom cap (invalid.or g) s none
      ≤ w.pr1 P S N H atom cap invalid s none + w.pr1 P S N H atom cap g s none := by
    rw [pr1, pr1, pr1, ← mean_add]
    refine w.mean_mono fun td i F _ => ?_
    simp only [tree_eval, decide_eq_true_eq]; exact (w.Pr_both P S N H atom _ id _ invalid g s).2
  have := ((unif Td).bind w.base).nonneg none
  constructor <;> linarith [a.1, a.2, b.1, b.2]
end NodeHiding.World
