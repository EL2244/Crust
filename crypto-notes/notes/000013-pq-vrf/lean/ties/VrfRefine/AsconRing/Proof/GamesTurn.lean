import VrfRefine.AsconRing.Statement.Games
import VrfRefine.AsconRing.Proof.GamesMean
import VrfRefine.AsconRing.Proof.GamesIdeal
/-! # From the crate's hash calls to the model's oracles -/
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Function Vrf.Ring Vrf.Ring.Code Vrf.Nizk MeasureTheory
open Vrf.Core hiding table
open Vrf.Vole (val fixed_eq_val val_via val_map val_each val_call)
theorem val_model (S : Setup) (ℓ X M) (u : S.Outputs ℓ X M) (t : (y : (S.blocks ℓ X M u).Call) → (S.blocks ℓ X M u).Ans y) (b) :
    val (fun z => val t ((S.blocks ℓ X M u).run z)) ((S.blocks ℓ X M u).model b) = ((S.blocks ℓ X M u).split b fun j => t ⟨b, j⟩).1 := by
  simp only [Blocks.run, val_map, val_each, val_call]
  rcases b with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl
variable {ω : setup.Outputs lanes In Bytes} {α β C : Type} {RC : C → Type}
abbrev Tabs (ω) := (y : _) → Calls ω y
theorem blocks_exact : (blocks ω).Exact design.ν := setup.blocks_exact lanes In Bytes ω
def under (t : Tabs ω) : (z : _) → Hashes z := fun z => val t (run ω z)
def spare (t : Tabs ω) (b : (blocks ω).B) : (blocks ω).E b := ((blocks ω).split b fun j => t (.inl (.inr ⟨b, j⟩))).2
/-- The crate's calls, once the spare bits are fixed. -/
def backAt (x : (b : (blocks ω).B) → (blocks ω).E b) (y) : Prog _ Hashes (Calls ω y) := (back ω y).via (Keeps.plug x)
theorem run_noDraw (z) : NoDraw (run ω z) := by
  rcases z with (z | z) | a
  · exact fun _ => trivial
  · exact Hop.noDraw_via (Hop.noDraw_via (Hop.noDraw_map _ (Hop.noDraw_each fun _ _ => trivial)) fun _ _ => trivial) fun _ _ => trivial
  · exact fun _ => trivial
theorem under_hash (t : Tabs ω) (z) : under t (.inl (.inr z)) = val (fun y => t (.inl (.inr y))) ((blocks ω).run z) := by
  erw [under, run, up, own, val_via, val_via]; rfl
theorem fixed_backAt (t : Tabs ω) (y) : fixed (under t) (backAt (spare t) y) = .pure (t y) := by
  rcases y with (z | y) | a
  · rfl
  · erw [backAt, back, Blocks.backBy.eq_1, via_via]
    refine (Vrf.Math.fixed_via _ _ (Vrf.Math.join (fun z => under t (.inl (.inr z))) (spare t)) (by rintro (z | b) <;> rfl) _).trans
      ((Blocks.fixed_back blocks_exact ..).trans (congrArg PMF.pure ?_))
    rw [funext (under_hash t)]
    erw [Blocks.table.eq_1, val_model]
    exact congrFun (((blocks ω).split y.1).symm_apply_apply fun j => t (.inl (.inr ⟨y.1, j⟩))) y.2
  · rfl
def law (z) : PMF (Hashes z) := match z with
  | .inl (.inl (.inl _)) => unif Block | .inl (.inl (.inr _)) => .pure () | .inl (.inr z) => design.ν z | .inr _ => unif Out
instance (y) : DiscreteMeasurableSpace (Calls ω y) := ⟨fun _ => trivial⟩
/-- A game of the model around an attacker with private spare bits is a mean over the tables of the crate's calls. -/
theorem mean_turn {p : Prog _ Hashes Prop} {P} (k : Keeps (fun b => unif ((blocks ω).E b)) p P) :
    let f t := (Env.fixed (under t)).Pr (P (spare t)); Integrable f (uniform ω) ∧ ∫ t, f t ∂uniform ω = (design.hashes Out).Pr p := by
  obtain ⟨r, e, e'⟩ := id k
  let un : (c : _) → Prog _ (Calls ω) (Two Hashes (blocks ω).E c) := fun
    | .inl z => run ω z
    | .inr b => (fun v => ((blocks ω).split b v).2) <$> each _ fun j => call (R := Calls ω) (.inl (.inr ⟨b, j⟩))
  have a (t : Tabs ω) : fixed t (r.via un) = fixed (under t) (P (spare t)) := by
    rw [← e', Vrf.Math.fixed_via _ _ (Vrf.Math.join (under t) (spare t)) ?_,
      Vrf.Math.fixed_via _ _ (Vrf.Math.join (under t) (spare t)) (by rintro (z | b) <;> rfl)]
    rintro (z | b)
    · exact fixed_eq_val _ (run_noDraw z)
    · have n : NoDraw (un (.inr b)) := Hop.noDraw_map _ (Hop.noDraw_each fun j => Hop.noDraw_call (V := Calls ω) (.inl (.inr ⟨b, j⟩)))
      refine (fixed_eq_val _ n).trans ?_
      erw [val_map, val_each]; rfl
  intro f
  have m := (Proof.means _ (Calls ω)).2 (fun y => unif (Calls ω y)) (r.via un)
  have j : f = fun t => (Env.fixed t).Pr (r.via un) := funext fun t => by simp only [f, Vrf.Math.fixed_pr, a]
  rw [j]
  refine ⟨m.1, m.2.symm.trans ?_⟩
  rw [Env.Pr.eq_1 (design.hashes Out), hashes_random design law (fun _ => rfl) (fun _ => rfl) fun _ => rfl]
  have := setup.countable lanes In Bytes
  refine pr_blocks blocks_exact law _ ?_ (fun _ => rfl) (fun _ => unif_inst) (fun _ => unif_inst) k fun g s x => ?_
  · rintro (a | e)
    exacts [unif_inst, e.elim]
  · rw [a]
    congr 1
    · funext z
      rcases z with (z | z) | z
      exacts [rfl, (under_hash ..).trans (Blocks.val_run blocks_exact g x z), rfl]
    · congr 1; funext b
      exact congrArg Prod.snd (((blocks ω).split b).apply_symm_apply (val g ((blocks ω).model b), x b))
theorem below {p : Prog _ Hashes Prop} {P} (k : Keeps (fun b => unif ((blocks ω).E b)) p P) {f : Tabs ω → ℝ} {b : ℝ}
    (h : ∀ t, f t ≤ (Env.fixed (under t)).Pr (P (spare t))) (h' : (design.hashes Out).Pr p ≤ b) : Below f b :=
  ⟨_, h, (mean_turn k).1, (mean_turn k).2.trans_le h'⟩
theorem keeps_turned (A : Unit → Prog _ (Calls ω) α) : Keeps (fun b => unif ((blocks ω).E b)) (turned A ()) fun x => (A ()).via (backAt x) := by
  exact ⟨_, rfl, fun _ => via_via ..⟩
theorem keeps_turn (p : Prog _ (Two (Calls ω) RC) α) : Keeps (fun b => unif ((blocks ω).E b)) (turn p) fun x => p.via (lift (backAt x)) := by
  refine ⟨_, rfl, fun x => (via_via ..).trans (congrArg (Prog.via · p) (funext fun c => ?_))⟩
  rcases c with y | c
  · refine (via_via ..).trans (Eq.trans (congrArg (Prog.via · (back ω y)) (funext fun c => ?_)) (via_via ..).symm)
    rcases c with z | b
    exacts [Keeps.up_plug .., rfl]
  · exact Keeps.up_plug ..
theorem keeps_carried {n : ℕ} (f : α → β) (A : strings.Player (Calls ω) n α) (k) : Keeps (fun b => unif ((blocks ω).E b)) (carried f A k)
    fun x => (strings.relay n false f).run (fun pk => (A pk).via (lift (backAt x))) k :=
  keeps_run _ (P := fun x pk => (A pk).via (lift (backAt x))) (fun _ => keeps_turn _) k

/-! ## Counts -/
theorem back_calls {o} {k : ℕ} (y) (h : ∀ z, (o (.inl (.inr z))).toNat * 2 ≤ k ∨ ∀ b, y ≠ .inl (.inr b))
    (h₁ : ∀ z, y = .inl (.inl z) → (o (.inl (.inl z))).toNat ≤ k) (h₂ : ∀ a, y = .inr a → (o (.inr a)).toNat ≤ k) :
    (back ω y).Calls (Sum.elim o fun _ => false) k := by
  rcases y with (z | y) | a
  · exact ⟨h₁ z rfl, fun _ => trivial⟩
  · by_cases j : 2 ≤ k
    · exact Scheme.calls_backBy (S := design) blocks_exact (k := 1) (j := fun z => call (R := Hashes) (.inl (.inr z))) (fun _ => .call_one _) y j
    · refine Scheme.calls_backBy (S := design) blocks_exact (k := 0) (j := fun z => call (R := Hashes) (.inl (.inr z))) (fun z => .call_zero ?_ _) y (Nat.zero_le _)
      have := (h z).resolve_right fun e => e y rfl
      by_contra n; simp only [Bool.not_eq_false] at n; simp [n] at this; omega
  · exact ⟨h₂ a rfl, fun _ => trivial⟩
theorem turned_calls {A : Unit → Prog _ (Calls ω) α} {o o'} {k m : ℕ} (h : (A ()).Calls o' m)
    (e : ∀ y, (back ω y).Calls (Sum.elim o fun _ => false) (k * (o' y).toNat)) : (turned A ()).Calls o (k * m) :=
  calls_aside _ (.via e h)
theorem turn_calls {p : Prog _ (Two (Calls ω) RC) α} {o o'} {k m : ℕ} (h : p.Calls o' m)
    (e : ∀ y, (back ω y).Calls (Sum.elim (fun z => o (.inl z)) fun _ => false) (k * (o' (.inl y)).toNat))
    (e' : ∀ c, (o (.inr c)).toNat ≤ k * (o' (.inr c)).toNat) : (turn p).Calls o (k * m) := by
  refine calls_aside _ (.via (fun c => ?_) h)
  rcases c with y | c
  · exact calls_via (by rintro (z | b) <;> exact ⟨le_rfl, fun _ => trivial⟩) (e y)
  · exact ⟨e' c, fun _ => trivial⟩
end VrfRefine.AsconRing
