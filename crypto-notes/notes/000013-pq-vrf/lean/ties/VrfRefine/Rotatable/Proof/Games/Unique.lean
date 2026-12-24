import VrfRefine.Rotatable.Proof.Games.Sound
import Vrf.Transparency.Proof.Bytes.Bits
import Vrf.Transparency.Proof.BytesField
import Vrf.Math.Forced
/-! # Forks, collisions and rotations -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
variable {cap : ℕ} {long : Bool} {g : Table cap}

/-- A lookup in the model. -/
def look (h : Builds long) (pk x : Octets) (π : Among) : Run cap (Option F320) :=
  if e : (π.1 ++ x :: π.2.1).length ≤ Usize.max then (·.bind (·[π.1.length]?)) <$> judge h (.labels pk (.from _ e)) π.2.2 else pure none
theorem noDraw_look (h : Builds long) (pk x π) : NoDraw (look (cap := cap) h pk x π) := by
  unfold look; split; exacts [noDraw_map _ (noDraw_judge _ _ _), trivial]
theorem verify_eq (h : Builds long) {X : Ext} (V : Verifies g long) (A : Audits g long) (pk x : Octets) (π : Among) :
    ((if e : (π.1 ++ x :: π.2.1).length ≤ Usize.max then got (verdict long (.labels pk (.from _ e)) π.2.2) else none).bind
      fun y => y[π.1.length]?) = val g (look h pk x π) := by
  simp only [look]; split
  · rw [val_map, verdict_eq h V A, got_ok]
  · rfl
theorem looked {h : Builds long} {ts l} {ks : List (Key long)} {pk x π v} (k : ∀ t π, (long, t, π) ∈ ts → ∀ y ∈ val g (judge h t π),
    ∃ k : Keys2 long, k.1 ∈ ks ∧ k.2 ∈ ks ∧ Opens g long l k t y) (s : offer long pk x π ⊆ ts) (e : val g (look h pk x π) = some v) :
    ∃ p ∈ val g (readPub (bytes pk.val)), p ∈ l ∧ ∃ k ∈ ks, (keys long).opens p k ∧
      v = (keys long).label k p (val g (input (bytes x.val))) := by
  unfold look at e; split at e
  swap; · cases e
  rw [val_map] at e
  obtain ⟨y, j, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨k, m, -, p, a, b, c, rfl⟩ := k _ _ (s (by rw [offer, dif_pos ‹_›]; exact .head _)) y j
  exact ⟨p, a, b, k.1, m, c, by simpa using Eq.symm e⟩
theorem pr_none {α : Type} (A : Run cap α) : (Env.random (law cap)).Pr (A >>= fun _ => pure False) = 0 :=
  Vrf.Nizk.pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => id)
theorem names_apart {α : Type} (hc : 320 ≤ cap) {A : Run cap α} {q} (a : Asks A q) (x x' : α → Octets) : (Env.random (law cap)).Pr (A >>= fun r => do
    let u ← input (bytes (x r).val); let u' ← input (bytes (x' r).val); pure (x r ≠ x' r ∧ u = u')) ≤ (q + 2) ^ 2 / 2 ^ 321 := by
  refine (Vrf.Forced.collide (A := fun _ => A) (watch := fun _ => true) (n := 2) ((Hop.meets _ _ _ _ _).1 _ q fun _ => a)
    (fun _ => lawCalls_bind (lawCalls_map _ (calls_H _ _)) fun _ => lawCalls_bind (b := 0) (lawCalls_map _ (calls_H _ _)) fun _ => by trivial)
    (fun _ y => y.val % 2 ^ 320) (γ := 1 / 2 ^ 320) (by positivity) (fun z z' y' _ _ _ => ?_) fun g r y m w k => ?_).trans ?_
  · refine (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_ind _ _ ▸ mean_ind_le_one _ _)) (by positivity)).2 ?_
    refine (chance_frac _).trans_le (le_trans (frac_mono fun v e => ?_) (frac_field (a := 0) (n := 320) hc (y'.val % 2 ^ 320)))
    rw [field_zero]; exact e
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨n, e⟩ := w
    have := congrArg num320 e
    rw [num320_el, num320_el, Nat.mod_mod, Nat.mod_mod] at this
    exact n (Slice.ext _ _ (Rust.bytes_injective (Pt.input.inj (k ⟨_, _⟩ (.tail _ (.head _)) ⟨_, _⟩ (.head _) this))))
  · simp only [Gains.counted]; push_cast
    rw [pow_succ (2 : ℝ) 320, div_mul_div_comm, mul_one, mul_comm (2 : ℝ)]
    gcongr; nlinarith
theorem bound_mono {f : Table cap → ℝ} {A ε ε'} (h : Bound long f A ε) (l : ε ≤ ε') : Bound long f A ε' := fun a D q m w =>
  ⟨⟨(h a D q m w).1.1, (h a D q m w).1.2.trans (add_le_add le_rfl l)⟩, (h a D q m w).2⟩

variable (ex : Extracts) (lw : Lawful) (cr : Crate) (h : ∀ long, Builds long) (V : ForAll Verifies) (Au : ForAll Audits)
include ex lw cr h V Au
theorem unique_of : InRom Unique := fun cap F hc hF long odd A => by
  have nw (x : (Octets × Octets × Among) × Among) : NoDraw (do
      let v ← look (h long) x.1.1 x.1.2.1 x.1.2.2; let v' ← look (h long) x.1.1 x.1.2.1 x.2
      pure (v ≠ none ∧ v' ≠ none ∧ v ≠ v') : Run cap Prop) :=
    noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => trivial
  rw [← pr_none (A ())]
  refine bound_of ex lw cr hc nw (fun _ => trivial) (fun g => ?_) ?_
  · rw [pr_val g _ nw]
    simp only [Vrf.Core.Verifier.forks, val_bind, val_pure]
    congr 2; funext a
    rw [verify_eq (h long) (V cap g _ _ hc (hF g)) (Au cap g _ _ hc (hF g)), verify_eq (h long) (V cap g _ _ hc (hF g)) (Au cap g _ _ hc (hF g))]
    rfl
  · rintro g x _ ⟨l, ks, k, one⟩ w
    simp only [val_bind, val_pure] at w
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 w.1
    obtain ⟨v', e'⟩ := Option.ne_none_iff_exists'.1 w.2.1
    obtain ⟨p, a, b, k₁, m, o, rfl⟩ := looked k (List.subset_append_left ..) e
    obtain ⟨p', a', -, k₂, m', o', rfl⟩ := looked k (List.subset_append_right ..) e'
    cases Option.mem_unique a a'
    cases one _ p a b _ m _ m' o o'
    exact w.2.2 (e.trans e'.symm)
theorem apart_of : InRom Apart := fun cap F hc hF long odd A q a => by
  have nw (x : Octets × (Octets × Among) × Octets × Among) : NoDraw (do
      let v ← look (h long) x.1 x.2.1.1 x.2.1.2; let v' ← look (h long) x.1 x.2.2.1 x.2.2.2
      pure ((x.1, x.2.1.1) ≠ (x.1, x.2.2.1) ∧ v ≠ none ∧ v = v') : Run cap Prop) :=
    noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => trivial
  refine bound_mono (bound_of ex lw cr hc nw (fun _ => noDraw_bind (noDraw_input _) fun _ => noDraw_bind (noDraw_input _) fun _ => by trivial)
    (fun g => ?_) ?_) (names_apart (le_trans (by norm_num) hc) a (·.2.1.1) (·.2.2.1))
  · rw [pr_val g _ nw]
    simp only [Vrf.Core.Verifier.collides, val_bind, val_pure, bind_map_left]
    congr 2; funext a
    rw [verify_eq (h long) (V cap g _ _ hc (hF g)) (Au cap g _ _ hc (hF g)), verify_eq (h long) (V cap g _ _ hc (hF g)) (Au cap g _ _ hc (hF g))]
    rfl
  · rintro g x _ ⟨l, ks, k, one⟩ w
    simp only [val_bind, val_pure] at w ⊢
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 w.2.1
    obtain ⟨p, a, b, k₁, m, o, e₁⟩ := looked k (List.subset_append_left ..) e
    obtain ⟨p', a', -, k₂, m', o', e₂⟩ := looked k (List.subset_append_right ..) (w.2.2.symm.trans e)
    cases Option.mem_unique a a'
    cases one _ p a b _ m _ m' o o'
    exact ⟨fun u => w.1 (by rw [u]), label_inj _ _ (e₁.symm.trans e₂)⟩
theorem moves_of : InRom Moves := fun cap F hc hF long A => by
  have nw (o : Move) : NoDraw (do
      let u ← judge (h long) (.rotation o.old o.new o.y o.y') o.π
      let v ← look (h long) o.old o.x o.a; let v' ← look (h long) o.new o.x o.a'
      pure (u ≠ none ∧ v ≠ none ∧ v' ≠ none ∧ ∃ r ∈ o.y.val.zip o.y'.val, ¬ (v = lab r.1 ↔ v' = lab r.2)) : Run cap Prop) :=
    noDraw_bind (noDraw_judge _ _ _) fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => trivial
  rw [← pr_none A]
  refine bound_of ex lw cr hc nw (fun _ => trivial) (fun g => ?_) ?_
  · rw [pr_val g _ nw]
    simp only [strays, val_bind, val_pure]
    congr 2; funext a
    rw [verify_eq (h long) (V cap g _ _ hc (hF g)) (Au cap g _ _ hc (hF g)), verify_eq (h long) (V cap g _ _ hc (hF g)) (Au cap g _ _ hc (hF g)),
      got_verdict h (V cap g _ _ hc (hF g)) (Au cap g _ _ hc (hF g))]
    rfl
  · rintro g o _ ⟨l, ks, k, one⟩ w
    simp only [val_bind, val_pure] at w
    obtain ⟨w₀, w₁, w₂, r, mr, w⟩ := w
    obtain ⟨u, e₀⟩ := Option.ne_none_iff_exists'.1 w₀
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 w₁
    obtain ⟨v', e'⟩ := Option.ne_none_iff_exists'.1 w₂
    obtain ⟨κ, n, n', p, a, p', a', b, b', c, c', -, rows⟩ := k _ _ (.head _) u e₀
    obtain ⟨p₁, a₁, -, k₁, m, o₁, rfl⟩ := looked k (fun _ m => by simp [m]) e
    obtain ⟨p₂, a₂, -, k₂, m', o₂, rfl⟩ := looked k (fun _ m => by simp [m]) e'
    cases Option.mem_unique a a₁; cases Option.mem_unique a' a₂
    cases one _ p a b _ m _ n o₁ c; cases one _ p' a' b' _ m' _ n' o₂ c'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mr
    have := congrArg (·[i]?) rows
    simp only [List.length_zip, lt_min_iff] at hi
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi.1, List.getElem?_eq_getElem hi.2, Option.map_some, Option.some.injEq] at this
    rw [e, e', List.getElem_zip, Option.some.injEq, Option.some.injEq, this, ← relabel_label (κ.1, p) (κ.2, p')] at w
    exact w (relabel_inj ..).eq_iff.symm
end VrfRefine.Rotatable.Play
