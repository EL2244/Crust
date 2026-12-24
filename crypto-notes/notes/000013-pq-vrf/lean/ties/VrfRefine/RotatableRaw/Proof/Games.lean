import VrfRefine.RotatableRaw.Proof.Turns
import VrfRefine.Rotatable.Proof.Games.Unique
import Vrf.Nizk.Proof.Worlds
/-! # The games, from those on tables -/
noncomputable section
namespace VrfRefine.RotatableRaw
open Classical rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Common Rotatable Rotatable.Play Vrf.Vole MeasureTheory
open Vrf.Nizk (record Log System)
open Vrf.Core (anyOf)
variable {cap L : ℕ} {α : Type}

theorem pr_le {f : Table cap → ℝ} {p : Run cap Prop} {ε} (e : ∀ g, f g = (Env.fixed g).Pr p) (m : Mean f ε) :
    (Env.random (law cap)).Pr p ≤ ε := by
  rw [((Vrf.Core.Proof.means Pt (Ans cap)).2 (law cap) p).2, ← funext e]; exact m.2

variable {X : Oracle L → Ext} (hc : 2 ^ 25 ≤ cap) (hL : cap ≤ 8 * L) (hX : ∀ G, Computes (X G) (table cap G)) (sv : Rotatable.Served)
include hL hX in
/-- A game whose judge is a program of the model passes from tables to strings. -/
theorem carry {game : Table cap → Ext → Run cap α → ℝ} {w : α → Run cap Prop}
    (e : ∀ g Y B, Computes Y g → game g Y B = (Env.fixed g).Pr (B >>= w)) {F : Table cap → Ext} (hF : ∀ g, Computes (F g) g)
    (A : Caller L α) {ε} (m : Mean (fun g => game g (F g) (turned cap A)) ε) :
    Below (fun G => game (table cap G) (X G) (seen cap G A)) ε :=
  ⟨_, pr_le (fun g => e g _ _ (hF g)) m, (funext fun G => e _ _ _ (hX G) : _ = _) ▸ (turns cap L hL α A).2.2 w⟩
include hL in
theorem Within.turned {D q m} {A : Caller L (List Item)} (w : Within D A q m) : Rotatable.Within D (turned cap A) q m :=
  ⟨w.1, ((turns cap L hL _ A).2.1 q w.2.1).1, turned_leaves w.2.2⟩
theorem Within.seen {D q m} {A : Caller L (List Item)} (w : Within D A q m) (G) : Rotatable.Within D (seen cap G A) q m :=
  ⟨w.1, seen_calls G w.2.1, Vrf.Nizk.leaves_via w.2.2 _⟩

/-- The extractor reads the attacker's result and log. -/
theorem queries {S W Z P K : Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K} (h0 : ∀ z, Γ.set Γ.start z = none)
    (B : Prog Z V α) (l : Log V) : B.serve (Γ.query true) ⟨Γ.start, [], l, l, False, False⟩ =
      (fun r => (r.1, ⟨Γ.start, [], r.2, r.2, False, False⟩)) <$> record B l := by
  induction B generalizing l with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b l)
  | ask z k ih =>
    rw [Prog.serve, System.query, h0]
    exact congrArg _ (funext fun v => ih v _)
theorem mine_record (lw : Lawful) (h D) : ∃ t : List Item × Log (Ans cap) → Run cap Mined, ∀ B, mine h D B = record B [] >>= t := by
  apply Exists.intro; intro B
  rw [mine, Hop.lower, via_bind, extractor, Vrf.Nizk.plain_bind, LawfulMonad.bind_assoc, System.ideal_bind, Hop.raise_bind, _root_.map_bind,
    System.ideal, System.plain, via_via, serve_via, Hop.raise_serve]
  simp only [via_call, serve_call, System.idealHost]
  rw [funext₂ fun z t => show Hop.raise (Vrf.Nizk.own ((system h D 0 0).query true z t)) = _ from Hop.raise_lower _,
    queries (lw cap h D 0 0).2.start, bind_map_left]

variable (V : ForAll Verifies) (Au : ForAll Audits) (kn : InRom Rotatable.Knows)
include sv V Au kn in
theorem knows (lw : Lawful) : OnStrings Knows := fun cap L X hc hL hX h D A q m w => by
  choose F hF using sv cap
  have e {α : Type} (l : α → _) (ks : α → _) g Y (B : Run cap α) (c : Computes Y g) :
      (Env.fixed g).Pr (do let r ← B; fooled Y (l r) (ks r)) = (Env.fixed g).Pr (do let r ← B; duped h (l r) (ks r)) :=
    (pr_fooled h (fun long => V cap g Y long hc c) (fun long => Au cap g Y long hc c) ..).trans
      (pr_val g _ fun _ => noDraw_duped h _ _).symm
  refine ⟨fun G => (kn cap F hc hF h D _ q m (w.seen G)).1, ?_, ?_⟩
  swap
  · exact carry hL hX (game := fun g Y B => (Env.fixed g).Pr (B >>= fun l => fooled Y l fun _ => .univ))
      (w := fun l => duped h l fun _ => .univ) (e (fun l => l) fun _ _ => .univ) hF A (kn cap F hc hF h D _ q m (w.turned hL)).2.2
  obtain ⟨t, ht⟩ := mine_record (cap := cap) lw h D
  rw [funext fun G => e Mined.items (fun r long => {k | k ∈ r.keys long}) _ _ _ (hX G)]
  simp only [ht, LawfulMonad.bind_assoc]
  refine watched hL A _ w.2.1 w.2.2 fun B c l => ?_
  rw [← LawfulMonad.bind_assoc, ← ht]
  exact pr_le (fun g => e Mined.items (fun r long => {k | k ∈ r.keys long}) g _ _ (hF g)) (kn cap F hc hF h D B q m ⟨w.1, c, l⟩).2.1
include hc hL hX sv kn in
theorem bound {long} {game : Table cap → Ext → Run cap α → ℝ} {w : α → Run cap Prop}
    (e : ∀ g Y B, Computes Y g → game g Y B = (Env.fixed g).Pr (B >>= w)) (A : Caller L α) {ts : α → List Item} {ε}
    (b : ∀ F : Table cap → Ext, (∀ g, Computes (F g) g) → Rotatable.Bound long (fun g => game g (F g) (turned cap A)) (ts <$> turned cap A) ε) :
    Bound cap long (fun G => game (table cap G) (X G) (seen cap G A)) (ts <$> A) ε := fun h D q m W => by
  choose F hF using sv cap
  have W' := W.turned hL
  have := b F hF h D q m (turned_map ts A ▸ W')
  rw [← turned_map] at this
  exact ⟨carry hL hX e hF A this.1, lawCalls_map _ (kn cap F hc hF h D _ q m W').1, this.2⟩

variable (h : ∀ long, Builds long)
include sv V Au kn h
theorem unique (u : InRom Rotatable.Unique) : OnStrings Unique := fun cap L X hc hL hX long odd A => by
  refine bound hc hL hX sv kn (α := (Octets × Octets × Among) × Among) (game := fun g Y B => (vrf (X := Y) long odd).forks (.fixed g) fun _ => B) (w := fun x => do
    let v ← look (h long) x.1.1 x.1.2.1 x.1.2.2; let v' ← look (h long) x.1.1 x.1.2.1 x.2
    pure (v ≠ none ∧ v' ≠ none ∧ v ≠ v')) (fun g Y B c => ?_) A fun F hF => u cap F hc hF long odd fun _ => turned cap A
  rw [pr_val g _ fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_pure _]
  simp only [Vrf.Core.Verifier.forks, val_bind, val_pure]
  congr 2; funext a
  rw [verify_eq (h long) (V cap g _ _ hc c) (Au cap g _ _ hc c), verify_eq (h long) (V cap g _ _ hc c) (Au cap g _ _ hc c)]
  rfl
theorem apart (u : InRom Rotatable.Apart) : OnStrings Apart := fun cap L X hc hL hX long odd A q a => by
  let game (g : Table cap) (Y : Ext) (B : Run cap (Octets × (Octets × Among) × Octets × Among)) :=
    (vrf (X := Y) long odd).collides (.fixed g) fun _ => (fun a => ((a.1, a.2.1), (a.1, a.2.2))) <$> B
  refine bound hc hL hX sv kn (game := game) (w := fun x => do
    let v ← look (h long) x.1 x.2.1.1 x.2.1.2; let v' ← look (h long) x.1 x.2.2.1 x.2.2.2
    pure ((x.1, x.2.1.1) ≠ (x.1, x.2.2.1) ∧ v ≠ none ∧ v = v')) (fun g Y B c => ?_) A fun F hF =>
      u cap F hc hF long odd (turned cap A) q ((turns cap L hL _ A).2.1 q a).1
  rw [pr_val g _ fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_pure _]
  simp only [game, Vrf.Core.Verifier.collides, val_bind, val_pure, bind_map_left]
  congr 2; funext a
  rw [verify_eq (h long) (V cap g _ _ hc c) (Au cap g _ _ hc c), verify_eq (h long) (V cap g _ _ hc c) (Au cap g _ _ hc c)]
  rfl
theorem moves (u : InRom Rotatable.Moves) : OnStrings Moves := fun cap L X hc hL hX long A => by
  refine bound hc hL hX sv kn (game := strays long) (w := fun o => do
    let u ← judge (h long) (.rotation o.old o.new o.y o.y') o.π
    let v ← look (h long) o.old o.x o.a; let v' ← look (h long) o.new o.x o.a'
    pure (u ≠ none ∧ v ≠ none ∧ v' ≠ none ∧ ∃ r ∈ o.y.val.zip o.y'.val, ¬ (v = lab r.1 ↔ v' = lab r.2)))
    (fun g Y B c => ?_) A fun F hF => u cap F hc hF long _
  rw [pr_val g _ fun _ => noDraw_bind (noDraw_judge _ _ _) fun _ => noDraw_bind (noDraw_look _ _ _ _) fun _ =>
    noDraw_bind (noDraw_look _ _ _ _) fun _ => noDraw_pure _]
  simp only [strays, val_bind, val_pure]
  congr 2; funext a
  rw [verify_eq (h long) (V cap g _ _ hc c) (Au cap g _ _ hc c), verify_eq (h long) (V cap g _ _ hc c) (Au cap g _ _ hc c),
    got_verdict h (V cap g _ _ hc c) (Au cap g _ _ hc c)]
  rfl
end VrfRefine.RotatableRaw
