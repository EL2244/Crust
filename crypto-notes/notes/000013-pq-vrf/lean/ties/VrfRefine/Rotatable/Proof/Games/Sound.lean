import VrfRefine.Rotatable.Proof.Games.Claims
/-! # Extraction, and the reduction to binding -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Vrf.Nizk (pick)
open Vrf.Core (anyOf)
variable {cap : ℕ} {long : Bool} {g : Table cap}

/-- The attacker's list with its claims. -/
def claimed (A : Run cap (List Item)) : Run cap (List Item × List ((Bool × Claim) × Bytes)) := do
  let l ← A; let c ← l.mapM claim; pure (l, c.reduceOption)
theorem calls_mapM' {α β : Type} {f : α → Run cap β} {n} : ∀ {l : List α}, (∀ a ∈ l, Law.Calls (fun _ => true) (f a) n) →
    Law.Calls (fun _ => true) (l.mapM f) (l.length * n)
  | [], _ => trivial
  | a :: l, k => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact lawCalls_bind (k a (.head _)) fun _ => lawCalls_bind (b := 0) (calls_mapM' fun b m => k b (.tail _ m)) fun _ => trivial
variable {D q m : ℕ} {A : Run cap (List Item)}
theorem _root_.VrfRefine.Rotatable.Within.counts (w : Within D A q m) :
    Law.Calls (fun _ => true) (claimed A) (q + m * (D + 6)) ∧ Leaves (·.2.length ≤ m) (claimed A) :=
  ⟨Game.calls_bind_leaves w.2.1 w.2.2 fun x k => lawCalls_bind (b := 0) (lawCalls_mono (calls_mapM' fun c m => calls_claim c (k.2 c m))
      (Nat.mul_le_mul_right _ k.1)) fun _ => by trivial,
    Hop.leaves_bind w.2.2 fun x k => Hop.leaves_bind (leaves_mapM claim x) fun y e => (List.reduceOption_length_le y).trans (e.trans_le k.1)⟩
theorem fixed_claimed : fixed g (claimed A) = (fixed g A).map fun l => (l, (l.map fun c => val g (claim c)).reduceOption) := by
  simp only [claimed, fixed_bind, fixed_eq_val g (noDraw_mapM noDraw_claim _), val_mapM, PMF.pure_bind]; rfl
theorem length_flatMap_le {α β : Type} {f : α → List β} (h : ∀ a, (f a).length ≤ 2) (l : List α) : (l.flatMap f).length ≤ 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => have := h a; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem Opens.mono {l l' k} (s : l ⊆ l') : ∀ {t y}, Opens g long l k t y → Opens g long l' k t y
  | .key _, _, a => a
  | .labels .., _, ⟨p, a, b, c⟩ => ⟨p, a, s b, c⟩
  | .rotation .., _, ⟨p, a, p', a', b, b', c⟩ => ⟨p, a, p', a', s b, s b', c⟩

variable (ex : Extracts) (lw : Lawful) (cr : Crate) (hc : 2 ^ 25 ≤ cap) (h : ∀ long, Builds long)
/-- Each accepted item is opened by extracted keys, at public keys of a list l whose seeds are listed. -/
def Dug (g : Table cap) (r : Mined) (l : List Pub) : Prop := (∀ p ∈ l, (Pub.pair p).1 ∈ r.seeds) ∧
  ∀ c ∈ r.items, ∀ y ∈ val g (judge (h c.1) c.2.1 c.2.2), ∃ k : Keys2 c.1, k.1 ∈ r.keys c.1 ∧ k.2 ∈ r.keys c.1 ∧ Opens g c.1 l k c.2.1 y
/-- The extractor fails. -/
def fails (D : ℕ) (A : Run cap (List Item)) : Run cap Prop :=
  Hop.raise ((·.2.failed) <$> (system h D 0 0).ideal true (extractor (Hop.lower (claimed A)) (·.2)))
def pack (r : (List Item × List ((Bool × Claim) × Bytes)) × List (Bool × Option (Σ long, Keys2 long))) : Mined :=
  ⟨r.1.1, r.1.2.flatMap fun c => c.1.2.says.pubs.map fun p => (Pub.pair p).1,
    fun long => Vrf.Transparency.keys ((r.2.filterMap (·.2)).filterMap (pick long))⟩
theorem mine_eq : mine h D A = (pack ·.1) <$> dug (system h D 0 0) (claimed A) (·.2) := rfl
include lw cr in
theorem mine_le (w : Within D A q m) {ev : Mined → Prop} (key : ∀ r l, Dug h g r l → ¬ ev r) :
    (Env.fixed g).Pr (ev <$> mine h D A) ≤ (Env.fixed g).Pr (fails h D A) := by
  have L := (lw cap h D 0 0).2
  rw [mine_eq, Functor.map_map, fails]
  refine dug_le L.start L.plain (claimed A) (·.2) g (ev := fun r => ev (pack r)) fun a ma r hx => ?_
  rw [fixed_claimed] at ma
  obtain ⟨x, mx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ma
  have n := (Vrf.Nizk.law_leaves (.fixed g) w.2.2 x (Env.law_fixed g _ ▸ mx)).2
  refine key _ ((x.map fun c => val g (claim c)).reduceOption.flatMap (·.1.2.says.pubs)) ⟨fun p m => ?_, fun c m y j => ?_⟩
  · obtain ⟨s, ms, mp⟩ := List.mem_flatMap.1 m
    exact List.mem_flatMap.2 ⟨s, ms, List.mem_map.2 ⟨p, mp, rfl⟩⟩
  · obtain ⟨s, hs, v, o⟩ := extracted cr h w.1 (n c m) j
    have ms := List.reduceOption_mem_iff.2 (List.mem_map (f := fun c => val g (claim c)) |>.2 ⟨c, m, hs⟩)
    obtain ⟨u, mu, r⟩ := hx s ms v
    obtain ⟨k, mk, o⟩ := o u r
    have := List.mem_filterMap.2 ⟨u, mu, mk⟩
    exact ⟨k, List.mem_flatMap.2 ⟨k, this, by simp⟩, List.mem_flatMap.2 ⟨k, this, by simp⟩, o.mono fun _ a => List.mem_flatMap.2 ⟨s, ms, a⟩⟩
include lw in
theorem pr_mine (w : List Item → Prop) : (Env.fixed g).Pr (w <$> A) = (Env.fixed g).Pr ((w ·.items) <$> mine h D A) := by
  have L := (lw cap h D 0 0).2
  rw [mine_eq, Functor.map_map]
  refine Eq.trans ?_ (pr_dug L.start L.plain (claimed A) (·.2) g (w ·.1))
  simp only [Env.Pr, Env.law_fixed, fixed_map, fixed_claimed, PMF.map_comp]; rfl
include ex lw hc in
theorem fails_le (w : Within D A q m) : (Env.random (law cap)).Pr (fails h D A) ≤ err D q m := by
  rw [fails, ← pr_rom]
  refine (ex cap h D 0 0 (le_trans (by norm_num) hc) w.1 _ _ _ _ _ _ _ _ (dug_counts (lw cap h D 0 0).2 w.counts.1 w.counts.2).1).trans_eq ?_
  simp only [err, spent]; push_cast; ring
theorem got_verdict {X : Ext} (V : Verifies g long) (A : Audits g long) (t π) : got (verdict long t π) = val g (judge (h long) t π) := by
  rw [verdict_eq (h long) V A, got_ok]
theorem pr_false {Z : Type} {V : Z → Type} (E : Env Z V) : E.Pr (pure False) = 0 := Vrf.Nizk.pr_zero E id

/-- The test of the game, with the model's verdict. -/
def duped (l : List Item) (ks : ∀ long, Set (Key long)) : Run cap Prop := anyOf l fun c =>
  judge (h c.1) c.2.1 c.2.2 >>= fun o => o.elim (pure False) fun y => Not <$> c.2.1.holds c.1 (ks c.1) y
theorem noDraw_duped (l ks) : NoDraw (duped (cap := cap) h l ks) :=
  noDraw_anyOf (fun _ => noDraw_bind (noDraw_judge _ _ _) fun o => by
    cases o; exacts [trivial, noDraw_map _ (noDraw_holds _ _ _)]) l
theorem pr_fooled {α : Type} {X : Ext} (V : ∀ long, Verifies g long) (Au : ∀ long, Audits g long) (B : Run cap α) (l : α → _) (ks : α → _) :
    (Env.fixed g).Pr (do let r ← B; fooled X (l r) (ks r)) = (Env.fixed g).Pr ((fun r => val g (duped h (l r) (ks r))) <$> B) := by
  rw [pr_val g B (w := fun r => fooled X (l r) (ks r)) fun r => noDraw_anyOf (fun c => ?_) (l r)]
  · simp only [fooled, duped, val_anyOf, val_bind, got_verdict h (V _) (Au _)]
  · generalize got _ = o; cases o; exacts [trivial, noDraw_map _ (noDraw_holds _ _ _)]
theorem not_duped {r l} (d : Dug h g r l) {ks : ∀ long, Set (Key long)} (s : ∀ long, ∀ k ∈ r.keys long, k ∈ ks long) :
    ¬ val g (duped h r.items ks) := by
  rw [duped, val_anyOf]
  rintro ⟨c, m, k⟩
  rw [val_bind] at k
  cases j : val g (judge (h c.1) c.2.1 c.2.2) <;> rw [j] at k
  · exact k
  obtain ⟨u, a, b, o⟩ := d.2 c m _ j
  exact (val_map ..).mp k (o.holds (s _ _ a) (s _ _ b))
include ex lw cr in
theorem knows_of (V : ForAll Verifies) (Au : ForAll Audits) : InRom Knows := fun cap F hc hF h D A q m w => by
  have fin {f : Table cap → ℝ} {p} (e : ∀ g, f g = (Env.fixed g).Pr p) (le : ∀ g, f g ≤ (Env.fixed g).Pr (fails h D A)) : Mean f (err D q m) := by
    have := mean_le_add (law cap) (p₁ := fails h D A) (p₂ := pure False) (p₃ := pure False) e fun g => by simpa only [pr_false, add_zero] using le g
    simp only [pr_false, add_zero] at this
    exact ⟨this.1, this.2.trans (fails_le ex lw hc h w)⟩
  have V g long := V cap g _ long hc (hF g)
  have Au g long := Au cap g _ long hc (hF g)
  refine ⟨mine_eq h ▸ lawCalls_map _ (lawCalls_mono (dug_counts (lw cap h D 0 0).2 w.counts.1 w.counts.2).2.1 (le_of_eq (by rw [spent]; ring))),
    fin (fun g => (pr_fooled h (V g) (Au g) ..).trans (pr_val g _ fun _ => noDraw_duped h _ _).symm) fun g => ?_,
    fin (fun g => (pr_fooled h (V g) (Au g) ..).trans (pr_val g _ fun _ => noDraw_duped h _ _).symm) fun g => ?_⟩
  · exact (pr_fooled h (V g) (Au g) ..).trans_le (mine_le lw cr h w fun r l d => not_duped h d fun _ _ => id)
  · exact ((pr_fooled h (V g) (Au g) A id _).trans (pr_mine lw h _)).trans_le (mine_le lw cr h w fun r l d => not_duped h d fun _ _ _ => trivial)

/-- Each accepted item is opened by two keys of a list, and keys of the list that open one public key are equal. -/
def Keyed (g : Table cap) (h : Builds long) (ts : List Item) : Prop := ∃ (l : List Pub) (ks : List (Key long)),
  (∀ t π, (long, t, π) ∈ ts → ∀ y ∈ val g (judge h t π), ∃ k : Keys2 long, k.1 ∈ ks ∧ k.2 ∈ ks ∧ Opens g long l k t y) ∧
  ∀ b, ∀ p ∈ val g (readPub b), p ∈ l → ∀ k ∈ ks, ∀ k' ∈ ks, (keys long).opens p k → (keys long).opens p k' → k = k'
include ex lw cr hc in
theorem bound_of {α : Type} {A : Run cap α} {ts : α → List Item} {f : Table cap → ℝ} {w x : α → Run cap Prop} (nw : ∀ a, NoDraw (w a))
    (nx : ∀ a, NoDraw (x a)) (e : ∀ g, f g = (Env.fixed g).Pr (A >>= w))
    (key : ∀ g a h, Keyed (long := long) g h (ts a) → val g (w a) → val g (x a)) :
    Bound long f (ts <$> A) ((Env.random (law cap)).Pr (A >>= x)) := fun h D q m W => by
  let test (b : ℕ × Key long × Key long) : Run cap Prop :=
    (fun u => b.2.1 ≠ b.2.2 ∧ Nets.E b.2.1 (el u) = Nets.E b.2.2 (el u)) <$> H 320 (.seed b.1)
  have nt (b) : NoDraw (test b) := noDraw_map _ (noDraw_H _ _)
  refine ⟨?_, ?_⟩
  · have := mean_le_add (law cap) (p₁ := fails h D (ts <$> A)) (p₂ := binder h D long (ts <$> A) >>= (anyOf · test)) (p₃ := A >>= x) e fun g => by
      rw [e, pr_val g A nw, pr_val g A nx, pr_val g _ (noDraw_anyOf nt), binder, Functor.map_map]
      refine (Env.pr_le_add_of_imp _ A (B := fun a => ∃ a', ts a' = ts a ∧ val g (w a') ∧ ¬ val g (x a')) fun a _ k =>
        (Classical.em _).symm.imp (fun n => ⟨a, rfl, k, n⟩) id).trans (add_le_add ?_ le_rfl)
      refine ((congrArg _ (Functor.map_map ..).symm).trans (pr_mine (D := D) lw h fun l => ∃ a', ts a' = l ∧ val g (w a') ∧ ¬ val g (x a'))).trans_le
        ((Env.pr_le_add_of_imp _ _ fun r _ k => (Classical.em _).symm.imp (And.intro k) id).trans (add_le_add (mine_le lw cr h W ?_) le_rfl))
      rintro r l d ⟨⟨a, ea, k, n⟩, n'⟩
      refine n (key g a (h long) ⟨l, r.keys long, fun t π m => d.2 _ (ea ▸ m), fun b p hp m k₁ m₁ k₂ m₂ o₁ o₂ => ?_⟩ k)
      refine by_contra fun ne => n' ((val_anyOf ..).2 ⟨(_, k₁, k₂), List.mem_product.2 ⟨d.1 p m, List.mem_product.2 ⟨m₁, m₂⟩⟩, ?_⟩)
      rw [val_map, ← seed_hash hp]; exact ⟨ne, o₁.trans o₂.symm⟩
    exact ⟨this.1, this.2.trans (add_le_add (add_le_add (fails_le ex lw hc h W) le_rfl) le_rfl)⟩
  · rw [binder, mine_eq, Functor.map_map]
    refine Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_mono (dug_counts (lw cap h D 0 0).2 W.counts.1 W.counts.2).2.2 fun r k => ?_)
    have a := length_flatMap_le (f := fun c : (Bool × Claim) × Bytes => c.1.2.says.pubs.map fun p => (Pub.pair p).1)
      (fun c => by rcases c with ⟨⟨_, _ | _ | _⟩, _⟩ <;> simp [Claim.says, Says.pubs]) r.1.1.2
    have b := (length_flatMap_le (f := fun w : Keys2 long => [w.1, w.2]) (fun _ => le_rfl)
      ((r.1.2.filterMap (·.2)).filterMap (pick long))).trans (Nat.mul_le_mul_left 2 (((List.length_filterMap_le ..).trans
        (List.length_filterMap_le ..)).trans k.2))
    simp only [List.length_product]
    exact (Nat.mul_le_mul (a.trans (Nat.mul_le_mul_left 2 k.1)) (Nat.mul_le_mul b b)).trans_eq (by ring)
end VrfRefine.Rotatable.Play
