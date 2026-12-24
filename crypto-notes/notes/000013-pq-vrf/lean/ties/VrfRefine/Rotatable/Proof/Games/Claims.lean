import VrfRefine.Rotatable.Proof.Games.Verdict
/-! # What the extractor's keys say of an accepted task -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Vrf.Nizk (pick)
variable {cap : ℕ} (g : Table cap) (long : Bool)

/-- The keys k open public keys of the list l, and give the labels. -/
def Opens (l : List Pub) (k : Keys2 long) : Task → List F320 → Prop
  | .key pk, _ => ∃ p ∈ val g (readPub (bytes pk.val)), (keys long).opens p k.1
  | .labels pk xs, y => ∃ p ∈ val g (readPub (bytes pk.val)), p ∈ l ∧ (keys long).opens p k.1 ∧
      y = xs.val.map fun x => (keys long).label k.1 p (val g (input (bytes x.val)))
  | .rotation old new y y', _ => ∃ p ∈ val g (readPub (bytes old.val)), ∃ p' ∈ val g (readPub (bytes new.val)), p ∈ l ∧ p' ∈ l ∧
      (keys long).opens p k.1 ∧ (keys long).opens p' k.2 ∧ p.odd ≠ p'.odd ∧
      y'.val.map lab = (y.val.map lab).map (relabel (k.1, p) (k.2, p'))
variable {g long}
theorem Opens.holds {l k} {ks : Set (Key long)} (m : k.1 ∈ ks) (m' : k.2 ∈ ks) : ∀ {t y}, Opens g long l k t y → val g (t.holds long ks y)
  | .key _, _, ⟨p, a, b⟩ => by rw [Task.holds, val_map]; exact ⟨p, a, _, m, b⟩
  | .labels .., _, ⟨p, a, _, b, c⟩ => by
    simp only [Task.holds, val_bind, val_pure, val_mapM, List.map_map]; exact ⟨p, a, _, m, b, c⟩
  | .rotation .., _, ⟨p, a, p', a', _, _, b⟩ => by simp only [Task.holds, val_bind, val_pure]; exact ⟨p, a, p', a', _, m, _, m', b⟩
theorem noDraw_holds (ks) : ∀ (t : Task) y, NoDraw (t.holds (cap := cap) long ks y)
  | .key _, _ => noDraw_map _ (noDraw_readPub _)
  | .labels .., _ => noDraw_bind (noDraw_readPub _) fun _ => noDraw_bind (noDraw_mapM (fun _ => noDraw_input _) _) fun _ => trivial
  | .rotation .., _ => noDraw_bind (noDraw_readPub _) fun _ => noDraw_bind (noDraw_readPub _) fun _ => trivial
theorem noDraw_claim : ∀ c, NoDraw (claim (cap := cap) c)
  | (_, .key _, _) => noDraw_map _ (noDraw_readPub _)
  | (_, .labels .., _) => noDraw_ite trivial
      (noDraw_bind (noDraw_readPub _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_input _) fun _ => trivial)
  | (_, .rotation .., _) => noDraw_bind (noDraw_readPub _) fun _ => noDraw_bind (noDraw_readPub _) fun _ => trivial
theorem calls_each {Z α : Type} {V : Z → Type} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Law.Calls (fun _ => true) (f i) 1) :
    Law.Calls (fun _ => true) (each n f) n := by
  induction n with
  | zero => trivial
  | succ n ih => exact lawCalls_mono (lawCalls_bind (h 0) fun _ => lawCalls_bind (b := 0) (ih fun i => h i.succ) fun _ => by trivial) (by omega)
theorem calls_claim {D : ℕ} : ∀ c : Item, c.2.1.names ≤ D ∨ 2 ^ 16 < c.2.1.names → Law.Calls (fun _ => true) (claim (cap := cap) c) (D + 6)
  | (_, .key _, _), _ => lawCalls_map _ (lawCalls_mono (calls_readPub _) (by omega))
  | (_, .labels _ xs, _), (k : xs.val.length ≤ D ∨ 2 ^ 16 < xs.val.length) => by
    rw [claim]; split
    · trivial
    · exact lawCalls_mono (lawCalls_bind (calls_readPub _) fun _ => lawCalls_bind (b := 0)
        (calls_each fun _ => lawCalls_map _ (calls_H _ _)) fun _ => by trivial) (by omega)
  | (_, .rotation .., _), _ => lawCalls_mono (lawCalls_bind (calls_readPub _) fun _ => lawCalls_bind (b := 0) (calls_readPub _)
      fun _ => by trivial) (by omega)

theorem relabel_label (k k' : Key long × Pub) (u : F320) : relabel k k' ((keys long).label k.1 k.2 u) = (keys long).label k'.1 k'.2 u := by
  rw [relabel]; congr 1
  show ((if k.2.odd then Nets.E k.1 (label _ _ u) else (Nets.E k.1).symm (label _ _ u)) - _) / _ = u
  have := k.2.α.ne_zero
  cases e : k.2.odd <;> simp [label]
theorem label_inj (k : Key long) (p : Pub) : ((keys long).label k p).Injective := fun a b e => by
  have : label Nets.E ⟨p.odd, k, p.α, p.β⟩ a = label Nets.E ⟨p.odd, k, p.α, p.β⟩ b := e
  cases o : p.odd <;> simpa [label, o] using this
theorem relabel_inj (k k' : Key long × Pub) : (relabel k k').Injective := fun a b e => by
  have := (div_left_inj' k.2.α.ne_zero).1 (label_inj _ _ e)
  cases o : k.2.odd <;> simpa [o] using this
theorem seed_hash {b p} (h : p ∈ val g (readPub b)) : p.h = el (val g (H 320 (.seed (Pub.pair p).1))) := by
  unfold readPub at h; split at h
  · simp only [pub, val_map, val_bind, val_pure, Option.mem_def, Option.some.injEq] at h
    subst h
    generalize number (b.take 16) = s
    have := Nat.bodd_add_div2 s
    simp only [Pub.pair, word, Fin.val_ofNat]
    rw [Nat.div2_val] at this
    rw [show 2 * (s / 2 % 2 ^ 127) + s.bodd.toNat = s % 2 ^ 128 by have := s.bodd.toNat_le; omega]
  · cases h
theorem yes_some {b y} (h : yes b = some y) : b = true := by cases b <;> simp_all [yes]
theorem val_after {l : List Pub} (h : ∀ p ∈ l, val g (hashed p) = true) (c : Run cap Bool) :
    val g (do if ← l.allM hashed then c else pure false) = val g c := by
  have : val g (l.allM hashed) = true := by
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.allM, val_bind, h p (.head _)]; exact ih fun q m => h q (.tail _ m)
  rw [val_bind, this, if_pos rfl]

theorem verify_fewer (h : ∀ long, Builds long) {D p l π} (k : List.length l ≤ D) (k' : D ≤ 2 ^ 16) :
    (system (cap := cap) h D 0 0).verify (long, .labels p l) π = (system h (2 ^ 16) 0 (2 ^ 32)).verify (long, .labels p l) π := by
  exact bind_congr fun _ => if_congr (and_congr_left' (iff_of_true k (k.trans k'))) rfl rfl
theorem extracted (C : Crate) (h : ∀ long, Builds long) {D} (hD : D ≤ 2 ^ 16) : ∀ {t π y}, t.names ≤ D ∨ 2 ^ 16 < t.names →
    val g (judge (h long) t π) = some y →
    ∃ c ∈ val g (claim (long, t, π)), val g ((system h D 0 0).verify c.1 c.2) = true ∧
      ∀ w, rel c.1 w → ∃ k ∈ pick long w, Opens g long c.1.2.says.pubs k t y
  | .key pk, π, y, _, e => by
    obtain ⟨c₁, -, -, c₄, -⟩ := C cap h 0 long
    obtain ⟨p, a, e⟩ := val_onPub.1 e
    refine ⟨((long, .key p), bytes π.val), by rw [claim, val_map, Option.mem_def.1 a]; rfl, ?_, fun w ⟨k, m, r⟩ => ⟨k, m, p, a, r.1⟩⟩
    refine (congrArg (val g) (c₁ p _)).trans ?_
    rw [val_after (by simpa using c₄ g _ p a)]
    exact yes_some ((val_map ..).symm.trans e)
  | .labels pk xs, π, y, n, e => by
    obtain ⟨-, -, c₃, c₄, -⟩ := C cap h 0 long
    obtain ⟨p, a, e'⟩ := val_onPub.1 e
    clear e
    obtain ⟨v, e, rfl⟩ := Option.map_eq_some_iff.1 ((val_map ..).symm.trans e')
    have c := c₃ g p _ _ _ v e (c₄ g _ p a)
    simp only [verifyLabels, val_bind, val_pure] at e
    split at e
    swap; · cases e
    cases e
    replace n : xs.val.length ≤ D ∨ 2 ^ 16 < xs.val.length := n
    rw [← verify_fewer h (by rw [List.length_ofFn]; omega) hD] at c
    refine ⟨(_, _), ?_, c, fun w ⟨k, m, r⟩ => ⟨k, m, p, a, .head _, r.1, ?_⟩⟩
    · rw [claim, if_neg (by omega), val_bind, val_bind, Option.mem_def.1 a, val_each]; rfl
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    exact (r.2.2 _ (List.mem_ofFn.2 ⟨⟨i, by simpa using h₁⟩, rfl⟩)).symm
  | .rotation old new y y', π, _, _, e => by
    obtain ⟨-, c₂, -, c₄, -⟩ := C cap h 0 long
    obtain ⟨p, a, e⟩ := val_onPub.1 e
    obtain ⟨p', a', e⟩ := val_onPub.1 e
    replace e := yes_some ((val_map ..).symm.trans e)
    have len : (y.val.map lab).length = (y'.val.map lab).length := by
      unfold verifyRotation sized at e; dsimp only at e; split at e
      · next c => exact c.2.2.2.symm
      · cases e
    refine ⟨((long, .rotation p p' ((y.val.map lab).zip (y'.val.map lab))), bytes π.val), by rw [claim, val_bind, val_bind, Option.mem_def.1 a, Option.mem_def.1 a']; rfl,
      ?_, fun w ⟨k, m, r₁, r₂, ⟨j, o, o'⟩, r⟩ => ⟨k, m, p, a, p', a', .head _, .tail _ (.head _), r₁, r₂, ?_, ?_⟩⟩
    · dsimp only [system] at c₂ ⊢
      refine (congrArg (val g) (c₂ p p' _ _)).trans ?_
      rw [val_after (by simpa using ⟨c₄ g _ p a, c₄ g _ p' a'⟩)]
      rwa [List.map_fst_zip len.le, List.map_snd_zip len.ge]
    · rw [show p.odd = _ from o, show p'.odd = _ from o']; simp
    · rw [← List.map_snd_zip len.ge, ← congrArg (List.map (relabel _ _)) (List.map_fst_zip len.le), List.map_map]
      refine List.map_congr_left fun x m => ?_
      obtain ⟨u, e₁, e₂⟩ := r x m
      exact e₂.symm.trans ((relabel_label (k.1, p) (k.2, p') u).symm.trans (congrArg _ e₁))
end VrfRefine.Rotatable.Play
