import VrfRefine.AsconRing.Statement.Games
import VrfRefine.AsconRing.Proof.GamesCodeOps
import Vrf.Ring.Proof.Degree
import Vrf.Math.Tables
/-! # The laws of the model at fixed tables -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Vrf.Ring Vrf.Vole Vrf.Nizk Vrf.Ideal
variable (S : Setup) (X M : Type)
theorem ops_correct : (S.whole X M).ops.T.Correct (Vrf.Vole.Fits S.G S.tree S.cap) :=
  wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _
theorem ops_plain : (S.whole X M).ops.Plain := hashed_plain (Space.Chain.Known.facts (.inl rfl)).1
theorem ground_plain (s π) : NoDraw (S.ground X M s π) := by
  refine noDraw_bind ((ops_plain S X M).salt _ _) fun σ => noDraw_bind (Ops.noDraw_recover (ops_correct S X M) (ops_plain S X M) ..) fun y => ?_
  rcases y with _ | ⟨f, q⟩
  · trivial
  · exact noDraw_bind (Chain.noDraw_replay (ops_plain S X M).chain _ _ _ _ _) fun _ => noDraw_map _ (noDraw_call _)
theorem run_plain {Z : Type} {V : Z → Type} (δ : Digests V) (z) : NoDraw (δ.run z) := by
  unfold Digests.run Into.hash
  split
  · exact noDraw_map _ (noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => noDraw_call _)
  · exact noDraw_call _
variable {S X M}
/-- An accepted proof has passed the proof of work. -/
theorem ground_lt {g s π} (h : val g ((S.whole X M).ops.verify s π) = true) : val g (S.ground X M s π) < S.z.num := by
  simp only [Ops.verify, Setup.ground, val_bind] at h ⊢
  rcases e : val g ((S.whole X M).ops.recover (val g ((S.whole X M).ops.salt s π.sent)) π) with _ | ⟨f, q⟩ <;> rw [e] at h
  · cases h
  · simp only [Chain.accepts, val_bind, val_pure, decide_eq_true_eq, val_map] at h ⊢
    by_contra n
    exact nomatch (congrArg (val g) (if_neg n)).symm.trans h.2
/-- The honest wires. -/
abbrev honestWires (h h' : Block) (k : KeyBits) (i : Fin S.N) : Vrf.Vole.Bits (S.whole X M).S.Wit :=
  Sum.elim 0 (Wires.honest h h' k.key (S.digits i)).write
theorem made_accepted (small : S.Small) {g} {s : S.St X M} {k : KeyBits} {i} (a : s.1.root i = asconF k.key s.2.1) (b : asconF k.key s.2.2 = s.1.v)
    {r c π} (e : (S.whole X M).ops.made g (s, (), fun _ _ => ()) (honestWires s.2.1 s.2.2 k i) r c = some π) :
    val g ((S.whole X M).ops.verify s π) = true :=
  Ops.made_verify g (x := (s, (), fun _ _ => ())) (w := honestWires s.2.1 s.2.2 k i) (ops_correct S X M) small.exact
    ⟨fun _ _ k => k.elim, fun s _ _ n w v => circuitDegree _ S.β S.c (S.data s) n (fun i => w (.inl (.inr i))) fun i => v (.inl (.inr i))⟩
    (fun _ => ⟨fun k => k.elim, fun _ _ n => (circuitExact _ _ small.basis _ (S.data s) _).2
      ⟨k.key, S.digits i, by show _ = s.1.root _; rw [S.onto]; exact a.symm, b, rfl⟩ n⟩) e

variable [NeZero S.N] {ℓ : S.Lanes} [Fintype X] {O : Vrf.Ideal.World} {Y : Type} (g : (z : _) → (S.coded ℓ X M O).Hashes Y z)
/-- The hash to points, and the hashes of the proof system. -/
def point (a : Option X) : Block := g (.inl (.inl (.inl a)))
def deep (z : S.Point X M) : z.Ans := val (fun y => g (.inl (.inr y))) ((S.digests ℓ X M).run z)
abbrev vrf (S : Setup) [NeZero S.N] (ℓ X M) [Fintype X] (O Y) := (lastPlace S ℓ X M O).vrf Y
theorem up_plain {A B α : Type} {R : A → Type} {R' : B → Type} {p : Prog A R α} (h : NoDraw p) : NoDraw (Vrf.Ring.up (R' := R') p) :=
  noDraw_via (fun _ => noDraw_call _) h
theorem own_plain {A B α : Type} {R : A → Type} {R' : B → Type} {p : Prog B R' α} (h : NoDraw p) : NoDraw (own (RG := R) p) :=
  noDraw_via (fun _ => noDraw_call _) h
theorem fixed_up {A B α : Type} {R : A → Type} {R' : B → Type} (g : (z : A ⊕ B) → Two R R' z) (p : Prog A R α) :
    fixed g (Vrf.Ring.up p) = fixed (fun z => g (.inl z)) p := Vrf.Math.fixed_via _ _ _ (fun _ => rfl) _
theorem unif_any {A : Type} {i j : Fintype A} {a : Nonempty A} : @unif A i a = @unif A j a := by rw [Subsingleton.elim i j]
theorem keygen_law : fixed g (vrf S ℓ X M O Y).keygen = (unif KeyBits).map fun k => (asconF k.key (point g none), k) := rfl
theorem eval_plain (k x) : NoDraw ((vrf S ℓ X M O Y).eval k x) := fun _ _ => trivial
theorem eval_val (k x) : val g ((vrf S ℓ X M O Y).eval k x) = some (g (.inr (x, asconF k.key (point g (some x))))) := rfl
theorem verify_plain (l x m π) : NoDraw ((vrf S ℓ X M O Y).verify l x m π) := by
  dsimp only [Scheme.Listed.vrf]
  split
  · refine noDraw_bind trivial fun _ => noDraw_bind (up_plain fun _ _ => own_plain (noDraw_via (run_plain _) ?_)) fun _ =>
      noDraw_ite (fun _ => trivial) trivial
    exact noDraw_ite (Ops.noDraw_verify (ops_correct S X M) (ops_plain S X M) _ _) trivial
  · trivial
/-- Finds the spare bits of a proof. -/
abbrev tagged {α : Type} (f : ℕ → α) (s : (S.coded ℓ X M O).St) (π : (S.coded ℓ X M O).Pf) : Prog _ ((S.coded ℓ X M O).Hashes Y) α := Vrf.Ring.up do
  let c ← Vrf.Ring.up ((S.coded ℓ X M O).inst s).prog
  f <$> own (S.tag ℓ X M O (s, c) π)
theorem tagged_plain {α : Type} (f : ℕ → α) (s π) : NoDraw (tagged (S := S) (ℓ := ℓ) (X := X) (M := M) (O := O) (Y := Y) f s π) :=
  up_plain fun _ _ => noDraw_map _ (own_plain (noDraw_via (run_plain _) (ground_plain _ _ _ _ _)))
theorem tagged_val {α : Type} (f : ℕ → α) (s π) :
    val g (tagged f s π) = f (val (deep g) (S.ground X M (s, point g none, point g (some s.x)) π)) := by
  simp only [val_bind, Vrf.Ring.up, own, val_via, val_map, Setup.tag]
  exact congrArg f (val_via ..)
variable {l : List Block} {R : Fin S.N → Block}
theorem verify_none (x m π) (h : (lastPlace S ℓ X M O).ring l = none ∨ π = none) : val g ((vrf S ℓ X M O Y).verify l x m π) = none := by
  dsimp only [Scheme.Listed.vrf]
  split
  · rename_i e; simp [e] at h
  · rfl
variable (e : (lastPlace S ℓ X M O).ring l = some R)
include e
theorem verify_val (x m v π) : val g ((vrf S ℓ X M O Y).verify l x m (some (v, π))) =
    if val (deep g) ((S.whole X M).ops.verify (⟨R, x, m, v⟩, point g none, point g (some x)) π) = true then some (g (.inr (x, v))) else none := by
  dsimp only [Scheme.Listed.vrf]
  rw [e]
  simp only [val_bind, val_ite, Vrf.Ring.up, own, val_via, Scheme.verify, val_map, val_pure]
  refine if_congr (Eq.to_iff (congrArg (· = true) ?_)) rfl rfl
  exact (val_via ..).trans (congrArg _ (if_pos trivial))
theorem prove_law (k x m) : fixed g ((vrf S ℓ X M O Y).prove k l x m ()) = (unif (S.z.Sent × (S.Seed × S.Seed) × ((S.whole X M).S.Mask → Vrf.Vole.Bits S.G.Spare))).map fun c =>
    let v := asconF k.key (point g (some x))
    (some (((S.whole X M).ops.made (deep g) ((⟨R, x, m, v⟩, point g none, point g (some x)), (), fun _ _ => ())
      (honestWires (point g none) (point g (some x)) k (last R (asconF k.key (point g none)))) c.1 c.2).map (v, ·)), ()) := by
  have p : ∀ v, (lastPlace S ℓ X M O).path l v = .pure (last R v) := fun v => congrArg (fun o => Calc.pure (Option.elim o 0 (last · v))) e
  dsimp only [Scheme.Listed.vrf]
  rw [e]
  simp only [p]
  have d : ∀ s w, fixed (fun z => g (.inl z)) (own ((S.coded ℓ X M O).Γ.prove s w)) = fixed (deep g) ((S.system X M).prove s w) := fun s w =>
    (Vrf.Math.fixed_via _ _ _ (fun _ => rfl) _).trans <|
      Vrf.Math.fixed_via _ _ _ (fun _ => fixed_eq_val _ (run_plain _ _)) _
  have o : ∀ (s : S.St X M) w, fixed (deep g) ((S.system X M).prove s w) = (unif _).map fun c : S.z.Sent × (S.Seed × S.Seed) × _ =>
      (S.whole X M).ops.made (deep g) (s, (), fun _ _ => ()) (honestWires s.2.1 s.2.2 w.1 w.2) c.1 c.2 := fun s w => by
    refine (PMF.pure_bind ..).trans ((Ops.fixed_prove (deep g) (ops_correct S X M) (ops_plain S X M) (s, (), fun _ _ => ()) (honestWires s.2.1 s.2.2 w.1 w.2)
      (PMF.bind_pure _) (ν := unif _) fun _ => ?_).trans ?_)
    · exact (fixed_map _ _ (sample _)).trans ((congrArg _ (Vrf.Math.fixed_sample ..)).trans ((PMF.map_id _).trans unif_any))
    rw [unif_prod (α := S.z.Sent), PMF.map_bind]
    simp only [PMF.map_comp]; rfl
  rw [fixed_map]
  erw [Option.elim_some, fixed_up]
  simp only [fixed_map, fixed_bind, Scheme.prove]
  iterate 6 erw [PMF.pure_bind]
  erw [d, o]
  erw [PMF.map_comp, PMF.map_comp]; rfl
omit e in
theorem prove_none (h : (lastPlace S ℓ X M O).ring l = none) (k x m) :
    fixed g ((vrf S ℓ X M O Y).prove k l x m ()) = .pure (some none, ()) := by
  dsimp only [Scheme.Listed.vrf]
  rw [h]; rfl
end VrfRefine.AsconRing
