import Vrf.Symmetric.Statement.Strings
import Vrf.Symmetric.AnyKey.Proof.Frames
import Vrf.Math.Expect
/-! # From typed oracles to strings: owners of any key -/
noncomputable section
namespace Vrf.Symmetric.Writing
open Classical Vrf.Core Vole Qrom Effort
open Common hiding beside right
open Quantum (Tabled)
variable {Q Q' Z α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {S : Scheme Q R} {C : Writing S R'}
  {back : (y : Q') → Prog (Q ⊕ Z) (Two R V) (R' y)} {E : Env Q R} {E' : Env Q' R'} {ρ : (z : Z) → PMF (V z)}
theorem Undoes.down {p : Prog Q R α} (h : C.Undoes back p) (g) : (p.via C.layer).via (down back g) = p := by
  rw [← via_down, h, left_down]
theorem reads_left {M : Type} {RM : M → Type} {p : Prog Q R α} {n} (h : Reads all all p n) : Reads Sum.isLeft Sum.isLeft (left (R' := RM) p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩
variable (H : C.Faithful back E E' ρ)
include H
theorem Faithful.reads (g y) : Reads all all (down back g y) 1 := reads_down (.of_plain (H.one y) fun _ _ => rfl) g
theorem Faithful.fits {e : Effort} {p : Prog Q' R' α} (u : e.Fits all p) (g) {β} (f : α → β) : e.Fits all (f <$> p.via (down back g)) :=
  fits_of_has (((has_of_fits u).via (H.reads g)).map f)
theorem Faithful.verify_down (g pk x π) : (C.scheme.verify pk x π).via (down back g) =
    (C.decode π).elim (pure none) fun π => Option.map C.str <$> S.verify (C.key pk) x π := by
  dsimp only; cases C.decode π
  · rfl
  · exact (via_map ..).trans (congrArg _ ((H.verify ..).down g))
theorem Faithful.key_inj : C.key.Injective := Function.LeftInverse.injective H.put
theorem Faithful.anyKey (hE : Tabled E all) (hE' : Tabled E' all) {T μ b} (π₀ : S.Proof) (hv : ∀ pk x π, NoDraw (S.verify pk x π))
    (hT : ∀ pk x, C.Undoes back (T.at' pk x)) (A : AnyKey S.toVerifier E T μ b) : AnyKey C.scheme.toVerifier E' (C.truth T) (μ.map C.str) b := by
  have u : Via E' (beside E (.random ρ)) back := H.law
  have hF : Tabled (.random ρ) all := Quantum.Lifting.tabled_random ..
  have tr (g pk x) : ((C.truth T).at' pk x).via (down back g) = Option.map C.str <$> T.at' (C.key pk) x := by
    simp only [truth, if_pos H.plain, via_map, (hT ..).down g]
  have nv (g pk x π) : NoDraw ((C.scheme.verify pk x π).via (down back g)) := by
    rw [H.verify_down]; cases C.decode π; exacts [trivial, noDraw_map _ (hv ..)]
  have inj {a a' : Option S.Out} : a.map C.str = a'.map C.str ↔ a = a' := (Option.map_injective H.str).eq_iff
  have wrong (e : Effort) m B (f : e.Fits all (B ())) (l : Short m B) : C.scheme.wrong E' (C.truth T) B ≤ b e m := by
    let cut (l : List C.scheme.Claim) : List S.Claim := l.filterMap fun c => (C.decode c.2.2).map (C.key c.1, c.2.1, ·)
    refine u.le hF fun g => le_trans ?_ (A.wrong e m (fun _ => cut <$> (B ()).via (down back g)) (H.fits f g _)
      (Nizk.leaves_map_iff.2 (Nizk.leaves_mono (Nizk.leaves_via l _) fun _ h => (List.length_filterMap_le ..).trans h)))
    rw [Verifier.wrong, via_bind, bind_map_left]
    refine Normal.pr_mono hE fun t => Normal.true_le (Math.fixed_seq ..) (Math.fixed_seq ..) fun l => ?_
    simp only [via_anyOf, via_bind, via_pure, tr]
    rw [fixed_true _ (noDraw_anyOf (fun _ => noDraw_bind (nv ..) fun _ => noDraw_bind (noDraw_map _ (T.plain ..)) fun _ => noDraw_pure _) _),
      fixed_true _ (noDraw_anyOf (fun _ => noDraw_bind (hv ..) fun _ => noDraw_bind (T.plain ..) fun _ => noDraw_pure _) _), val_anyOf, val_anyOf]
    refine ind_mono fun ⟨c, m, h⟩ => ?_
    simp only [val_bind, val_map, H.verify_down] at h
    cases e : C.decode c.2.2 with
    | none => rw [e] at h; exact (h.1 rfl).elim
    | some π =>
      rw [e, Option.elim_some, val_map] at h
      refine ⟨(C.key c.1, c.2.1, π), List.mem_filterMap.2 ⟨c, m, by rw [e]; rfl⟩, ?_⟩
      simp only [val_bind]
      exact ⟨fun z => h.1 (by rw [z]; rfl), fun z => h.2 (by rw [z])⟩
  refine ⟨wrong, fun e B f => ?_, fun e target B p f p0 hp => ?_, fun e m N χ want B ε f ε0 hε => ?_⟩
  · have e : C.scheme.pair.run B () = (fun c => [c.1, (c.1.1, c.1.2.1, c.2)]) <$> B () := by
      change (B ()).serve (fun x s => (·, s) <$> call x) () >>= (fun r => pure _) = _
      rw [serve_still (fun x => call x), via_self, bind_map_left]; rfl
    refine ((Proof.forksAreWrong _ _ _ hE').1 C.scheme.toVerifier (C.truth T) B).trans (wrong _ 2 _ ?_ ?_)
    · rw [e]; exact fits_of_has ((has_of_fits f).map _)
    · rw [Short, e]; exact Hop.leaves_map _ fun _ => le_rfl
  · refine u.le hF fun g => le_trans ?_ (A.hits e (fun k x => C.str ⁻¹' target (C.put k) x)
      (fun _ => (fun c => (C.key c.1, c.2.1, (C.decode c.2.2).getD π₀)) <$> (B ()).via (down back g)) p (H.fits f g _) p0 fun k x => ?_)
    · rw [Verifier.hits, via_bind, bind_map_left]
      refine Prog.Below.pr (.right _ fun c => ?_) _
      simp only [via_bind, via_pure, H.verify_down]
      cases C.decode c.2.2 with
      | none => exact Nizk.below_of_not (by rintro ⟨y, ⟨⟩, -⟩) _
      | some π =>
        rw [Option.elim_some, bind_map_left]
        refine .right _ fun v => .pure fun ⟨y, m, h⟩ => ?_
        obtain ⟨z, a, rfl⟩ := Option.mem_map.1 m
        exact ⟨z, a, by simpa only [Set.mem_preimage, H.put] using h⟩
    · refine le_of_eq_of_le ?_ (hp (C.put k) x)
      simp only [mass, PMF.toOuterMeasure_map_apply]
  let j (g : (z : Z) → V z) : (c : Q' ⊕ (Fin m → C.PK) × N) → Prog _ (S.Fixes m ((Fin m → C.PK) × N)) (C.scheme.Fixes m N c) :=
    fun | .inl y => left (down back g y) | .inr f => call (R := S.Fixes m ((Fin m → C.PK) × N)) (.inr (C.key ∘ f.1, f))
  let up (f : C.scheme.Fixed m N) : S.Fixed m ((Fin m → C.PK) × N) := ((C.key ∘ f.1.1, f.1), f.2)
  let B' (g) (_ : Unit) := (fun p i => (p i).bind C.decode) <$> (B ()).via (j g)
  let want' (f : S.Fixed m ((Fin m → C.PK) × N)) (y : Fin m → Option S.Out) := want (f.1.2, f.2) fun i => (y i).map C.str
  have key (f : C.scheme.Fixed m N) : (Function.Injective fun i => ((up f).1.1 i, (up f).2 i)) ↔ Function.Injective fun i => (f.1.1 i, f.2 i) :=
    ⟨fun h a b e => h (by simp only [up, Function.comp, Prod.mk.injEq] at e ⊢; rw [e.1, e.2]; exact ⟨rfl, rfl⟩),
      fun h a b e => h (by simp only [up, Function.comp, Prod.mk.injEq] at e ⊢; exact ⟨H.key_inj e.1, e.2⟩)⟩
  have run (g) (l : C.scheme.Fixed m N → (Fin m → Option C.Proof) → Prog Q' R' Prop) (l' : S.Fixed m _ → (Fin m → Option S.Proof) → Prog Q R Prop)
      (e : ∀ f a, (l f a).via (down back g) = l' (up f) fun i => (a i).bind C.decode) :
      ((C.scheme.late χ l).run B ()).via (down back g) = (S.late χ l').run (B' g) () := by
    have last (a s) : ((C.scheme.late χ l).last a s).via (down back g) = (S.late χ l').last (fun i => (a i).bind C.decode) (Option.map up s) := by
      cases s
      · rfl
      · simp only [Verifier.late, Option.elim_some, Option.map_some, key, via_ite, via_pure, e]
    simp only [Quantum.Code.run, via_bind, last]
    simp only [Verifier.late, pure_bind, via_pure, via_serve, B', serve_map, serve_via, bind_map_left]
    refine .trans ?_ (congrArg (· >>= _) (Nizk.serve_abs_inv (Option.map up)
      (h := fun x s => ((C.scheme.late χ l).host x s).via (down back g)) (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _)
      (fun x s _ => ?_) (B ()) (s := none) trivial))
    · rw [bind_map_left]; rfl
    rcases x with y | f
    · simp only [Verifier.late, j, via_map, via_call, Functor.map_map, left, serve_via, serve_call, serve_still (fun x => call x), via_self]
    · cases s <;> simp only [Verifier.late, Option.elim, j, serve_call, via_map, via_sample, via_pure, Functor.map_map, map_pure, Option.map] <;> rfl
  rw [add_assoc]
  refine u.le_add hF fun g => ?_
  obtain ⟨p, fit, same⟩ := f.run (a' := Sum.isLeft) ⟨Unit, fun _ => pure ((), ()), fun x s => (·, s) <$> j g x,
      fun a _ => pure fun i => (a i).bind C.decode⟩ (fun x _ => j g x)
    (fun | .inl y, _ => reads_left (H.reads g y)) (fun _ _ _ => rfl)
    (fun | .inl _, _, h => (h rfl).elim | .inr _, _, _ => lawCalls_map _ (Hop.calls_call _ le_rfl)) rfl fun _ _ => trivial
  have eq (l) : E.Pr ((S.late χ l).run (B' g) ()) = E.Pr ((S.late χ l).run (fun _ => p) ()) := by
    refine Prog.Same.pr ?_ E
    simp only [Quantum.Code.run, pure_bind, serve_still, bind_map_left] at same
    exact .right _ fun y => (Prog.Same.serve same _ _).left _
  refine le_of_eq_of_le ((congrArg E.Pr (run g _ _ fun a f => ?_)).trans (eq _))
    (((A.steers e m _ χ want' (fun _ => p) ε fit ε0 hε).trans_eq (add_assoc ..)).trans (add_le_add (le_of_eq ?_) le_rfl))
  · simp only [via_map, via_each, want']
    refine .trans ?_ (Functor.map_map (fun (y : Fin m → Option S.Out) i => (y i).map C.str) (want a) _)
    rw [← each_map (g := fun _ => Option.map C.str)]
    refine congrArg (_ <$> each m ·) (funext fun i => ?_)
    cases f i with
    | none => rfl
    | some π => refine (H.verify_down g _ _ π).trans ?_; rw [Option.bind_some]; cases C.decode π <;> rfl
  · rw [Verifier.allowed, ← eq, run g _ (fun f _ => (fun y => ∃ s : Set (Fin m), want (f.1.2, f.2) fun i =>
      if i ∈ s then some (y i) else none) <$> sample (each m fun _ => μ.map C.str)) fun f a => by rw [via_map, via_sample]]
    refine Prog.Same.pr (.right _ fun y => .right _ fun r => ?_) E
    cases r.2 with
    | none => exact .refl _
    | some f =>
      simp only [Verifier.late, Option.elim_some]
      split_ifs
      · rw [← Math.each_map (fun _ => μ) fun _ => C.str]
        refine .trans (.of_eq ?_) (Prog.Same.symm (Prog.Same.sample_map _ _ _))
        simp only [want', apply_ite (Option.map C.str), Option.map_some, Option.map_none]; rfl
      · exact .refl _
end Vrf.Symmetric.Writing
