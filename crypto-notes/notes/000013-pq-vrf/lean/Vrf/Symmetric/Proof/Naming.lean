import Vrf.Symmetric.Proof.Rename
import Vrf.Symmetric.Statement.Named
import Vrf.Vole.Proof.CompleteHashed
import Vrf.Vole.Statement.Claims
/-! # Proofs whose hashes see a name of the statement, as proofs that hash the statement -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Qrom Vole
open Common hiding beside right
open Quantum (Tabled)
variable {Q Q' G Z St α : Type} {RQ : Q → Type} {RQ' : Q' → Type} {RG : G → Type} {V : Z → Type}

section Ops
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} (O : Ops R Z V)
/-- The steps that do not take the statement make no call that o marks. -/
structure Blind (o : Z → Bool) : Prop where
  (nonce : O.nonce.Calls o 0) (grow : ∀ σ a δ, (O.T.grow σ a δ).Calls o 0) (reveal : ∀ σ a δ c, (O.T.reveal σ a δ c).Calls o 0)
  (regrow : ∀ σ c x, (O.T.regrow σ c x).Calls o 0) (leaf : ∀ σ i j s, (O.leaf σ i j s).Calls o 0)
  (hash : ∀ σ c e l, (O.hash σ c e l).Calls o 0) (one : ∀ h, (O.C.one h).Calls o 0)
  (second : ∀ h α β m, (O.C.second h α β m).Calls o 0) (ask : ∀ k h, (O.C.ask k h).Calls o 0)
  (next : ∀ k h m, (O.C.next k h m).Calls o 0) (chi : ∀ h, (O.C.chi h).Calls o 0) (third : ∀ h a a0, (O.C.third h a a0).Calls o 0)
  (last : ∀ h i, (O.C.last h i).Calls o 0)
/-- The steps that take s, answered by h, are those that take s', answered by u. -/
structure Sees (h u : (z : Z) → Prog Q RQ (V z)) (s s' : R.St) : Prop where
  (salt : ∀ r, (O.salt s r).via h = (O.salt s' r).via u) (coins : ∀ σ w, (O.coins s σ w).via h = (O.coins s' σ w).via u)
  (first : ∀ σ f m, (O.C.first s σ f m).via h = (O.C.first s' σ f m).via u)
variable {O}
theorem rounds_naming (n : R.St → R.St) (k a h l) : (naming O n).C.rounds k a h l = O.C.rounds k a h l := by
  induction k generalizing h l with
  | zero => rfl
  | succ k ih => exact bind_congr fun _ => bind_congr fun _ => ih ..
theorem search_naming (n : R.St → R.St) (h r l) : (naming O n).search h r l = O.search h r l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Ops.search, ih]
    refine bind_congr fun y => ?_
    rcases y with _ | c; · rfl
    exact if_congr Iff.rfl rfl (bind_congr fun y => by cases y <;> rfl)
variable {o : Z → Bool} (b : Blind O o)
include b
theorem Blind.rounds (k a h l) : (O.C.rounds k a h l).Calls o 0 := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact quiet_bind (b.ask ..) fun _ => quiet_bind (b.next ..) fun _ => ih ..
theorem Blind.search (h) {r} (hr : ∀ c, (r c).Calls o 0) (l) : (O.search h r l).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine quiet_bind (b.last ..) fun | none => ih | some c => .ite ih (quiet_bind (hr c) fun | none => ih | some _ => trivial)
theorem Blind.recover (σ π) : (O.recover σ π).Calls o 0 := by
  refine quiet_bind (b.regrow ..) fun y => ?_
  rcases y with _ | y
  · trivial
  exact quiet_bind (quiet_allD fun _ => .ite (by trivial) (b.leaf ..)) fun _ => quiet_bind (quiet_all fun _ => b.hash ..) fun _ => by trivial
variable {h u : (z : Z) → Prog Q RQ (V z)} (e : ∀ z, o z = false → h z = u z) {n n' : R.St → R.St}
include e
theorem verify_via {s} (t : Sees O h u (n s) (n' s)) (π) :
    ((naming O n).verify s π).via h = ((naming O n').verify s (recast π)).via u := by
  simp only [Ops.verify, via_bind, t.salt]
  refine bind_congr fun σ => ?_
  rw [show (naming O n).recover σ π = O.recover σ (recast (n' := id) π) from rfl,
    show (naming O n').recover σ (recast π) = O.recover σ (recast (n' := id) π) from rfl, via_quiet (b.recover ..) e]
  refine bind_congr fun | none => rfl | some y => ?_
  have rd {m : R.St → R.St} (k a x l) : ((naming O m).C.rounds k a x l).Calls o 0 := by rw [rounds_naming]; exact b.rounds ..
  show Prog.via h (_ >>= _ >>= _) = Prog.via u (_ >>= _ >>= _)
  rw [via_bind, via_bind, via_bind, via_bind, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine (congrArg (· >>= _) (t.first ..)).trans (bind_congr fun _ => ?_)
  rw [← via_bind, ← via_bind]
  refine (via_quiet (quiet_bind (quiet_bind (b.one _) fun _ => quiet_bind (b.second ..) fun _ => quiet_bind (rd ..) fun _ =>
    quiet_bind (b.chi _) fun _ => b.third ..) fun _ => quiet_bind (b.last ..) fun _ => by trivial) e).trans ?_
  exact congrArg (fun p => Prog.via u (p >>= _)) (bind_congr fun _ => bind_congr fun _ =>
    congrArg (· >>= _) ((rounds_naming n ..).trans (rounds_naming n' ..).symm))
theorem prove_via {x : R.St × R.Say} (t : Sees O h u (n x.1) (n' x.1)) (w) :
    Option.map recast <$> ((naming O n).prove x w).via h = ((naming O n').prove x w).via u := by
  rw [Ops.prove_eq, Ops.prove_eq]
  simp only [Ops.draft, LawfulMonad.bind_assoc, _root_.map_bind, Chain.talk, via_bind, t.salt, t.coins, t.first,
    search_naming, via_quiet b.nonce e, pure_bind]
  refine bind_congr fun _ => bind_congr fun σ => bind_congr fun k => ?_
  rw [show (naming O n).commit w σ k = O.commit w σ k from rfl, show (naming O n').commit w σ k = O.commit w σ k from rfl,
    via_quiet (p := O.commit w σ k) (quiet_bind (b.grow ..) fun _ => quiet_bind (quiet_allD fun _ => b.leaf ..) fun _ =>
      quiet_bind (quiet_all fun _ => b.hash ..) fun _ => quiet_bind (quiet_all fun _ => b.hash ..) fun _ => trivial) e]
  refine bind_congr fun _ => bind_congr fun _ => ?_
  rw [via_quiet (b.one _) e]; refine bind_congr fun _ => ?_
  rw [via_quiet (b.second ..) e]; refine bind_congr fun _ => ?_
  rw [show Chain.rounds _ R.more _ _ _ = _ from rounds_naming n .., show Chain.rounds _ R.more _ _ _ = _ from rounds_naming n' ..,
    via_quiet (b.rounds ..) e]; refine bind_congr fun _ => ?_
  rw [via_quiet (b.chi _) e]; refine bind_congr fun _ => ?_
  rw [via_quiet (b.third ..) e]; refine bind_congr fun _ => ?_
  rw [via_map, via_map, via_quiet (b.search _ (b.reveal _ _ _) _) e, Functor.map_map]
  exact congrArg (· <$> _) (funext fun | none => rfl | some _ => rfl)
end Ops

/-! ## Points that hold a statement -/
namespace Subjects
variable (J : Subjects V St)
theorem relay_none {σ u z} (h : (J.get z).isSome = false) : J.relay (RQ := RQ) σ u z = u z := by
  unfold relay; cases e : J.get z; exacts [rfl, by simp [e] at h]
/-- If σ is an involution at each table, the oracle read through it is random. -/
theorem via {E : Env Q RQ} (hE : Tabled E all) {ν : (z : Z) → PMF (V z)} (hν : ∀ z s, (ν (J.put z s)).map (J.back z s) = ν z)
    {σ : St → Prog Q RQ St} (n : ∀ s, NoDraw (σ s)) (inv : ∀ g, Involutive fun s => val g (σ s)) :
    Via (beside E (.random ν)) (beside E (.random ν)) fun
      | .inl x => call (R := Two RQ V) (.inl x)
      | .inr z => J.relay (fun s => left (σ s)) (fun z => call (R := Two RQ V) (.inr z)) z := by
  refine Via.renamed hE fun g => ?_
  let p (z : Z) : Σ z' : Z, V z' → V z := (J.get z).elim ⟨z, id⟩ fun s => ⟨J.put z (val g (σ s)), J.back z _⟩
  have back (z) : (p (p z).1).1 = z := by
    cases e : J.get z with
    | none => simp only [p, e, Option.elim_none]
    | some s => simp only [p, e, Option.elim_some, J.get_put _ _ _ e]; rw [show val g (σ (val g (σ s))) = s from inv g s]; exact J.put_put _ _ _ e
  refine ⟨fun z => (p z).1, fun z => (p z).2, LeftInverse.injective (g := fun z => (p z).1) back, fun z => ?_, fun z => ?_⟩
  · simp only [p]; cases J.get z; exacts [PMF.map_id _, hν ..]
  · have fl {β} {q : Prog Q RQ β} (h : NoDraw q) : (left (R' := V) q).via (Math.fill g) = pure (val g q) := by
      induction q with
      | ret a => rfl
      | draw => exact h.elim
      | ask x k ih => exact ih _ (h _)
    simp only [p, relay]; cases J.get z
    · exact (via_call ..).trans (id_map _).symm
    · simp only [Option.elim_some, via_bind, fl (n _), pure_bind, via_map, via_call]; rfl
end Subjects
/-- The swap of a name with the full statement. -/
def flip (name full : St → St) (s : St) : St := if name s = s then full s else if full s = s then name s else s
theorem flip_flip {name full : St → St} (nf : ∀ s, name (full s) = name s) (fn : ∀ s, full (name s) = full s)
    (nn : ∀ s, name (name s) = name s) (ff : ∀ s, full (full s) = full s) : Involutive (flip name full) := fun s => by
  by_cases a : name s = s
  · rw [flip.eq_1 _ _ s, if_pos a, flip, nf, ff, if_pos rfl, a]; split_ifs with c; exacts [c.symm, rfl]
  by_cases c : full s = s
  · rw [flip.eq_1 _ _ s, if_neg a, if_pos c, flip, if_pos (nn s), fn, c]
  · rw [flip.eq_1 _ _ s, if_neg a, if_neg c, flip, if_neg a, if_neg c]
theorem flip_name {name full : St → St} (fn : ∀ s, full (name s) = full s) (nn : ∀ s, name (name s) = name s) (s) :
    flip name full (name s) = full s := by rw [flip, if_pos (nn s), fn]

/-! ## The two forms -/
section Hashed
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
theorem hashedSubjects_law (z : Pt R X) (s) : (Pt.law (hashedSubjects.put z s)).map (hashedSubjects.back z s) = Pt.law z := by
  rcases z with _ | ⟨_ | _⟩ | _ | _ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact PMF.map_id _
end Hashed
theorem quiet_reveal {H : Type} {o : Z → Bool} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} (hT : ∀ n p s, (T n p s).Calls o 0) (a δ) :
    ∀ n j, (revealTree T a δ n j).Calls o 0
  | 0, _ => trivial
  | n + 1, _ => quiet_bind (quiet_reveal hT a δ n _) fun _ => quiet_bind (hT ..) fun _ => trivial
theorem quiet_regrow {H : Type} {o : Z → Bool} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} (hT : ∀ n p s, (T n p s).Calls o 0) :
    ∀ n j x, (regrowTree T n j x).Calls o 0
  | 0, _, _ => trivial
  | n + 1, _, _ => quiet_bind (quiet_bind (quiet_regrow hT n _ _) fun _ =>
      quiet_bind (quiet_all fun _ => .ite trivial (hT ..)) fun _ => trivial) fun _ => trivial
theorem lean_blind (F : LeanForm) : Blind (S := F.S) F.ops fun z => (hashedSubjects.get z).isSome := by
  have t (σ i n p s) : Prog.Calls (fun z => (hashedSubjects.get z).isSome) (if h : n < F.G.n i then at' (R := F.R)
      (X := leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z) (.node σ ⟨i, ⟨n, h⟩, p⟩ s) else pure 0) 0 := by
    split; exacts [.call_zero rfl _, trivial]
  refine ⟨?_, fun _ _ _ => quiet_allD fun _ => quiet_growTree (t _ _) .., fun _ _ _ _ => (quiet_allD fun _ => quiet_reveal (t _ _) ..).map,
    fun _ _ _ => (quiet_allD fun _ => quiet_regrow (t _ _) ..).map, fun _ _ _ _ => .call_zero rfl _, fun _ _ _ _ => .call_zero rfl _,
    fun _ => .call_zero rfl _, fun _ _ _ _ => .call_zero rfl _, fun _ _ => .call_zero rfl _, fun _ _ _ => .call_zero rfl _,
    fun _ => .call_zero rfl _, fun _ _ _ => .call_zero rfl _,
    fun _ _ => quiet_bind (.call_zero rfl _) fun _ => .ite (Prog.Calls.map (.call_zero rfl _)) trivial⟩
  unfold LeanForm.ops leanOps hashed; cases F.co; exacts [trivial, trivial, fun _ => trivial]
/-- With a hashed salt, a relay that takes s to s' turns the steps at s into those at s'. -/
theorem lean_sees (F : LeanForm) (hs : F.sa = .hashed) {σ : F.R.St → Prog Q RQ F.R.St} {u s s'} (e : σ s = pure s') :
    Sees (S := F.S) F.ops (hashedSubjects.relay σ u) u s s' := by
  have one (z) (h : hashedSubjects.get z = some s) : (at' (X := leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z) z).via
      (hashedSubjects.relay σ u) = hashedSubjects.back z s' <$> u (hashedSubjects.put z s') := by
    rw [at', via_call, Subjects.relay, h, Option.elim_some, e, pure_bind]
  have no (z) (h : hashedSubjects.get z = none) : (at' (X := leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z) z).via
      (hashedSubjects.relay σ u) = (at' z).via u := by
    rw [at', via_call, via_call, Subjects.relay, h, Option.elim_none]
  have c (b : Bool) τ δ : (at' (.coins (if b then some s else none) τ δ)).via (hashedSubjects.relay σ u) =
      (at' (.coins (if b then some s' else none) τ δ)).via u := by
    cases b; exacts [no (.coins none _ _) rfl, (one (.coins (some s) _ _) rfl).trans ((id_map _).trans (via_call ..).symm)]
  have d (b : Bool) τ f m : (at' (.first (if b then some s else none) τ f m)).via (hashedSubjects.relay σ u) =
      (at' (.first (if b then some s' else none) τ f m)).via u := by
    cases b; exacts [no (.first none _ _ _) rfl, (one (.first (some s) _ _ _) rfl).trans ((id_map _).trans (via_call ..).symm)]
  refine ⟨fun r => ?_, fun τ w => ?_, fun τ f m => ?_⟩
  · simp only [LeanForm.ops, leanOps, hashed, hs]
    exact (one (.salt s r) rfl).trans ((id_map _).trans (via_call ..).symm)
  · simp only [LeanForm.ops, leanOps, hashed, via_map]
    congr 1
    cases F.co
    · exact c _ _ _
    · exact (one (.keyed _ s) rfl).trans ((id_map _).trans (via_call ..).symm)
    · rfl
  · exact d _ _ _ _
end Vrf.Symmetric
