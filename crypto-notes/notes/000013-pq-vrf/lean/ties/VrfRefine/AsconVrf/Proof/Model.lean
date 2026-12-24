import VrfRefine.AsconVrf.Proof.Degree
/-! # The model's verifier on tables -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
variable {s : Size} {H : Tables s}

attribute [local irreducible] val
section
open Common (Two)
theorem verify_any {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z V} (O : Ops R Z V) (g t π F q)
    (h : val g (O.recover (val g (O.salt t π.sent)) π) = some (F, q)) : val g (O.verify t π) = true ↔
      val g (O.C.last (val g (O.C.replay t (val g (O.salt t π.sent)) F q π.later)) π.later.ctr) = some π.later.c ∧ π.later.c ≠ 0 := by
  simp only [Ops.verify, Chain.accepts, val_bind, h, val_pure, decide_eq_true_eq]
  exact and_comm
theorem replay_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z V Salt F} (C : Chain (Z := Z) R V Salt F) (g t σ f q π) {h M c h' h'' l χ}
    (e1 : val g (C.first t σ f π.m0) = h) (e2 : val g (C.one h) = (M, c))
    (e3 : val g (C.second h π.α (R.beta t π.m0 M π.α q (S.lift π.c)) π.m1) = h')
    (e4 : val g (C.rounds R.more (fun r _ => π.msgs r) h' [(c, π.m1)]) = (h'', l)) (e5 : val g (C.chi h'') = χ) :
    val g (C.replay t σ f q π) = val g (C.third h'' π.a (Rel.const (R.batch t π.m0 l χ) π.a q (S.lift π.c))) := by
  simp only [Chain.replay, val_bind, e1, e2, e3, e4, e5]
theorem second_any {P : Cipher.Params} (nm g h α β m) :
    val g ((naming (R := P.R) (Cipher.ops P) nm).C.second h α β m) = g (.inl (.second h α β)) := val_call ..
theorem third_any {P : Cipher.Params} (nm g h a b) :
    val g ((naming (R := P.R) (Cipher.ops P) nm).C.third h a b) = g (.inl (.third h a b)) := val_call ..
theorem first_any {P : Cipher.Params} (nm g t σ f m) :
    val g ((naming (R := P.R) (Cipher.ops P) nm).C.first t σ f m) = val g ((Cipher.chain P).first (nm t) σ f ()) := rfl
theorem one_any {P : Cipher.Params} (nm g h) : val g ((naming (R := P.R) (Cipher.ops P) nm).C.one h) = val g ((Cipher.chain P).one h) := rfl
theorem chi_any' {P : Cipher.Params} (nm g h) : val g ((naming (R := P.R) (Cipher.ops P) nm).C.chi h) = val g ((Cipher.chain P).chi h) := rfl
theorem last_any {P : Cipher.Params} (nm g h i) :
    val g ((naming (R := P.R) (Cipher.ops P) nm).C.last h i) = val g ((Cipher.chain P).last h i) := rfl
theorem rounds_any {P : Cipher.Params} (nm g a h l) :
    val g ((naming (R := P.R) (Cipher.ops P) nm).C.rounds P.R.more a h l) = (h, l) := val_pure ..
theorem frame_verify {G Z W K P Y : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel} (Γ : Vrf.Nizk.System rel V P K)
    (g : (z : _) → Two (Two RG V) (fun _ => Y) z) (k x π) : val g ((F.scheme Γ Y).verify k x π) =
      if val (fun z => g (.inl (.inr z))) (Γ.verify (val (fun z => g (.inl z)) (F.stmt k x π.1)) π.2) then
        some (g (.inr ((k, x), π.1))) else none := by
  simp only [Vrf.Core.outer, Vrf.Core.left, Vrf.Core.right, Vrf.Nizk.own, val_bind, val_via, val_call, val_pure]
  split <;> simp only [Option.elim, val_bind, val_map, val_via, val_call, val_pure]
theorem frame_y {G Z W K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) (g k x y) : (val g (F.stmt k x y)).y = y := by
  simp only [Frame.stmt, val_bind, val_pure]
end
theorem y_stmt (k x y) : (stmt H k x y).y = y := by rw [stmt, val_via]; exact frame_y ..
theorem valid_iff {h i c} : valid (H := H) h i = some c ↔ val (tab H) ((Cipher.chain (PP s)).last h i) = some c ∧ c ≠ 0 := by
  rw [valid, Option.filter_eq_some_iff, decide_eq_true_eq]
abbrev OO (s : Size) := naming (R := (PP s).R) (Cipher.ops (PP s)) Stmt.name
section
variable (H) (t : St (Slice U8)) (D : Vrf.Vole.Proof (OO s))
def saltOf : Dg := tab H (.inl (.salt t.name))
def seen : (PP s).S.Tapes := tapesBut H (saltOf H t) (regrown H (saltOf H t) D.later.c D.opening) D.later.c D.hidden
def seenRows : (PP s).S.Rows := corrected (rows (regrown H (saltOf H t) D.later.c D.opening) (seen H t D) D.later.c) D.fix D.later.c
def seenTags : (PP s).S.Tags := tags (seenRows H t D) fun e =>
  labelHash H (saltOf H t) e (label (seenRows H t D) e) + form e D.later.c • D.garbled e
/-- The digest on which the proof of work is done. -/
def lastDigest : Dg :=
  let h := val (tab H) ((Cipher.chain (PP s)).first t.name (saltOf H t) (fun i j => (seen H t D i j).1, D.fix, D.garbled) ())
  let h' := tab H (.inl (.second h D.later.α ((PP s).R.beta t () (matrix H h) D.later.α (seenTags H t D) (s.G.lift D.later.c))))
  tab H (.inl (.third h' D.later.a (Rel.const ((PP s).R.batch t () [((), ())] (chi H h')) D.later.a (seenTags H t D) (s.G.lift D.later.c))))
theorem val_recover : val (tab H) ((OO s).recover (saltOf H t) D) =
    some ((fun i j => (seen H t D i j).1, D.fix, D.garbled), seenTags H t D) := by
  have a : val (tab H) ((OO s).T.regrow (saltOf H t) D.later.c D.opening) = some (regrown H (saltOf H t) D.later.c D.opening) := by
    refine (val_map ..).trans ?_
    rw [val_allD]; rfl
  unfold Ops.recover
  simp only [val_bind, a, val_allD, val_all, val_pure, val_ite]
  rfl
theorem val_verify : val (tab H) ((OO s).verify t D) = true ↔ valid (H := H) (lastDigest H t D) D.later.ctr = some D.later.c := by
  refine (verify_any (OO s) _ t D _ _ ((congrArg (fun σ => val _ ((OO s).recover σ D)) (val_call ..)).trans (val_recover H t D))).trans ?_
  have := (replay_of (OO s).C (tab H) t (saltOf H t) (fun i j => (seen H t D i j).1, D.fix, D.garbled) (seenTags H t D) D.later
    (first_any (P := PP s) ..) ((one_any (P := PP s) ..).trans (val_one _)) (second_any (P := PP s) ..) (rounds_any (P := PP s) ..)
    ((chi_any' (P := PP s) ..).trans (val_chi _))).trans (third_any (P := PP s) ..)
  have e : val (tab H) ((OO s).salt t D.sent) = saltOf H t := val_call ..
  have e' : _ = lastDigest H t D := this
  rw [e, e']
  exact (and_congr_left' (iff_of_eq (congrArg (· = _) (last_any (P := PP s) ..)))).trans valid_iff.symm
end
theorem system_verify {P : Cipher.Params} (nm n t π) :
    (AsconVrf.aesSystem P nm n).verify t π = (naming (R := P.R) (Cipher.ops P) nm).verify t π := if_pos trivial
theorem val_output (k x y) : val H (layer s text (.inr ((k, x), y))) = shake H .output (claim text k x y) := val_call ..
theorem val_typed_verify (k : Array U8 56#usize) (x : Slice U8) (d : Coded.Proof s (Slice U8)) : val H ((typed s text).verify (keyAt (bytes k.val)) x d) =
    if val (tab H) ((OO s).verify (stmt H k x d.1) d.2) then some (shake H .output (claim text (keyAt (bytes k.val)) x d.1)) else none := by
  have e := frame_verify (AsconVrf.aesFrame _ (PP s)) (AsconVrf.aesSystem (PP s) Stmt.name 0) (fun z => val H (layer s text z))
    (keyAt (bytes k.val)) x d
  rw [stmt, val_via, val_via]
  refine e.trans ?_
  exact if_congr (iff_of_eq (congrArg (val (tab H) · = true) (system_verify (P := PP s) ..))) (congrArg some (val_output ..)) rfl
theorem val_model_verify (k : vrf.PublicKey) (x : Slice U8) (b : Bytes) : val H ((model s).verify (pub k s) x b) =
    (decode s _ b).bind fun d => if val (tab H) ((OO s).verify (stmt H k x d.1) d.2) then
      some (str (shake H .output (claim text (keyAt (bytes k.val)) x d.1))) else none := by
  show val H ((decode s _ b).elim (pure none) fun π => Option.map str <$> (typed s text).verify (keyAt (bytes k.val)) x π) = _
  cases decode s (Slice U8) b with
  | none => exact val_pure ..
  | some d =>
    rw [Option.elim_some, Option.bind_some]
    refine (val_map ..).trans ((congrArg (Option.map str) (val_typed_verify k x d)).trans ?_)
    rw [apply_ite (Option.map str), Option.map_some, Option.map_none]
end VrfRefine.AsconVrf
