import VrfRefine.AsconVrf.Proof.Model
import VrfRefine.AsconVrf.Proof.Solve
import Vrf.Vole.Proof.CompleteRun
/-! # The model's prover on tables -/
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
theorem tab_ctr (k x) : val (tab H) (Cipher.aes256 (P := PP s) k x) = ctr H k x := rfl
theorem val_sample {Z α : Type} {V : Z → Type} (g) (a : α) : val (V := V) g (Common.sample (pure a)) = a :=
  (PMF.mem_support_pure_iff ..).1 (PMF.pure a).support_nonempty.some_mem
attribute [local irreducible] val

theorem search_any {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z V} (O : Ops R Z V) (g h reveal) (o : S.Chal → O.T.Open) (e : ∀ c, val g (reveal c) = some (o c))
    (v : _ → Option S.Chal) (hv : ∀ i c, v i = some c ↔ val g (O.C.last h i) = some c ∧ c ≠ 0) (l) :
    val g (O.search h reveal l) = l.findSome? fun i => (v i).map fun c => (i, c, o c) := by
  induction l with
  | nil => exact val_pure ..
  | cons i l ih =>
    rw [Ops.search, val_bind, List.findSome?_cons]
    have := hv i
    revert this
    cases val g (O.C.last h i) with
    | none => intro this; rw [show v i = none from Option.eq_none_iff_forall_ne_some.2 fun c => by simp [this]]; exact ih
    | some c =>
      intro this
      by_cases z : c = 0
      · rw [show v i = none from Option.eq_none_iff_forall_ne_some.2 fun c => by simp [this, z, eq_comm]]; simp [z, ih]
      · rw [(this c).2 ⟨rfl, z⟩]; simp [z, e]
theorem find_first {n} {α : Type} {f : Fin n → Option α} {i y} (h : f i = some y) (b : ∀ j < i, f j = none) :
    (List.finRange n).findSome? f = some y := by
  rw [List.findSome?_eq_some_iff]
  refine ⟨(List.finRange n).take i, i, (List.finRange n).drop (i + 1), ?_, h, fun j hj => b j ?_⟩
  · conv_lhs => rw [← List.take_append_drop i (List.finRange n), List.drop_eq_getElem_cons (by simp)]
    simp
  · obtain ⟨k, l, rfl⟩ := List.mem_take_iff_getElem.1 hj
    simp only [List.getElem_finRange, Fin.lt_def, Fin.cast_mk]; omega
theorem frame_prove {G Z W K P Y : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel} (Γ : Vrf.Nizk.System rel V P K)
    (g : (z : _) → Common.Two (Common.Two RG V) (fun _ => Y) z) (pk k x) : (val g ((F.scheme Γ Y).prove pk k x ())).1.1 =
      let y := F.fn k (val (fun z => g (.inl (.inl z))) (F.point pk x)); let t := val (fun z => g (.inl z)) (F.stmt pk x y)
      (val (fun z => g (.inl (.inr z))) (Γ.prove t (val (fun z => g (.inl (.inl z))) (F.witness t k)))).map (y, ·) := by
  simp only [Vrf.Core.left, Vrf.Nizk.own, val_bind, val_via, val_call, val_pure, val_map]
theorem frame_h {G Z W K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) (g k x y) :
    (val g (F.stmt k x y)).h = val (fun z => g (.inl z)) (F.point k x) := by
  simp only [Frame.stmt, val_bind, val_pure, Vrf.Core.left, val_via, val_call]
theorem coins_any {P : Cipher.Params} (g t σ w) : val g ((Cipher.ops P).coins t σ w) =
    (fun i => val g (Cipher.aes256 (g (.inl (.coins σ (w ∘ .inl)))) i.val),
      fun m x => val g (Cipher.aes256 (g (.inl (.coins σ (w ∘ .inl)))) (20 + mno P m)) (P.sno x)) := by
  simp only [Cipher.ops, val_bind, val_all, val_pure, Cipher.hash, val_call]; rfl

section
variable (H) (t : St (Slice U8)) (w : Bits Wit)
def coinKey : Dg := tab H (.inl (.coins (saltOf H t) (w ∘ .inl)))
def topsOf (i : Fin s.τ) : Blk := ctr H (coinKey H t w) i
def spareOf (m : (PP s).S.Mask) : Bits s.G.Spare := fun x => ctr H (coinKey H t w) (20 + mno _ m) ((PP s).sno x)
def seedsOf : s.G.Leaves Blk := grown H (saltOf H t) (topsOf H t w) (w ∘ .inl)
def tapesOf : (PP s).S.Tapes := tapes H (saltOf H t) (seedsOf H t w)
def rowsOf : (PP s).S.Rows := rows (seedsOf H t w) (tapesOf H t w) 0
def masksOf : (PP s).S.Mask → Gf 128 := masks (S := (PP s).S) (seedsOf H t w) (tapesOf H t w) (spareOf H t w)
def fixOf : (PP s).S.Fix := fixes (seedsOf H t w) (tapesOf H t w) w (spareOf H t w)
def garbledOf : s.G.E → Bits (PP s).S.Mask := fun e m => labelHash H (saltOf H t) e (label (rowsOf H t w) e) m +
  labelHash H (saltOf H t) e (label (rowsOf H t w) e + w ∘ .inl) m + s.G.f e (masksOf H t w m)
def slopesOf : (PP s).S.Tags := slopes (seedsOf H t w) (tapesOf H t w) w (spareOf H t w)
def crossOf : (PP s).S.Tags := tags (rowsOf H t w) fun e => labelHash H (saltOf H t) e (label (rowsOf H t w) e)
def firstOf : Dg := val (tab H) ((Cipher.chain (PP s)).first t.name (saltOf H t)
  (fun i j => (tapesOf H t w i j).1, fixOf H t w, garbledOf H t w) ())
def lineOf (u : (PP s).S.Tags) (d : ℕ) : Fin 4 → Gf 128 := (PP s).R.lines (matrix H (firstOf H t w)) u fun k =>
  along ((PP s).R.quad t () k) (slopesOf H t w).1 (crossOf H t w).1 d
def secondOf : Dg := tab H (.inl (.second (firstOf H t w) (lineOf H t w (slopesOf H t w) 1) (lineOf H t w (crossOf H t w) 2)))
def polyOf : ℕ → Gf 128 := Rel.coeffA ((PP s).R.batch t () [((), ())] (chi H (secondOf H t w))) (slopesOf H t w) (crossOf H t w)
def thirdOf : Dg := tab H (.inl (.third (secondOf H t w) (fun k => polyOf H t w (k + 1)) (polyOf H t w 0)))
def proofOf (i : Fin (2 ^ 32)) (c : s.G.Chal) : Vrf.Vole.Proof (OO s) :=
  ⟨(), fixOf H t w, garbledOf H t w, revealed H (saltOf H t) (topsOf H t w) (w ∘ .inl) c, fun j => (tapesOf H t w j (part c j)).1,
    (), lineOf H t w (slopesOf H t w) 1, (), fun _ => (), fun k => polyOf H t w (k + 1), c, i⟩
theorem val_commit : val (tab H) ((OO s).commit w (saltOf H t) (topsOf H t w, spareOf H t w)) =
    ((fun i j => (tapesOf H t w i j).1, fixOf H t w, garbledOf H t w), fun a => a.elim, slopesOf H t w, crossOf H t w) := by
  have a : val (tab H) ((OO s).T.grow (saltOf H t) (topsOf H t w) (w ∘ .inl)) = seedsOf H t w := val_allD ..
  simp only [Ops.commit, val_bind, a, val_allD, val_all, val_pure]
  exact Prod.ext rfl (Prod.ext (funext fun a => a.elim) rfl)
theorem talk_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z V Salt F} (C : Chain (Z := Z) R V Salt F) (g t σ f m0 say u v) {h M c h' h'' l χ}
    (e1 : val g (C.first t σ f m0) = h) (e2 : val g (C.one h) = (M, c))
    (e3 : val g (C.second h (R.lines M u fun k => along (R.quad t m0 k) u.1 v.1 1) (R.lines M v fun k => along (R.quad t m0 k) u.1 v.1 2)
      (say [c])) = h') (e4 : val g (C.rounds R.more (fun _ => say) h' [(c, say [c])]) = (h'', l)) (e5 : val g (C.chi h'') = χ) :
    val g (C.talk t σ f m0 say u v) = let A := Rel.coeffA (R.batch t m0 l χ) u v
      (val g (C.third h'' (fun k => A (k + 1)) (A 0)), fun c' i => ⟨m0, R.lines M u fun k => along (R.quad t m0 k) u.1 v.1 1, say [c],
        fun r => say ((l.map Prod.fst).drop (R.more - 1 - r)), fun k => A (k + 1), c', i⟩) := by
  simp only [Chain.talk, val_bind, val_pure, e1, e2, e3, e4, e5]
theorem draft_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z V} (O : Ops R Z V) (g x w sent σ k) {f a u v b}
    (e1 : val g (O.commit w σ k) = (f, a, u, v)) (e2 : val g (O.C.talk x.1 σ f x.2.1 (x.2.2 a) u v) = b) :
    val g (O.draft x w sent σ k) = (b.1, fun y => ⟨sent, f.2.1, f.2.2, y.2.2, fun i => f.1 i (part y.2.1 i), b.2 y.2.1 y.1⟩) := by
  simp only [Ops.draft, val_bind, val_pure, e1, e2]
theorem prove_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z V} (O : Ops R Z V) (g x w) {sent σ a k h F} (e0 : val g O.nonce = sent)
    (e1 : val g (O.salt x.1 sent) = σ) (e2 : val g (O.coins x.1 σ w) = (a, k)) (e3 : val g (O.draft x w sent σ (a, k)) = (h, F))
    (o : S.Chal → O.T.Open) (e : ∀ c, val g (O.T.reveal σ a (w ∘ .inl) c) = some (o c)) (v : _ → Option S.Chal)
    (hv : ∀ i c, v i = some c ↔ val g (O.C.last h i) = some c ∧ c ≠ 0) :
    ((∀ i, v i = none) → val g (O.prove x w) = none) ∧
      ∀ i c, v i = some c → (∀ j < i, v j = none) → val g (O.prove x w) = some (F (i, c, o c)) := by
  simp only [Ops.prove_eq, val_bind, val_map, e0, e1, e2, e3]
  rw [search_any O g h _ o e v hv]
  exact ⟨fun n => by rw [List.findSome?_eq_none_iff.2 fun i _ => by rw [n]; rfl]; rfl,
    fun i c a b => by rw [find_first (i := i) (y := (i, c, o c)) (by rw [a]; rfl) fun j l => by rw [b j l]; rfl]; rfl⟩
theorem val_prove : ((∀ i, valid (H := H) (thirdOf H t w) i = none) → val (tab H) ((OO s).prove (t, (), fun _ _ => ()) w) = none) ∧
    ∀ i c, valid (H := H) (thirdOf H t w) i = some c → (∀ j < i, valid (H := H) (thirdOf H t w) j = none) →
      val (tab H) ((OO s).prove (t, (), fun _ _ => ()) w) = some (proofOf H t w i c) := by
  have e0 : val (tab H) (OO s).nonce = () := rfl
  have e1 : val (tab H) ((OO s).salt t ()) = saltOf H t := val_call ..
  have e2 : val (tab H) ((OO s).coins t (saltOf H t) w) = (topsOf H t w, spareOf H t w) :=
    (coins_any (P := PP s) _ t.name ..).trans (Prod.ext (funext fun _ => tab_ctr ..) (funext fun _ => funext fun _ => congrFun (tab_ctr ..) _))
  have e3 := talk_of (OO s).C (tab H) t (saltOf H t) (fun i j => (tapesOf H t w i j).1, fixOf H t w, garbledOf H t w) () (fun _ => ())
    (slopesOf H t w) (crossOf H t w) 
    (first_any (P := PP s) ..) ((one_any (P := PP s) ..).trans (val_one _)) (second_any (P := PP s) ..) (rounds_any (P := PP s) ..)
    ((chi_any' (P := PP s) ..).trans (val_chi _))
  have e4 : val (tab H) ((OO s).draft (t, (), fun _ _ => ()) w () (saltOf H t) (topsOf H t w, spareOf H t w)) =
      (thirdOf H t w, fun y => { proofOf H t w y.1 y.2.1 with opening := y.2.2 }) := by
    refine (draft_of (OO s) (tab H) (t, (), fun _ _ => ()) w () _ _ (val_commit H t w) e3).trans ?_
    exact Prod.ext (third_any (P := PP s) ..) rfl
  exact prove_of (OO s) (tab H) (t, (), fun _ _ => ()) w e0 e1 e2 e4 (revealed H (saltOf H t) (topsOf H t w) (w ∘ .inl))
    (fun c => (val_map ..).trans (by rw [val_allD]; rfl)) (valid (H := H) (thirdOf H t w)) fun i c => valid_iff.trans
      (and_congr_left' (iff_of_eq (congrArg (· = _) (last_any (P := PP s) ..).symm)))
end
theorem system_prove {P : Cipher.Params} (nm n g t w) : val g ((AsconVrf.aesSystem P nm n).prove t w) =
    val g ((naming (R := P.R) (Cipher.ops P) nm).prove (t, (), fun _ _ => ()) w) := by
  refine (val_bind ..).trans ?_
  exact congrArg (fun y : _ × P.R.Say => val g ((naming (R := P.R) (Cipher.ops P) nm).prove (t, y.2) y.1)) (val_sample ..)
theorem val_typed_prove (k : Array U8 56#usize) (x : Slice U8) (a y) (hy : y = AsconVrf.fn a (stmt H k x y).h) :
    (val H ((typed s text).prove (keyAt (bytes k.val)) a x ())).1.1 = (val (tab H) ((OO s).prove (stmt H k x y, (), fun _ _ => ())
      (AsconVrf.witness (stmt H k x y) a))).map (y, ·) := by
  have e := frame_prove (AsconVrf.aesFrame _ (PP s)) (AsconVrf.aesSystem (PP s) Stmt.name 0) (fun z => val H (layer s text z))
    (keyAt (bytes k.val)) a x
  have h := frame_h (AsconVrf.aesFrame _ (PP s)) (fun z => val H (layer s text (.inl z))) (keyAt (bytes k.val)) x y
  rw [stmt, val_via] at hy
  rw [stmt, val_via, val_via]
  refine e.trans ?_
  have hy := hy.trans (congrArg (AsconVrf.fn a) h)
  generalize val _ ((AsconVrf.aesFrame (Slice U8) (PP s)).point _ x) = z at hy
  subst hy
  exact congrArg (Option.map _) ((system_prove (P := PP s) ..).trans (congrArg (fun w => val (tab H) ((OO s).prove _ w)) (val_pure ..)))
theorem val_model_prove (k : vrf.PublicKey) (x : Slice U8) (a y) (hy : y = AsconVrf.fn a (stmt H k x y).h) :
    (val H ((model s).prove (pub k s) a x ())).1.1 = (val (tab H) ((OO s).prove (stmt H k x y, (), fun _ _ => ())
      (AsconVrf.witness (stmt H k x y) a))).map fun π => encode s _ (y, π) := by
  have e : val H ((model s).prove (pub k s) a x ()) = _ := val_map ..
  rw [e, Prod.map_fst, Prod.map_fst]
  exact (congrArg (Option.map (encode s _)) (val_typed_prove k x a y hy)).trans (Option.map_map ..)
end VrfRefine.AsconVrf
