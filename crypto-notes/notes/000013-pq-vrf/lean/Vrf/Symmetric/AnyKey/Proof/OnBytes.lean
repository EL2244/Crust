import Vrf.Symmetric.AnyKey.Proof.Users
import Vrf.Symmetric.AnyKey.Proof.Crate
import Vrf.Symmetric.Proof.BytesApart
/-! # The crate on bytes -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole Qrom AsconVrf Function
open Common hiding beside right
open Cipher (Dg)
variable (s : Size) {In : Type} (bytes : In → Bytes)

theorem lawCalls_less {Q α : Type} {R : Q → Type} {o m : Q → Bool} {p : Prog Q R α} {n} (h : Law.Calls o p n) (hm : ∀ x, m x → o x) :
    Law.Calls m p n := by
  simpa only [one_mul, via_self] using Hop.calls_via (k := 1) (c' := m) (r := call) h fun x => Hop.calls_call _ (by
    have := hm x; cases e : m x <;> simp_all)
/-- The points of hashes. -/
abbrev Spot (In : Type) := (Hash In ⊕ Cipher.Pt (P s In)) ⊕ (AsconVrf.PK × In) × Block
abbrev Spot.Ans : Spot s In → Type := Two (Two (AsconVrf.Ans expand In) Cipher.Pt.Ans) fun _ => Dg
abbrev Spot.law : (w : Spot s In) → PMF (w.Ans s) := Proof.twoLaws (Proof.twoLaws (AsconVrf.law expand In) Cipher.ν) fun _ => unif Dg
def Spot.point : Spot s In → Point s In | .inl (.inl a) => .inl (.inl a) | .inl (.inr a) => .inl (.inr (.inl a)) | .inr o => .inr o
/-- The hash point of a string, and how its answer is written. -/
def site {y} : (z : Point s In) → address s bytes z = .inl y → Σ w : Spot s In, w.Ans s → Hashes s y
  | .inl (.inl a), h => ⟨.inl (.inl a), fun v => (h ▸ invFun (reading s bytes (.inl (.inl a))) v : Ans s (.inl y))⟩
  | .inl (.inr (.inl a)), h => ⟨.inl (.inr a), fun v => (h ▸ invFun (reading s bytes (.inl (.inr (.inl a)))) v : Ans s (.inl y))⟩
  | .inl (.inr (.inr _)), h => nomatch h
  | .inr o, h => ⟨.inr o, fun v => (h ▸ invFun (reading s bytes (.inr o)) v : Ans s (.inl y))⟩
theorem site_point {y} (z : Point s In) (h : address s bytes z = .inl y) : (site s bytes z h).1.point = z := by
  rcases z with (_ | _ | _) | _; exacts [rfl, rfl, (nomatch h), rfl]
theorem unif_inv {α β : Type} {_ : Fintype α} {n : Nonempty α} {_ : Fintype β} {f : α → β} (h : Bijective f) :
    (@unif β _ (n.map f)).map (invFun f) = unif α :=
  have := n.map f; unif_map_equiv ⟨invFun f, f, rightInverse_invFun h.2, leftInverse_invFun h.1⟩
theorem site_law {y} (z : Point s In) (h : address s bytes z = .inl y) :
    (Spot.law s (site s bytes z h).1).map (site s bytes z h).2 = Hashes.law s y := by
  have b := reading_bijective s bytes z
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩
  all_goals cases h
  all_goals exact unif_inv b
/-- Where a string is answered. -/
def place (y : Use × Bytes ⊕ Bytes) : Σ t : Spot s In ⊕ Use × Bytes ⊕ Bytes, Two (Spot.Ans s) (Hashes s) t → Hashes s y :=
  if h : ∃ z, Named s z ∧ address s bytes z = .inl y then ⟨.inl (site s bytes _ h.choose_spec.2).1, (site s bytes _ h.choose_spec.2).2⟩
  else ⟨.inr y, id⟩
theorem place_inj : Injective fun y => (place s bytes y).1 := fun y y' e => by
  change (place s bytes y).1 = (place s bytes y').1 at e
  by_cases h : ∃ z, Named s z ∧ address s bytes z = .inl y <;> by_cases h' : ∃ z, Named s z ∧ address s bytes z = .inl y'
  · rw [place, place, dif_pos h, dif_pos h'] at e
    have := congrArg (address s bytes <| Spot.point s ·) (Sum.inl_injective e)
    simp only [site_point, h.choose_spec.2, h'.choose_spec.2] at this
    exact Sum.inl_injective this
  · rw [place, place, dif_pos h, dif_neg h'] at e; cases e
  · rw [place, place, dif_neg h, dif_pos h'] at e; cases e
  · rw [place, place, dif_neg h, dif_neg h'] at e; exact Sum.inr_injective e
theorem shift {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (A : Env Q R) (B : Env Q' R') (C : Env Q'' R'') :
    Via (beside (beside A B) C) (beside (beside A C) B) fun
      | .inl (.inl x) => call (R := Two (Two R R'') R') (.inl (.inl x)) | .inl (.inr x) => call (R := Two (Two R R'') R') (.inr x)
      | .inr x => call (R := Two (Two R R'') R') (.inl (.inr x)) :=
  ((Via.assoc.trans (Via.swap.onRight' A)).trans Via.unassoc).congr fun x => by
    rcases x with (x | x) | x <;> simp only [Via.assocMap, Via.onRight, Proof.swap, Via.unassocMap, Core.right, via_call]
theorem via_back : Via (world s) (beside (typedWorld s) (.random (Hashes.law s))) (back s bytes) := by
  have a : Via (.random (Hashes.law s)) (.random (Proof.twoLaws (Spot.law s (In := In)) (Hashes.law s))) _ :=
    Via.rename (fun y => (place s bytes y).2) (place_inj s bytes) fun y => by
      show PMF.map (place s bytes y).2 (Proof.twoLaws _ _ (place s bytes y).1) = _
      by_cases h : ∃ z, Named s z ∧ address s bytes z = .inl y
      · rw [show place s bytes y = _ from dif_pos h]; exact site_law ..
      · rw [show place s bytes y = _ from dif_neg h]; exact PMF.map_id _
  have two {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) :
      Via (.random (Proof.twoLaws ν ν')) (beside (.random ν) (.random ν')) call :=
    (Via.randomTwo ν ν' (fun _ => rfl) fun _ => rfl).back fun _ => via_call ..
  have b := (a.trans (two _ _)).trans (((two _ _).trans ((two _ _).onLeft _)).onLeft _)
  refine ((((b.onLeft ciphers).trans (shift _ _ _)).trans ((shift _ _ _).onLeft _)).trans ((Via.assoc.onLeft _).onLeft _)).congr fun y => ?_
  rcases y with y | c
  · simp only [Proof.onLeft, left, via_via, via_map, via_call]
    by_cases h : ∃ z, Named s z ∧ address s bytes z = .inl y
    · rw [show place s bytes y = _ from dif_pos h, back, dif_pos h]
      have e := h.choose_spec.2
      generalize_proofs
      generalize h.choose = z at *
      rcases z with (_ | _ | _) | _
      any_goals simp only [site, Proof.onLeft, left, via_via, via_call, Via.assocMap]
      exact nomatch e
    · rw [show place s bytes y = _ from dif_neg h, back, dif_neg h]
      simp only [Proof.onLeft, via_call, Core.right, id_map]
  · simp only [Proof.onLeft, left, via_call, back, Via.assocMap]
variable {bytes} (hb : bytes.Injective)
include hb
theorem back_layer {z : Point s In} (hz : Named s z) :
    (layer s bytes z).via (back s bytes) = call (R := Two (Point.Ans s) (Hashes s)) (.inl z) := by
  rw [layer_eq, via_map, via_call]
  have key (y) (e : address s bytes z = .inl y) : (fun v => reading s bytes z (e ▸ v)) <$> back s bytes (.inl y) =
      call (R := Two (Point.Ans s) (Hashes s)) (.inl z) := by
    have h : ∃ z, Named s z ∧ address s bytes z = .inl y := ⟨z, hz, e⟩
    rw [back, dif_pos h]
    suffices ∀ z' (e' : address s bytes z' = .inl y), z' = z → (fun v => reading s bytes z (e ▸ v)) <$>
        (fun v => (e' ▸ invFun (reading s bytes z') v : Ans s (.inl y))) <$> left (R' := Hashes s) (call z') =
        call (R := Two (Point.Ans s) (Hashes s)) (.inl z) from
      this _ _ (address_inj s bytes hb h.choose_spec.1 hz (h.choose_spec.2.trans e.symm))
    rintro z' e' rfl
    rw [Functor.map_map, left, via_call]
    refine (congrArg (· <$> _) (funext fun v => ?_)).trans (id_map _)
    have cast {a b : Raw} (p : a = b) (p' : b = a) (v : Ans s a) : (p' ▸ (p ▸ v : Ans s b) : Ans s a) = v := by subst p; rfl
    exact (congrArg _ (cast e' e.symm _)).trans (rightInverse_invFun (reading_bijective s bytes _).2 v)
  rcases z with (((_ | _ | _) | ⟨_, _⟩) | (_ | _ | _ | _ | _ | _ | _) | _) | ⟨⟨_, _⟩, _⟩
  any_goals exact key _ rfl
  exact id_map _
theorem und_call {z : Point s In} (hz : Named s z) : (writing s bytes).Undoes (back s bytes) (call z) :=
  (congrArg _ (via_call ..)).trans ((back_layer s hb hz).trans (via_call ..).symm)
/-- The same for code below H′. -/
abbrev Low {α} (p : Nizk.World (AsconVrf.Ans expand In) (Cipher.V (P s In)) α) : Prop := (writing s bytes).Undoes (back s bytes) (left p)
theorem low_left {α} (p : Prog _ (AsconVrf.Ans expand In) α) : Low s (bytes := bytes) (left p) := by
  rw [Low, left, left, via_via]; exact Writing.Undoes.via p fun x => by rw [via_call]; exact und_call s hb trivial
theorem low_run {α} (p) : Low s (bytes := bytes) (run (α := α) (shared (P s In)) p) := by
  rw [Low, left, run, via_via]
  refine Writing.Undoes.via p fun x => ?_
  rcases x with x | c | c
  exacts [low_left s hb (call x), und_call s hb (z := .inl (.inr (.inr (.inr c)))) trivial, c.elim]
omit hb in
theorem low_own {α} {p : Prog _ (Cipher.V (P s In)) α} (h : p.via (fun z => (layer s bytes (.inl (.inr z))).via (back s bytes)) =
    p.via fun z => call (R := Two (Point.Ans s) (Hashes s)) (.inl (.inl (.inr z)))) : Low s (bytes := bytes) (Nizk.own p) := by
  simp only [Low, Writing.Undoes, Nizk.own, left, via_via, via_call]; exact h
theorem off (z : Cipher.Z (P s In)) (h : salty z = false) : (layer s bytes (.inl (.inr z))).via (back s bytes) =
    call (R := Two (Point.Ans s) (Hashes s)) (.inl (.inl (.inr z))) :=
  back_layer s hb (by rcases z with z | z; (cases z <;> trivial); trivial)
theorem sees (t : St In) : Sees (Cipher.ops (P s In)) (fun z => (layer s bytes (.inl (.inr z))).via (back s bytes))
    (fun z => call (R := Two (Point.Ans s) (Hashes s)) (.inl (.inl (.inr z)))) t.name t.name :=
  cipher_sees (off s hb) rfl (back_layer s hb (named_salt s t))
omit hb in
theorem verify_eq (t π) : (aesSystem (P s In) Stmt.name 0).verify t π = (naming (R := (P s In).R) (Cipher.ops _) Stmt.name).verify t π :=
  if_pos trivial
theorem low_verify (t π) : Low s (bytes := bytes) (Nizk.own ((aesSystem (P s In) Stmt.name 0).verify t π)) :=
  low_own s (by rw [verify_eq s]; exact verify_via cipher_blind (off s hb) (sees s hb t) _)
theorem low_prove (t w) : Low s (bytes := bytes) (Nizk.own ((aesSystem (P s In) Stmt.name 0).prove t w)) := low_own s <| by
  refine (via_bind ..).trans (.trans ?_ (via_bind ..).symm)
  refine congrArg (sample _ >>= ·) (funext fun y => ?_)
  refine .trans ?_ (prove_via cipher_blind (off s hb) (x := (t, y.2)) (sees s hb t) y.1)
  exact (id_map _).symm.trans (congrArg (· <$> _) (funext fun | none => rfl | some _ => rfl))
theorem parts : Frame.Parts (aesFrame In (P s In)) (aesSystem (P s In) Stmt.name 0) (writing s bytes) (back s bytes) :=
  ⟨fun _ => low_left s hb, fun _ => low_run s hb _, low_prove s hb, low_verify s hb, fun z => und_call s hb (z := .inr z) trivial⟩
theorem low_keygen : Low s (bytes := bytes) (aesFrame In (P s In)).keygen := by
  with_reducible exact Writing.low_bind (Writing.low_sample _) fun _ => Writing.low_bind (Writing.low_sample _) fun _ =>
    Writing.low_map _ (low_run s hb _)
omit hb in
theorem back_one : ∀ y, Law.Plain (fun _ => true) (back s bytes y) 1
  | .inr _ => ⟨rfl, one_pos, fun _ => trivial⟩
  | .inl _ => by rw [back]; split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
omit hb in
theorem layer_plain (z) : NoDraw (layer s bytes z) := by rw [layer_eq]; exact noDraw_map _ (noDraw_call _)
theorem faithful : (writing s bytes).Faithful (back s bytes) (typedWorld s) (world s) (Hashes.law s) :=
  (parts s hb).faithful (via_back s bytes) (back_one s) (layer_plain s) (low_keygen s hb) keyAt_key (fun pk => Subtype.ext (key_keyAt pk.2))
    str_injective (by simp only [writing]; with_reducible exact decode_encode s In)
omit hb
theorem tabled_typed : Quantum.Tabled (typedWorld s (In := In)) Qrom.all := Normal.tabled_beside (Proof.whole_tabled (whole_aes _) _) _
theorem tabled_world : Quantum.Tabled (world s) Qrom.all :=
  Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _) (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) _
theorem onBytes (H : Cipher.SoundNamed) : OnBytes := fun s In bytes hb =>
  ⟨rfl, faithful s hb, (parts s hb).anyKey (faithful s hb) (tabled_typed s) (tabled_world s) (parse s In [])
      (fun t π => (congrArg NoDraw (verify_eq s t π)).mpr (brief_cipher (P := P s In) Stmt.name t π).1) (crateAnyKey H In _ (setting_crate s) (setting_wired s)),
    (faithful s hb).correct (crateCorrect In _ (setting_crate s) (setting_wired s))⟩
theorem secret (H : CrateSecret) : Secret := fun s In _ bytes ν hb hν A q n hq hn => by
  obtain ⟨e, c, r⟩ := (written _ _ _ _ _ _ _ _ _ _ _ _ (faithful s hb) (tabled_typed s) (tabled_world s)).2.2
    ((crate In (setting s)).lasting 1 false true) (fun _ => unif Dg) A
  refine e.trans_le (H In (setting s) ν (setting_crate s) (setting_wired s) hν _ q n ⟨fun k => ?_, fun k => ?_⟩)
  · exact lawCalls_less (c q hq k) fun | .inl (.inl _), _ => rfl
  · refine lawCalls_less (r Sum.isLeft n (fun k => lawCalls_less (hn k) ?_) k) ?_ <;> exact fun | .inr (.inl _), _ => rfl
end Vrf.Symmetric.Coded
