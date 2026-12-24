import VrfRefine.Rotatable.Proof.Privacy.Split
/-! # The reduction keeps the counts -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open Vrf.Nizk
variable {cap N : ℕ} {α β : Type} {long : Bool} {cut : Rows keys.Label → List (Rows keys.Label)}

theorem lab_onto : Function.Surjective lab := fun y =>
  ⟨.from (unbytes (le 40 (num320 y))) (by simp), by simp [lab, el_le, el_num320]⟩
theorem lab_unlab (y) : lab (unlab y) = y := @Function.rightInverse_invFun _ _ ⟨.repeat _ 0#u8⟩ _ lab_onto y
theorem unlab_lab (y) : unlab (lab y) = y := lab_injective (lab_unlab _)
abbrev FrontM (cap N : ℕ) (long : Bool) := Front KeyCalls Octets F320 F320 (Key long) Pub (Ans cap) Bytes (Vrf.Transparency.Says F320 F320 Pub) N
abbrev BackM (N : ℕ) := Back WQ Octets (Vrf.Transparency.Says F320 F320 Pub) N
abbrev BackC (N : ℕ) := Back ((Empty ⊕ Octets) ⊕ Pt) Octets (Vrf.Transparency.Says Octets keys.Label Bytes) N
abbrev ReplyC (cap : ℕ) (c : BackC N) := c.Reply (Hashes Nothing Octets Octets (Ans cap)) keys.Label Bytes Bytes Bytes
abbrev ReplyM (cap : ℕ) (long : Bool) (c : BackM N) := c.Reply (WR cap) F320 (Key long) Pub Bytes
def keyBytes (k : Key long) : Bytes := le (keyBits long / 8) (numb Fin.val k)
def before (l : List F320) : Bytes := l.flatMap fun y => le 40 (num320 y)
/-- The labels that go before a proof. -/
def prefixOf : Vrf.Transparency.Says Octets keys.Label Bytes → Bytes | .direct _ l => before (l.map (lab ·.2)) | _ => []
def blank (long : Bool) : Vrf.Transparency.Says F320 F320 Pub := .direct ⟨long, 0, 0, 0, 1, 0⟩ []
/-- Calls of the front on bytes as calls of the model's front, and both with no statement. -/
def carry (long : Bool) : (c : BackC N) → FrontM cap N long (ReplyC cap c)
  | .pass (.inl (.inl _)) => pure ()
  | .pass (.inl (.inr x)) => (fun _ => x) <$> call (Back.pass (Sum.inl (Sum.inr x)))
  | .pass (.inr z) => (patch z).via fun c => call (Back.pass c)
  | .pub j l => writePub <$> call (Back.pub j l)
  | .label j l x => unlab <$> call (Back.label j l x)
  | .key j => Option.map keyBytes <$> call (Back.key j)
  | .prove σ j j' l => Option.map (prefixOf σ ++ ·) <$> call (Back.prove (blank long) j j' l)
def erase (long : Bool) : (c : BackM N) → FrontM cap N long (ReplyM cap long c)
  | .prove _ j j' l => call (Back.prove (blank long) j j' l)
  | c => call c
def books (t : Books Octets F320 Pub N) : Books Octets keys.Label Bytes N :=
  { t with pub := writePub t.pub, entries := t.entries.map fun e => (e.1, unlab e.2) }
theorem via_mapM {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R β) (l : List α) :
    (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l <;> simp [*] <;> rfl
theorem mapM_map' {Q γ δ : Type} {R : Q → Type} {f : α → Prog Q R β} {f' : γ → Prog Q R δ} {a : α → γ} {m' : β → δ}
    (l : List α) (e : ∀ x, f' (a x) = m' <$> f x) : (l.map a).mapM f' = List.map m' <$> l.mapM f := by
  induction l <;> simp [*] <;> rfl
theorem map_mapM {Q γ : Type} {R : Q → Type} (f : α → Prog Q R β) (m : β → γ) (l : List α) :
    List.map m <$> l.mapM f = l.mapM fun x => m <$> f x := by
  simpa using (mapM_map' (a := id) (f := f) (m' := m) l fun _ => rfl).symm
theorem bind_eq {Q γ δ : Type} {R : Q → Type} {p : Prog Q R α} {p' : Prog Q R β} (φ : α → γ) (ψ : β → γ) (e : φ <$> p = ψ <$> p')
    {k : α → Prog Q R δ} {k' : β → Prog Q R δ} (H : γ → Prog Q R δ) (a : ∀ x, k x = H (φ x)) (b : ∀ x, k' x = H (ψ x)) : p >>= k = p' >>= k' := by
  rw [funext a, funext b, ← bind_map_left, e, bind_map_left]
theorem lift_eq (A : Spy cap N) : ∃ v, lift long A = A.via v ∧ ∀ b c t,
    (fun r => (r.1, books r.2)) <$> ((v c).serve (front (recut cut) b) t).via (erase long) = (front cut b c (books t)).via (carry long) := by
  refine ⟨_, rfl, fun b c t => ?_⟩
  have fst : (books t).entries.map (·.1) = t.entries.map (·.1) := by simp [books]
  rcases c with ((_ | x) | z) | x | xs | _ | j | ⟨x, y⟩
  · rfl
  · simp only [serve_map, serve_call, front, via_map, via_call, erase, carry, Functor.map_map]
  · simp only [serve_via, serve_call, front, serve_still, via_map, via_call, via_via, erase, carry, Functor.map_map]
  · simp only [serve_map, serve_call, front, fst, show (books t).barred = t.barred from rfl]
    split
    · rfl
    · simp only [via_map, via_call, erase, carry, Functor.map_map]; simp [books]
  · simp only [serve_map, serve_call, front, show (books t).barred = t.barred from rfl]
    split
    · rfl
    simp only [via_map, via_bind, via_call, via_pure, via_mapM, erase, carry, _root_.map_bind, map_pure]
    refine bind_eq (List.map (·.2)) (List.map (lab ·.2)) ?_ (fun l => (fun π : Option Bytes => (some (writePub t.pub, l.map unlab, π.map (before l ++ ·)),
      books { t with looked := xs ++ t.looked })) <$> call (Back.prove (blank long) t.gen t.gen t.late)) (fun l => ?_) fun l => ?_
    · simp only [map_mapM, _root_.map_bind, map_pure, bind_map_left, lab_unlab]; rfl
    · rfl
    · simp only [bind_map_left, List.map_map, Function.comp_def, unlab_lab]; rfl
  · simp only [serve_map, serve_call, front, show (books t).gen = t.gen from rfl]
    split
    swap; · rfl
    simp only [via_map, via_bind, via_call, via_pure, via_mapM, erase, carry, _root_.map_bind, map_pure, bind_map_left]
    refine bind_congr fun p => ?_
    rw [show (books t).entries = t.entries.map _ from rfl, mapM_map' (m' := fun r : Octets × F320 × F320 => (r.1, unlab r.2.1, unlab r.2.2))
      (f := fun e => call (Back.label _ t.first.isSome e.1) >>= fun y => pure (e.1, e.2, y)) _ fun _ => by simp; rfl, bind_map_left]
    refine bind_congr fun l => ?_
    simp only [recut, List.mapM_map, List.map_map, Function.comp_def, prefixOf, List.nil_append, Option.map_id_fun', id_map, Option.map_some, books]
    rfl
  · simp only [serve_map, serve_call, front, show (books t).gen = t.gen from rfl, show (books t).first = t.first from rfl]
    split
    · simp only [via_map, via_call, erase, carry, Functor.map_map]; rfl
    · rfl
  · simp only [serve_map, serve_call, front, fst, show (books t).barred = t.barred from rfl, show (books t).gen = t.gen from rfl,
      show (books t).looked = t.looked from rfl, show (books t).stolen = t.stolen from rfl]
    split
    · rfl
    · simp only [via_map, via_call, erase, carry, Functor.map_map]; simp [books]
theorem run_eq [NeZero N] (b) (A : Spy cap N) : (run (recut cut) b (lift long A)).via (erase long) = (run cut b A).via (carry long) := by
  obtain ⟨v, e, hv⟩ := lift_eq (long := long) (cut := cut) A
  simp only [run, e, via_bind, via_call, via_map, erase, carry, bind_map_left, serve_via, via_serve]
  refine bind_congr fun p => ?_
  have := serve_abs books (h := fun c t => ((v c).serve (front (recut cut) b) t).via (erase long))
    (h' := fun c t => (front cut b c t).via (carry long)) (hv b) A ⟨0, false, p, [], [], [], [], none⟩
  refine .trans ?_ (congrArg _ this)
  simp only [Functor.map_map, via_serve]; rfl
theorem of_erase {o : BackM N → Bool} (ho : ∀ s j j' l, o (.prove (blank long) j j' l) = o (.prove s j j' l)) {p : FrontM cap N long α} {n}
    (c : Law.Calls o (p.via (erase long)) n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret => trivial
  | draw d k ih => exact fun b m => ih b (c b m)
  | ask x k ih =>
    cases x
    case prove s j j' l => rw [Law.Calls, ← ho]; exact ⟨c.1, fun r => ih r (c.2 r)⟩
    all_goals exact ⟨c.1, fun r => ih r (c.2 r)⟩
theorem calls_patch {o : BackM N → Bool} (a b : ℕ) {n z} (l : a + b ≤ n) (ha : ∀ z, (o (.pass (.inr z))).toNat ≤ a)
    (hb : ∀ c, (o (.pass (.inl c))).toNat ≤ b) : Law.Calls o (carry (cap := cap) long (.pass (.inr z))) n := by
  simp only [carry, patch, via_bind, via_call]
  refine lawCalls_mono (lawCalls_bind (Hop.calls_call _ (ha z)) fun _ => ?_) l
  cases z <;> simp only [low] <;> (try split) <;> simp only [Option.elim, via_map, via_call, via_pure] <;>
    first | trivial | exact lawCalls_map _ (Hop.calls_call _ (hb _)) | exact lawCalls_map _ (lawCalls_map _ (Hop.calls_call _ (hb _)))
theorem counts_kept [NeZero N] {b} {A : Spy cap N} {q n} (f : (run cut b A).Fits q n) : let B := run (recut cut) b (lift long A)
    B.Fits q n ∧ Law.Calls (· matches .pass (.inl (.inl _))) B q ∧
    ∀ m, Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) (run cut b A) m →
      Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) B (m + q) := by
  refine ⟨⟨of_erase (fun _ _ _ _ => rfl) ?_, of_erase (fun _ _ _ _ => rfl) ?_⟩, of_erase (fun _ _ _ _ => rfl) ?_,
    fun m c => of_erase (fun _ _ _ _ => rfl) ?_⟩ <;> rw [run_eq] <;>
    [refine calls_via_one ?_ f.1; refine calls_via_one ?_ f.2; refine calls_via_one ?_ f.1;
      refine lawCalls_mono (calls_via_two (d := 1) ?_ c f.1) (by omega)] <;> rintro (((_ | _) | z) | _ | _ | _ | _) <;>
    first | trivial | exact lawCalls_map _ (Hop.calls_call _ le_rfl) | skip
  · refine calls_patch 1 0 le_rfl ?_ ?_ <;> exact fun _ => le_rfl
  · refine calls_patch 0 0 le_rfl ?_ ?_ <;> exact fun _ => le_rfl
  · refine calls_patch 0 1 le_rfl ?_ fun _ => Bool.toNat_le _; exact fun _ => le_rfl
  · refine calls_patch 0 1 le_rfl ?_ fun _ => Bool.toNat_le _; exact fun _ => le_rfl
end VrfRefine.Rotatable.Play
