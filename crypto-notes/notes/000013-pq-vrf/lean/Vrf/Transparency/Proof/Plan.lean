import Vrf.Transparency.Proof.Order
import Vrf.Nizk.Proof.Counts
/-! # One family of backs for all the games of the proof

A plan says which generations are ideal, who makes each proof, which keys are withheld and which public keys are marked. A
`Low` answers hash queries and requests for proofs: by the prover or by the simulator. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Function
variable {G X U Y Key Pub Z P K S α β τ : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

inductive Who | self | inner | ask
structure Plan (N : ℕ) where
  (ideal mark : Fin N → Bool → Prop) (withheld : Fin N → Prop) (who : Fin N → Fin N → Bool → Who)
structure Low (V : Z → Type) (S W P τ : Type) where
  hash : (z : Z) → τ → Prog Z V (V z × τ)
  prove : S → Option W → τ → Prog Z V (Option P × τ)
def Low.host {W : Type} {RG : G → Type} (lo : Low V S W P τ) : (c : Ask G Z S (Option W)) → τ → World RG V (c.Reply RG V P × τ)
  | .other g, t => (·, t) <$> call (Sum.inl g)
  | .hash z, t => own (lo.hash z t)
  | .prove s w, t => own (lo.prove s w t)
namespace Labelling
def Held.empty : Held X Y Key Pub N := ⟨fun _ => none, fun _ => none, fun _ => [], []⟩
def Held.wit (s : Held X Y Key Pub N) (j j' : Fin N) : Option (Key × Key) :=
  (s.keys j).bind fun k => (s.keys j').map fun k' => (k.1, k'.1)
def Held.note (s : Held X Y Key Pub N) (c : Prop) (p : Pub) : Held X Y Key Pub N := if c then { s with marked := p :: s.marked } else s
@[simp] theorem Held.note_keys (s : Held X Y Key Pub N) (c p) : (s.note c p).keys = s.keys := by unfold note; split <;> rfl
@[simp] theorem Held.note_fakes (s : Held X Y Key Pub N) (c p) : (s.note c p).fakes = s.fakes := by unfold note; split <;> rfl
@[simp] theorem Held.note_tables (s : Held X Y Key Pub N) (c p) : (s.note c p).tables = s.tables := by unfold note; split <;> rfl
theorem Held.note_marked (s : Held X Y Key Pub N) (c p) : (s.note c p).marked = if c then p :: s.marked else s.marked := by
  unfold note; split <;> rfl
end Labelling

section Left
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type}
@[simp] theorem left_pure (a : α) : (left (pure a : Prog Q A α) : Prog _ (Two A A') α) = pure a := rfl
@[simp] theorem left_bind (p : Prog Q A α) (f : α → Prog Q A β) :
    (left (p >>= f) : Prog _ (Two A A') β) = left p >>= fun a => left (f a) := via_bind ..
@[simp] theorem left_map (f : α → β) (p : Prog Q A α) : (left (f <$> p) : Prog _ (Two A A') β) = f <$> left p := via_map ..
@[simp] theorem left_call (x : Q) : (left (call x : Prog Q A _) : Prog _ (Two A A') _) = call (R := Two A A') (Sum.inl x) := via_call ..
theorem leaves_left {B : α → Prop} {p : Prog Q A α} (h : Leaves B p) : Leaves B (left p : Prog _ (Two A A') α) := leaves_via h _
theorem Twin.left {Rel : α → β → Prop} {p : Prog Q A α} {p' : Prog Q A β} (h : Twin Rel p p') :
    Twin Rel (left p : Prog _ (Two A A') α) (Core.left p') := h.via _
variable (L : Labelling R U Y Key Pub) (p : Pub) (x : X) (T : List (X × Y))
@[simp] theorem draw_via (h : (c : Q) → Prog Q' A' (A c)) : (L.draw p x T).via h = L.draw p x T := by
  unfold Labelling.draw; split <;> simp
@[simp] theorem draw_serve (h : (c : Q) → τ → Prog Q' A' (A c × τ)) (t : τ) : (L.draw p x T).serve h t = (·, t) <$> L.draw p x T := by
  unfold Labelling.draw; split <;> simp
@[simp] theorem left_draw : (left (L.draw p x T : Prog Q A _) : Prog _ (Two A A') _) = L.draw p x T := draw_via ..
end Left

namespace Labelling
variable (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} (Γ : System rel V P K) (a : Plan N)
@[simp] theorem key_some (j : ℕ) (k : Key × Pub) : L.key j (some k) = pure k := rfl
@[simp] theorem keyless_some (j : ℕ) (p : Pub) : L.keyless j (some p) = pure p := rfl
def pubOf (j : Fin N) (late : Bool) (s : Held X Y Key Pub N) : Prog G R (Pub × Held X Y Key Pub N) :=
  if a.ideal j late then
    (fun p => (p, Held.note { s with fakes := update s.fakes j (some p) } (a.mark j late) p)) <$> L.keyless j (s.fakes j)
  else (fun k => (k.2, Held.note { s with keys := update s.keys j (some k) } (a.mark j late) k.2)) <$> L.key j (s.keys j)
def labelOf (j : Fin N) (late : Bool) (x : X) (s : Held X Y Key Pub N) : Prog (G ⊕ X) (Pubs R X U) (Y × Held X Y Key Pub N) :=
  if a.ideal j late then left (L.keyless j (s.fakes j)) >>= fun p =>
    (fun r => (r.1, { s with tables := update s.tables j r.2 })) <$> L.draw p x (s.tables j)
  else left (L.key j (s.keys j)) >>= fun k => (fun u : U => (L.label k.1 k.2 u, s)) <$> call (Sum.inr x)
def keyOf (j : Fin N) (s : Held X Y Key Pub N) : Option Key := if a.withheld j then none else (s.keys j).map (·.1)

abbrev Req (R : G → Type) (X U Key : Type) (V : Z → Type) (P S : Type) := Asker (Pubs R X U) V S (Option (Key × Key)) P
def others (p : Prog (G ⊕ X) (Pubs R X U) α) : Req R X U Key V P S α := p.via fun c => call (Ask.other c)
def hashes (p : Prog Z V α) : Req R X U Key V P S α := p.via fun z => call (Ask.hash z)
/-- The back as an adversary against hiding, with the inner simulator's state beside the keys. -/
def askBack : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Held X Y Key Pub N × Γ.σ →
    Req R X U Key V P S (c.Reply (Hashes R X U V) Y Key Pub P × Held X Y Key Pub N × Γ.σ)
  | .pass (.inl c), u => (·, u) <$> call (Ask.other c)
  | .pass (.inr z), u => (·, u) <$> hashes (Γ.patched u.2 z)
  | .pub j late, u => (fun r => (r.1, r.2, u.2)) <$> others (left (L.pubOf a j late u.1))
  | .label j late x, u => (fun r => (r.1, r.2, u.2)) <$> others (L.labelOf a j late x u.1)
  | .key j, u => pure (keyOf a j u.1, u)
  | .prove σ j j' late, u => match a.who j j' late with
    | .inner => (fun r => (r.1, u.1, r.2)) <$> hashes (Γ.simulate σ u.2)
    | .ask => (·, u) <$> call (Ask.prove σ (u.1.wit j j'))
    | .self => (·, u) <$> (u.1.wit j j').elim (pure none) fun w => hashes ((Γ.prove σ w).via (Γ.patched u.2))
variable (lo : Low V S (Key × Key) P τ)
def proveOf (σ : S) (w : Option (Key × Key)) (i : Γ.σ) (t : τ) : Who → Prog Z V (Option P × Γ.σ × τ)
  | .inner => (fun r => (r.1.1, r.1.2, r.2)) <$> (Γ.simulate σ i).serve lo.hash t
  | .ask => (fun r => (r.1, i, r.2)) <$> lo.prove σ w t
  | .self => (fun r => (r.1, i, r.2)) <$> w.elim (pure (none, t)) fun w => ((Γ.prove σ w).via (Γ.patched i)).serve lo.hash t
/-- The same back with the layer below it. -/
def uni : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Held X Y Key Pub N × Γ.σ × τ →
    World (Pubs R X U) V (c.Reply (Hashes R X U V) Y Key Pub P × Held X Y Key Pub N × Γ.σ × τ)
  | .pass (.inl c), u => (·, u) <$> call (Sum.inl c)
  | .pass (.inr z), u => (fun r => (r.1, u.1, u.2.1, r.2)) <$> own ((Γ.patched u.2.1 z).serve lo.hash u.2.2)
  | .pub j late, u => (fun r => (r.1, r.2, u.2)) <$> left (left (L.pubOf a j late u.1))
  | .label j late x, u => (fun r => (r.1, r.2, u.2)) <$> left (L.labelOf a j late x u.1)
  | .key j, u => pure (keyOf a j u.1, u)
  | .prove σ j j' late, u => (fun r => (r.1, u.1, r.2)) <$> own (proveOf Γ lo σ (u.1.wit j j') u.2.1 u.2.2 (a.who j j' late))
def game (t : τ) (F : Front R X U Y Key Pub V P S N α) : World (Pubs R X U) V (α × Held X Y Key Pub N × Γ.σ × τ) :=
  F.serve (L.uni Γ a lo) (Held.empty, Γ.start, t)

theorem others_serve (p : Prog (G ⊕ X) (Pubs R X U) α) (t : τ) : (others p).serve lo.host t = (·, t) <$> left p := by
  rw [others, serve_via, left, ← serve_still]; simp [Low.host]
theorem hashes_serve (p : Prog Z V α) (t : τ) :
    (hashes p : Req R X U Key V P S α).serve lo.host t = own (p.serve lo.hash t) := by
  rw [hashes, serve_via, own_serve]; simp [Low.host]
theorem askBack_serve (F : Front R X U Y Key Pub V P S N α) (t : τ) :
    (F.serve (L.askBack Γ a) (Held.empty, Γ.start)).serve lo.host t =
      (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> L.game Γ a lo t F := by
  rw [serve_serve_pair, game, ← serve_abs (fun u : (Held X Y Key Pub N × Γ.σ) × τ => (u.1.1, u.1.2, u.2))
    (h' := L.uni Γ a lo) (fun c u => ?_) F ((Held.empty, Γ.start), t), Functor.map_map]
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [askBack, uni]
  · simp [Low.host]
  · simp [hashes_serve]
  · simp [others_serve]
  · simp [others_serve]
  · simp
  · cases a.who j j' l <;> simp only [proveOf]
    · cases u.1.1.wit j j' <;> simp [hashes_serve]
    · simp [hashes_serve]
    · simp [Low.host]
end Labelling

/-! ## The two layers below -/
section Lows
variable {W : Type} {rel : S → W → Prop} (Γ : System rel V P K) {RG : G → Type}
def Sound (rel : S → W → Prop) (σ : S) (w : Option W) : Prop := ∃ w' ∈ w, rel σ w'
/-- The prover. With `check`, a request without a witness is refused. -/
def raw (check : Prop) : Low V S W P Unit where
  hash z _ := (·, ()) <$> call z
  prove σ w _ := (·, ()) <$> if check → Sound rel σ w then w.elim (pure none) (Γ.prove σ) else pure none
def simStep (s : S) (t : Γ.State) : Prog Z V (Option P × Γ.State) :=
  (fun r => (r.1.1, { t with sim := r.1.2, simulated := s :: t.simulated, log := r.2 })) <$> record (Γ.simulate s t.sim) t.log
/-- The simulator, with the list of the requests that hold a witness. -/
def sim (check : Prop) : Low V S W P (Γ.State × List (S × W)) where
  hash z t := (fun r => (r.1, r.2, t.2)) <$> Γ.query true z t.1
  prove σ w t := if check → Sound rel σ w then
    (fun r => (r.1, r.2, if Sound rel σ w then w.toList.map (σ, ·) ++ t.2 else t.2)) <$> simStep Γ σ t.1 else pure (none, t)
/-- A request without a witness is not passed on. -/
def lift : (c : Ask G Z S (Option W)) → Asker RG V S W P (c.Reply RG V P)
  | .other g => call (Ask.other g) | .hash z => call (Ask.hash z)
  | .prove s w => w.elim (pure none) fun w => call (Ask.prove s w)
theorem raw_serve (c : Prop) (p : Prog Z V α) : p.serve (raw Γ c).hash () = (·, ()) <$> p := by
  have := serve_still call p (); rwa [via_self] at this
theorem sim_serve (c : Prop) (p : Prog Z V α) (t) :
    p.serve (sim Γ c).hash t = (fun r => (r.1, r.2, t.2)) <$> p.serve (Γ.query true) t.1 :=
  (serve_abs (fun o => (o, t.2)) (h := Γ.query true) (fun _ _ => rfl) p t.1).symm
variable (h : ¬ Γ.once)
include h
theorem real_lift (B : Asker RG V S (Option W) P α) : Γ.real (B.via lift) = Prod.fst <$> B.serve (raw Γ True).host () := by
  rw [System.real, serve_via, ← serve_abs (fun _ => ()) (fun c L => ?_) B [], Functor.map_map]
  rcases c with g | z | ⟨s, _ | w⟩ <;> simp [lift, System.realHost, Low.host, raw, Sound, System.Admits, h]
  split <;> simp
theorem ideal_lift (B : Asker RG V S (Option W) P α) : Γ.ideal true (Γ.forget (B.via lift)) =
    (fun r => ((r.1, r.2.2), r.2.1)) <$> B.serve (sim Γ True).host (Γ.first, []) := by
  rw [System.ideal_eq, System.forget, serve_via, serve_serve_pair, show (Γ.first, []) = Prod.swap ([], Γ.first) from rfl,
    ← serve_abs Prod.swap (h' := (sim Γ True).host) (fun c L => ?_) B ([], Γ.first), Functor.map_map]
  · rfl
  rcases c with g | z | ⟨s, _ | w⟩ <;>
    simp [lift, System.forgetHost, System.idealHost, Low.host, sim, Sound, System.Admits, h, simStep]
  split <;> simp [System.idealHost, Prod.swap]
end Lows
end Vrf.Transparency
