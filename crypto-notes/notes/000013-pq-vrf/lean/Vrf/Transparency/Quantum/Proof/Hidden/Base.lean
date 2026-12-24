import Vrf.Transparency.Quantum.Statement.Hidden
import Vrf.Transparency.Quantum.Proof.Teller
import Vrf.Transparency.Proof.Plan
/-! # The back with all late generations ideal and all proofs simulated -/
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Labelling Function
variable {G X U Y Key Pub Z P S α ω : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) (T : Tester S (Key × Key) P V) (keep : Bool)

abbrev Base (X Y Key Pub : Type) (N : ℕ) (T : Tester S (Key × Key) P V) :=
  List (S × Option P) × Held X Y Key Pub N × T.σ × List (S × Fin N × Fin N)
def rightNow (keys : Fin N → Option (Key × Pub)) (u : T.σ × List (S × Fin N × Fin N)) (z : Z) : Bool :=
  ((T.guess u.1 z).bind fun x => (u.2.find? (·.1 = x.1)).map (x.2, ·.2)).any fun x =>
    if x.2.1 = x.2.2 then x.1.1 = x.1.2 && (keys x.2.1).any (·.1 = x.1.1)
    else (keys x.2.1).any (·.1 = x.1.1) && (keys x.2.2).any (·.1 = x.1.2)
def base : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Base X Y Key Pub N T →
    World (Pubs R X U) V (c.Reply (Hashes R X U V) Y Key Pub P × Base X Y Key Pub N T)
  | .pass (.inl c), s => (·, s) <$> call (Sum.inl c)
  | .pass (.inr z), s => (·, s) <$> own (T.answer s.2.2.1 (rightNow T s.2.1.keys s.2.2 z) z)
  | .pub j true, s => (fun p => (p, s.1, { s.2.1 with fakes := update s.2.1.fakes j (some p) }, s.2.2)) <$>
      left (left (L.keyless j (s.2.1.fakes j)))
  | .pub j false, s => (fun k => (k.2, s.1, { s.2.1 with keys := update s.2.1.keys j (some k) }, s.2.2)) <$>
      left (left (L.key j (s.2.1.keys j)))
  | .label j true x, s => left (left (L.keyless j (s.2.1.fakes j))) >>= fun p =>
      (fun r => (r.1, s.1, { s.2.1 with tables := update s.2.1.tables j r.2 }, s.2.2)) <$> L.draw p x (s.2.1.tables j)
  | .label j false x, s => left (left (L.key j (s.2.1.keys j))) >>= fun k =>
      (fun u : U => (L.label k.1 k.2 u, s)) <$> call (Sum.inl (Sum.inr x))
  | .key j, s => pure ((s.2.1.keys j).map (·.1), s)
  | .prove σ j j' _, s => (s.1.find? fun y => keep ∧ y.1 = σ).elim
      ((fun r => (r.1, (σ, r.1) :: s.1, s.2.1, r.2, s.2.2.2 ++ [(σ, j, j')])) <$> own (T.simulate σ s.2.2.1)) fun y => pure (y.2, s)

theorem source_last (j : Fin N) (l : Bool) : source false N j l = if l then .ideal else .real := by
  cases l <;> simp [source]
theorem isKey_last (s : Held X Y Key Pub N) (j : Fin N) (k : Key) :
    (isKey N s j k : Prober _ (Hashes R X U V) X Y Key Pub Bool) = pure ((s.keys j).any (·.1 = k)) := by
  unfold isKey; cases s.keys j <;> simp [j.2.ne]
variable {h : (c : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key) → ω →
    World (Pubs R X U) V (Two (Tell.Reply (Hashes R X U V) Y Pub) (fun _ => Bool) c × ω)}
  (hp : ∀ c w, h (.inl (.pass c)) w = (·, w) <$> call c)
include hp
theorem serve_passes {Q : Type} {A : Q → Type} (e : (x : Q) → (G ⊕ X) ⊕ Z) (f : (x : Q) → Hashes R X U V (e x) → A x) (p : Prog Q A α) (w : ω) :
    (p.via fun x => f x <$> (call (Sum.inl (Tell.pass (e x))) : Prober _ (Hashes R X U V) X Y Key Pub _)).serve h w =
    (·, w) <$> p.via fun x => f x <$> call (e x) := by
  rw [serve_via, ← serve_still]; simp [hp]
theorem base_serve (c) (s : Base X Y Key Pub N T) (w : ω) :
    ((storing keep c s.1).serve (back L T false N) s.2).serve h w = (fun r => (((r.1, r.2.1), r.2.2), w)) <$> base L T keep c s := by
  have g {β} (p : Prog G R β) := serve_passes hp (fun g => .inl (.inl g)) (fun _ => id) p w
  have z {β} (p : Prog Z V β) := serve_passes hp (fun g => .inr g) (fun _ => id) p w
  simp only [id_map] at g z
  obtain ⟨l, s, u⟩ := s
  rcases c with ((c | z') | ⟨j, _ | _⟩ | ⟨j, _ | _, x⟩ | j | ⟨σ, j, j', l'⟩) <;>
    simp only [storing, serve_map, serve_call, back, base, source_last, isKey_last]
  · simp [hp]
  · have : ∀ o : Option ((Key × Key) × Fin N × Fin N), (o.elim (pure false) fun x => if x.2.1 = x.2.2 then
        (fun b => decide (x.1.1 = x.1.2) && b) <$> pure ((s.keys x.2.1).any (·.1 = x.1.1)) else do
          pure ((← pure ((s.keys x.2.1).any (·.1 = x.1.1))) && (← pure ((s.keys x.2.2).any (·.1 = x.1.2)))) :
          Prober _ (Hashes R X U V) X Y Key Pub Bool) = pure (o.any fun x => if x.2.1 = x.2.2 then
            x.1.1 = x.1.2 && (s.keys x.2.1).any (·.1 = x.1.1) else (s.keys x.2.1).any (·.1 = x.1.1) && (s.keys x.2.2).any (·.1 = x.1.2)) := by
      rintro (_ | x); rfl; simp only [Option.elim, Option.any]; split <;> rfl
    rw [this]; simp [z, own, rightNow]
  · simp [g, left, via_via]
  · simp [g, left, via_via]
  · simp [g, left, via_via, hp]
  · simp [g, left, via_via]
  · simp
  · cases l.find? _ <;> simp [back, z, own]
omit hp
theorem stored_eq (F : Front R X U Y Key Pub V P S N α) : stored keep F = Prod.fst <$> F.serve (storing keep) [] := by
  cases keep
  · rw [stored, if_neg nofun]
    have := serve_abs (fun _ => ()) (h := storing (R := R) (U := U) (Y := Y) (Key := Key) (Pub := Pub) (V := V) false)
      (h' := fun c u => (·, u) <$> call c) (fun c l => by cases c <;> simp [storing, List.find?_eq_none.2]) F []
    rw [serve_still, via_self] at this
    simpa [Functor.map_map] using (congrArg (Prod.fst <$> ·) this).symm
  · rw [stored, if_pos rfl]; congr 2; funext c l; cases c <;> simp [storing]
def Base.first : Base X Y Key Pub N T := ([], Held.empty, T.start, [])
theorem late_stored (F : Front R X U Y Key Pub V P S N α) :
    late L T (stored keep F) = Prod.fst <$> F.serve (base L T keep) (Base.first T) := by
  rw [late, teller, stored_eq, serve_map, serve_map, serve_serve_pair, serve_map, serve_map, serve_serve_pair]
  simp only [serve_map, base_serve L T keep (h := idealGen L N) (fun _ _ => rfl) _ (_, _), Functor.map_map]
  refine Eq.trans ?_ (congrArg (Prod.fst <$> ·) (serve_abs Prod.fst (h := fun x (u : _ × Option Pub × List (X × Y)) =>
    (fun a => (a.1, (a.2.1, a.2.2), u.2)) <$> base L T keep x (u.1.1, u.1.2)) (fun c s => by simp [Functor.map_map]) F (Base.first T, none, [])))
  simp only [Functor.map_map]; rfl
end Vrf.Transparency.Post.Entries
