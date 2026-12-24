import Vrf.Transparency.Quantum.Proof.Checked
import Vrf.Transparency.Proof.Bits
/-! # The games of the proof: every request for a proof goes to one layer below -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
variable {G X U Y Key Pub Z P K S α β τ : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

/-- A system that does nothing, in the place of the inner simulator. -/
@[reducible] def idle (rel : S → Key × Key → Prop) (V : Z → Type) (P : Type) : System rel V P Unit where
  prove _ _ := pure none
  verify _ _ := pure false
  once := False
  σ := Unit
  start := ()
  set _ _ := none
  simulate _ u := pure (none, u)
  secret _ := ()
  guess _ _ := []
  extract _ _ _ := none
def asking (two : Bool) (t : ℕ) (flag : Prop) : Plan N := { plan two t flag with mark := fun _ _ => False, who := fun _ _ _ => .ask }
theorem asking_succ (t : ℕ) : asking (N := N) false t True = asking false (t + 1) False := by rw [asking, plan_succ]; rfl
variable (L : Labelling R U Y Key Pub) (rel : S → Key × Key → Prop)
section
variable (two t flag) (lo : Low V S (Key × Key) P τ)
abbrev step := L.uni (X := X) (N := N) (idle rel V P) (asking two t flag) lo
abbrev play (s : τ) (F : Front R X U Y Key Pub V P S N α) := L.game (idle rel V P) (asking two t flag) lo s F
theorem step_hash (z u) : step (X := X) (N := N) L rel two t flag lo (.pass (.inr z)) u =
    (fun r => (r.1, u.1, u.2.1, r.2)) <$> own (lo.hash z u.2.2) := by
  simp only [uni]; rw [show (idle rel V P).patched u.2.1 z = call z from rfl, serve_call]
theorem step_prove (σ j j' l u) : step (X := X) (N := N) L rel two t flag lo (.prove σ j j' l) u =
    (fun r => (r.1, u.1, u.2.1, r.2)) <$> own (lo.prove σ (u.1.wit j j') u.2.2) := by
  simp [uni, asking, proveOf]
end

/-! ## Layers -/
/-- The simulator, with the witness of each request. -/
def tested (T : Tester S (Key × Key) P V) : Low V S (Key × Key) P (T.σ × List (S × Option (Key × Key))) where
  hash z u := (·, u) <$> T.answer u.1 ((T.guess u.1 z).any fun x => (u.2.find? (·.1 = x.1)).any (·.2 = some x.2)) z
  prove σ w u := (fun r => (r.1, r.2, u.2 ++ [(σ, w)])) <$> T.simulate σ u.1
variable (lo : Low V S (Key × Key) P τ)
/-- The witness is replaced by the only one. -/
def lone : Low V S (Key × Key) P τ :=
  ⟨lo.hash, fun σ _ u => if (only rel σ).isSome then lo.prove σ (only rel σ) u else pure (none, u)⟩
def cached : Low V S (Key × Key) P (List (S × Option P) × τ) where
  hash z u := (fun r => (r.1, u.1, r.2)) <$> lo.hash z u.2
  prove σ w u := (u.1.find? fun y => y.1 = σ).elim ((fun r => (r.1, (σ, r.1) :: u.1, r.2)) <$> lo.prove σ w u.2) fun y => pure (y.2, u)
def store : (c : Back ((G ⊕ X) ⊕ Z) X S N) → List (S × Option P) →
    Front R X U Y Key Pub V P S N (c.Reply (Hashes R X U V) Y Key Pub P × List (S × Option P))
  | .prove s j j' late, l => (l.find? fun y => y.1 = s).elim
      ((fun π => (π, (s, π) :: l)) <$> call (Back.prove s j j' late)) fun y => pure (y.2, l)
  | c, l => (·, l) <$> call c
def note : (c : Back ((G ⊕ X) ⊕ Z) X S N) → List S → Front R X U Y Key Pub V P S N (c.Reply (Hashes R X U V) Y Key Pub P × List S)
  | .prove s j j' late, l => (·, s :: l) <$> call (Back.prove s j j' late)
  | c, l => (·, l) <$> call c
theorem stored_true (F : Front R X U Y Key Pub V P S N α) : stored true F = Prod.fst <$> F.serve store [] := by
  simp only [stored, if_true]; congr 2
theorem noting_eq (F : Front R X U Y Key Pub V P S N α) : noting F = F.serve note [] := by
  unfold noting; congr 1
theorem stored_map (keep) (f : α → β) (F : Front R X U Y Key Pub V P S N α) : stored keep (f <$> F) = f <$> stored keep F := by
  cases keep; rfl; simp [stored_true]
theorem noting_fst (F : Front R X U Y Key Pub V P S N α) : Prod.fst <$> noting F = F := by
  rw [noting_eq]
  refine (serve_fst (g := call) (Inv := fun _ => True) (fun _ _ _ => Hop.leaves_true _) (fun c l _ => ?_) F trivial).trans (via_self _)
  cases c <;> simp [note]
theorem play_stored (two t flag) (s : τ) (F : Front R X U Y Key Pub V P S N α) :
    Prod.fst <$> play L rel two t flag lo s (stored true F) = Prod.fst <$> play L rel two t flag (cached lo) ([], s) F := by
  have := serve_abs (fun u : List (S × Option P) × Held X Y Key Pub N × Unit × τ => (u.2.1, u.2.2.1, u.1, u.2.2.2))
      (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (store x u.1).serve (step L rel two t flag lo) u.2)
      (h' := step L rel two t flag (cached lo)) (fun c u => ?_) F ([], Held.empty, (), s)
  · rw [stored_true, play, play, game, game, serve_map, serve_serve_pair]
    refine .trans ?_ (congrArg (Prod.fst <$> ·) this)
    simp only [Functor.map_map]
  rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [store, serve_map, serve_call, step_hash, step_prove]
  case prove => cases e : u.1.find? (·.1 = σ) <;> simp [cached, e, step_prove]
  all_goals simp [uni, cached]

/-! ## Orders -/
variable {pubs : S → List Pub} {sup : X → U → Prop}
theorem keeps_layer {M ω : Type} {O : Order (Back.Reply (X := X) (N := N) (S := S) (Hashes R X U V) Y Key Pub P) M}
    {h : (c : Back ((G ⊕ X) ⊕ Z) X S N) → ω → Front R X U Y Key Pub V P S N (c.Reply (Hashes R X U V) Y Key Pub P × ω)}
    (hh : ∀ c w m, O.ok c m → O.Keeps (fun r m' => m' = O.next c m r.1) (h c w) m) {Post : α → M → Prop}
    {F : Front R X U Y Key Pub V P S N α} {m} (hF : O.Keeps Post F m) (w) : O.Keeps (fun r => Post r.1) (F.serve h w) m := by
  induction F generalizing m w with
  | ret a => exact hF
  | draw l k ih => exact fun c => ih c (hF c) w
  | ask x k ih => exact (hh x w m hF.1).bind fun r m' e => e ▸ ih r.1 (hF.2 _) r.2
theorem orderly_stored {Post} {F : Front R X U Y Key Pub V P S N α} (hF : Orderly L rel pubs sup Post F) (keep) :
    Orderly L rel pubs sup Post (stored keep F) := by
  cases keep; exact hF
  rw [stored_true]
  refine Order.Keeps.map (keeps_layer (fun c w m ok => ?_) hF [])
  cases c <;> simp only [store]
  case prove => cases w.find? _; exacts [.map (.call ok fun _ => rfl), rfl]
  all_goals exact .map (.call ok fun _ => rfl)
theorem orderly_noting {Post} {F : Front R X U Y Key Pub V P S N α} (hF : Orderly L rel pubs sup Post F) :
    Orderly L rel pubs sup (fun r => Post r.1) (noting F) := by
  rw [noting_eq]
  refine keeps_layer (fun c w m ok => ?_) hF []
  cases c <;> exact .map (.call ok fun _ => rfl)
/-- The statements proved so far. -/
def notes : Order (Back.Reply (X := X) (N := N) (S := S) (Hashes R X U V) Y Key Pub P) (List S) :=
  ⟨fun _ _ => True, fun | .prove s .., m, _ => s :: m | _, m, _ => m⟩
theorem notes_kept (keep) (F : Front R X U Y Key Pub V P S N α) : notes.Keeps (fun r m => m ⊆ r.2) (stored keep (noting F)) [] := by
  rw [noting_eq]
  cases keep
  · refine Order.Keeps.serve (J := fun (l : List S) (m : List S) => m ⊆ l) (fun c l m i => ?_) F fun _ => id
    cases c <;> refine .map (.call trivial fun _ => ?_) <;> first | exact i | exact List.cons_subset_cons _ i
  rw [stored_true, serve_serve_pair, Functor.map_map]
  refine .map (Order.Keeps.serve (J := fun (l : List S × List (S × Option P)) (m : List S) => m ⊆ l.1) (fun c l m i => ?_) F fun _ => id)
  cases c <;> simp only [note, store, serve_map, serve_call, Functor.map_map]
  case prove =>
    cases l.2.find? _
    · exact .map (.map (.call trivial fun _ => List.cons_subset_cons _ i))
    · exact List.subset_cons_of_subset _ i
  all_goals exact .map (.call trivial fun _ => i)
end Vrf.Transparency.Post
