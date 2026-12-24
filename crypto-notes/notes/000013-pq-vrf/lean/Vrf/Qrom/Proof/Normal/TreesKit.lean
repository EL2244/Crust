import Vrf.Qrom.Statement.Trees
import Vrf.Qrom.Proof.Normal.Nested
import Vrf.Qrom.Played
import Vrf.Vole.Sound.Lawful
/-! # What the proofs on trees need of a prover, and counts of calls -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Quantum (Tabled Code)
open Common hiding right map_bind
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt Probe Brief val)
open scoped ENNReal
variable {Q Z G α β : Type} {R : Q → Type} {V : Z → Type} {RG : G → Type} {S : System Q R} {Sh : Shape}
  {Rl : Rel Sh.K Sh.Wit Sh.Pad} {a o : G → Bool}

/-- The simulator's steps on a cell make n calls, the prover draws nothing, and a programmed point names its statement. -/
structure Prover.Good (Γ : Prover Rl V) (n : ℕ) : Prop where
  kept : ∀ x r, Brief (Γ.kept x r) n
  keep : ∀ t x, fixed t (Γ.O.keep Γ.F x) = Γ.cell.map fun r => val t (Γ.kept x r)
  prove : ∀ κ x w, NoDraw (Γ.prove κ x w)
  one : ∀ z s s', Γ.names z s → Γ.names z s' → s = s'
  named : ∀ t x r m z, val t (Γ.kept x r) = some m → Γ.F.install m.plan m.v.h z ≠ none ∨ Γ.T.guess m z ≠ none → Γ.names z x.1
  labels : ∀ m z, Γ.T.guess m z ≠ none → Nonempty Sh.E
theorem kept_x (Γ : Prover Rl V) {t x r m} (h : val t (Γ.kept x r) = some m) :
    m.x = x ∧ m.σ = val t (Γ.O.salt x.1 (val t Γ.O.nonce)) ∧ ∃ σ c s d, m.v = val t (Γ.O.look x σ c s d) := by
  simp only [Prover.kept, Vole.val_bind] at h
  split at h
  · simp only [Vole.val_bind] at h
    split at h
    · simp only [Vole.val_bind, Vole.val_pure, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, _, _, _, _, rfl⟩
    · cases h
  · cases h

/-! ## Counts -/
theorem reads_plain {p : Prog G RG α} {k} (h : Reads a all p k) : Law.Plain a p k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact h
  | ask x f ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem brief_plain {p : Prog Z V α} {k} (h : Brief p k) : Law.Plain all p k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact h.1
  | ask x f ih => exact ⟨rfl, h.2.1, fun r => ih r ⟨h.1 r, h.2.2 r⟩⟩
theorem reads_via {p : Prog Q R α} {t k} {f : (x : Q) → Prog G RG (R x)} (h : Law.Plain all p t) (hf : ∀ x, Reads a o (f x) k) :
    Reads a o (p.via f) (t * k) := by
  induction p generalizing t with
  | ret => trivial
  | draw => exact h.elim
  | ask x c ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h.2.1
    exact ((hf x).bind fun r => ih r (h.2.2 r)).mono (by simp [Nat.add_mul, Nat.add_comm])
theorem reads_zero {p : Prog Q R α} {f : (x : Q) → Prog G RG (R x)} (h : NoDraw p) (hf : ∀ x, Reads a o (f x) 0) :
    Reads a o (p.via f) 0 := by
  induction p with
  | ret => trivial
  | draw => exact h.elim
  | ask x c ih => exact (hf x).bind (n := 0) fun r => ih r (h r)
section Query
variable {O : Ops Rl Z V} {F : Faker O} (T : O.Tells F) (l : List (Rl.St × Option (O.Kept F))) (z : Z)
theorem reads_query {G' : Type} {RG' : G' → Type} {f : (c : _) → Prog G RG (Probe.Reply Rl RG' V c)} {i k}
    (h : ∀ s δ, Reads a o (f (.test s δ)) i) (h' : Reads a o (f (.hash z)) k) : Reads a o ((T.query l z).via f) (i + k) := by
  unfold Ops.Tells.query
  split
  · trivial
  · split
    · rw [via_call]; exact h'.mono (by omega)
    · rw [via_bind, via_call]
      refine (h ..).bind fun w => ?_
      cases w.bind _
      · rw [Option.elim_none, via_call]; exact h'
      · trivial
/-- The answer to a query, from the oracle's value and the tests. -/
def told (v : V z) (test : Rl.St → Bits Sh.Label → Option (Bits Sh.Wit)) : V z :=
  (l.findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z).getD <|
    (l.findSome? fun y => y.2.bind fun m => (T.guess m z).map (m, ·)).elim v fun y => ((test y.1.x.1 y.2).bind (T.tell y.1 · z)).getD v
theorem val_query (g : (c : _) → Probe.Reply Rl RG V c) :
    val g (T.query l z) = told T l z (g (.hash z)) fun s δ => g (.test s δ) := by
  unfold Ops.Tells.query told
  split
  · next e => rw [e]; rfl
  · next e =>
    rw [e]
    split
    · next e => rw [e]; rfl
    · next m δ e =>
      rw [e, Vole.val_bind, Vole.val_call, Option.getD_none, Option.elim_some]
      cases Option.bind (g (.test m.x.1 δ)) _ <;> rfl
theorem noDraw_query : NoDraw (T.query (RG := RG) l z) := by
  have := reads_query (a := all) (o := fun _ => false) T l z (RG' := RG) (f := call) (i := 0) (k := 0)
    (fun _ _ => ⟨rfl, le_rfl, fun _ => trivial⟩) ⟨rfl, le_rfl, fun _ => trivial⟩
  rw [via_self] at this; exact this.noDraw
theorem findSome_one {γ δ : Type} {f : γ → Option δ} {l : List γ} {y : γ} (m : y ∈ l) (h : ∀ x ∈ l, f x ≠ none → x = y) :
    l.findSome? f = [y].findSome? f := by
  cases e : l.findSome? f with
  | none => simp [List.findSome?_eq_none_iff.1 e y m]
  | some v =>
    obtain ⟨x, hx, u⟩ := List.exists_of_findSome?_eq_some e
    obtain rfl := h x hx (by simp [u])
    simp [u]
end Query

variable {X : Subject S Rl} {Γ : Prover Rl V} {t n : ℕ}
/-- A simulated answer costs 2 t calls to the system and n + 2 private calls. -/
theorem reads_answers (fair : X.Fair t) (good : Γ.Good n) {f : (c : _) → Prog G RG (Two (Two R S.Seen) (Own X Γ) c)} {i k}
    (h : ∀ x, Reads a o (f (.inl x)) i) (h' : ∀ z, Reads a o (f (.inr z)) k) (p c) :
    Reads a o ((answers X Γ p c).via f) (2 * t * i + (n + 2) * k) := by
  have up {β} {p : Looks S β} (u : Law.Plain all p t) : Reads a o ((left p).via f) (t * i) := by
    rw [left, via_via]; exact reads_via u fun x => by rw [via_call]; exact h x
  have own {β m} {p : Prog Z V β} (u : Law.Plain all p m) : Reads a o ((right (left p)).via f) (m * k) := by
    rw [left, right, via_via, via_via]; exact reads_via u fun x => by rw [via_call, via_call]; exact h' _
  have entry (c x) : Reads a o ((right (right (call (R := fun _ => Γ.Cell) c)) >>= fun r => right (left (Γ.kept x r))).via f)
      (k + n * k) := by
    rw [via_bind]; exact Reads.bind (by simpa only [right, via_call] using h' (.inr c)) fun _ => own (brief_plain (good.kept ..))
  have one (z) : Law.Plain all (call z : Prog Z V _) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  rcases c with z | c
  · simp only [answers]
    split
    · rw [via_bind]
      refine ((up (fair.look ..)).bind (n := k + n * k + (t * i + 1 * k)) fun v => ?_).mono (by ring_nf; omega)
      rw [via_bind]
      refine (entry ..).bind fun m => ?_
      rw [via_via]
      exact reads_query _ _ _ (fun _ _ => up (fair.test ..)) (own (one z))
    · exact (own (one z)).mono (by ring_nf; omega)
  · simp only [answers]
    rw [via_bind]
    refine ((up (fair.look ..)).bind (n := k + n * k) fun v => ?_).mono (by ring_nf; omega)
    rw [via_map]; exact (entry ..).map _
theorem noDraw_answers (fair : X.Fair t) (good : Γ.Good n) (p c) : NoDraw (answers X Γ p c) := by
  have := reads_answers (a := all) (o := fun _ => false) fair good (f := call) (i := 0) (k := 0)
    (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) p c
  rw [via_self] at this; exact this.noDraw
theorem own_zero {σ : Type} {m : Q → Bool} {h : (x : Q) → σ → Prog G RG (R x × σ)} (u : ∀ x s, ¬ m x → Law.Calls o (h x s) 0)
    (p : Prog Q R α) (s n) : Law.Own m o h p s n := by
  induction p generalizing s n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b s n
  | ask x k ih =>
    rw [Law.Own]; split_ifs with e
    exacts [fun r => ih r s n, Law.spends_of_calls (u x s e) n.zero_le fun r m _ => ih ..]
end Vrf.Qrom.Normal.Trees
