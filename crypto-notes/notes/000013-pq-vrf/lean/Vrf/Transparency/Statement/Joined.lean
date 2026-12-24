import Vrf.Transparency.Statement.Pieces
import Vrf.Nizk.Statement.Sum
/-! # One proof system from several shapes of statement

Each shape has oracles of its own for all its hashes, where ref.py tells shapes apart only from the first challenge on. A statement
of no listed shape gets no proof, and nothing is accepted for it. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Vole Transparency.Lists

/-- A system for the statements `claim t`. `turn` puts the two keys in the order of the circuit. -/
structure Piece {S W : Type} (rel : S → W → Prop) : Type 1 where
  (St Z P : Type) (V : Z → Type) (law : (z : Z) → PMF (V z)) (r : St → W → Prop) (Γ : System r V P W)
  (claim : St → S) (turn : St → W ≃ W)
  iff : ∀ t w, r t (turn t w) ↔ rel (claim t) w
variable {S W I : Type} {rel : S → W → Prop}
def Piece.idle (rel : S → W → Prop) : Piece rel where
  St := S
  Z := Empty
  P := Empty
  V _ := Unit
  law := nofun
  r := rel
  Γ := { prove _ _ := pure none, verify _ := nofun, once := False, σ := Unit, start := (), set _ _ := none
         simulate _ u := pure (none, u), secret := id, guess _ _ := [], extract _ _ _ := none }
  claim := id
  turn _ := .refl _
  iff _ _ := .rfl
variable (A : I → Piece rel)
def orIdle : Option I → Piece rel | some i => A i | none => .idle rel
/-- The part that serves a statement. -/
def place (s : S) : Σ o, (orIdle A o).St :=
  if h : ∃ x : Σ i, (A i).St, (A x.1).claim x.2 = s then ⟨some h.choose.1, h.choose.2⟩ else ⟨none, s⟩
theorem claim_place (s : S) : (orIdle A (place A s).1).claim (place A s).2 = s := by
  by_cases h : ∃ x : Σ i, (A i).St, (A x.1).claim x.2 = s
  · rw [place, dif_pos h]; exact h.choose_spec
  · rw [place, dif_neg h]; rfl
def turnAt (s : S) : W ≃ W := (orIdle A (place A s).1).turn (place A s).2
def toParts : Hom rel fun (s : Σ o, (orIdle A o).St) (w : Σ _ : Option I, W) => ∃ w' ∈ pick s.1 w, (orIdle A s.1).r s.2 w' where
  f := place A
  back x := some ((orIdle A x.1).claim x.2)
  wit s w := ⟨(place A s).1, turnAt A s w⟩
  fro s w := (turnAt A s).symm w.2
  back_f s := congrArg some (claim_place A s)
  rel_wit s w h := ⟨_, dif_pos rfl, (Piece.iff ..).2 (by rwa [claim_place])⟩
  rel_fro s w := fun ⟨w', e, h⟩ => by
    obtain ⟨o, v⟩ := w
    obtain rfl : o = (place A s).1 := by_contra fun n => by simp [pick, n] at e
    obtain rfl : v = w' := by simpa [pick] using e
    have := ((orIdle A _).iff (place A s).2 _).1 ((congrArg _ ((turnAt A s).apply_symm_apply v)).mpr h)
    rwa [claim_place] at this
def joined := (System.pi fun o => (orIdle A o).Γ).comap (toParts A) id fun s k => (turnAt A s).symm k.2
def joinedLaw (z : Σ o, (orIdle A o).Z) : PMF (All (fun o => (orIdle A o).V) z) := (orIdle A z.1).law z.2
/-- The properties of the parts pass to the whole, and the errors add up. -/
def Joins : Prop := ∀ (S W I : Type) [Fintype I] (rel : S → W → Prop) (A : I → Piece rel),
  ((∀ i, ¬ (A i).Γ.once) → ¬ (joined A).once) ∧
  ∀ t np nv ns, (∀ i, (A i).Γ.Lawful t np nv ns) → (joined A).Lawful t np nv ns ∧
    (∀ ε : I → ℕ → ℕ → ℝ, (∀ i, (A i).Γ.secret = id ∧ (A i).Γ.Hides (A i).law (ε i)) →
      (joined A).Hides (joinedLaw A) fun q n => ∑ i, ε i q n) ∧
    ∀ ε : I → ℕ → ℕ → ℕ → ℝ, (∀ i, (A i).Γ.Extracts (A i).law (ε i)) → ∀ (G α : Type) (RG : G → Type) (E : Env G RG) q n m
      (X : Trier RG _ S W _ W α), X.Fits q n m → X.Quiet → (joined A).simExt (rom E (joinedLaw A)) X ≤ ∑ i, ε i q n m

/-- On statements of the listed shapes the whole is complete. -/
def JoinsComplete : Prop := ∀ (S W I : Type) [Fintype I] (rel : S → W → Prop) (A : I → Piece rel) (ε : I → ℕ → ℝ),
  (∀ i, Nonempty (A i).St ∧ (A i).Γ.Complete (A i).law (ε i)) → ∀ (G : Type) (RG : G → Type) (E : Env G RG) q (B : World RG _ (S × W)),
  Law.Calls Sum.isRight B q → Leaves (fun x => ∃ i t, (A i).claim t = x.1) B →
  Nonempty (S × W) → (joined A).incomplete (rom E (joinedLaw A)) B ≤ ∑ i, ε i q

/-- The wrapper on a relation that the list proof serves, as a part. -/
def Lists.Use.part {F : Whole} {T R J Wi : Type} [Fintype T] [Fintype Wi] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J Wi z}
    (U : L.Use W) (claim : L.St → S) (turn : L.St → W ≃ W) (iff : ∀ t w, U.rel t (turn t w) ↔ rel (claim t) w) : Piece rel :=
  ⟨_, _, _, _, Pt.law, U.rel, U.system, claim, turn, iff⟩
end Vrf.Transparency
