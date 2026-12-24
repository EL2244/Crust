import Vrf.Symmetric.Rows.Statement.Games
import Vrf.Symmetric.Proof.Rename
import Vrf.Symmetric.Proof.Counts
/-! # The listing game, read through other oracles -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vrf.Core.Proof
open Common hiding beside right
variable {Q Q' M O α : Type} {A : Q → Type} {A' : Q' → Type} {RM : M → Type} (f : (x : Q) → Prog Q' A' (A x))

def lifted : (c : Q ⊕ M) → Prog (Q' ⊕ M) (Two A' RM) (Two A RM c) | .inl c => left (f c) | .inr m => Core.right (call m)
@[reducible] def carry (C : Keyed Q A O) (kg : Prog Q' A' (C.PK × C.Key)) (v : C.PK → C.Key → C.In → Prog Q' A' C.Val) : Keyed Q' A' O :=
  ⟨C.PK, C.Key, C.In, C.Val, kg, v, C.offset⟩
theorem early_carry (C : Keyed Q A O) (kg : Prog Q' A' _) (v l) : (carry C kg v).Early l = C.Early l := by
  have a (l) : System.acts (S := (carry C kg v).values.guessing) l = System.acts (S := C.values.guessing) l :=
    congrArg (List.filterMap · l) (funext fun ⟨c, _⟩ => by rcases c with _ | (_ | _) | _ <;> rfl)
  simp only [Keyed.Early, System.Fresh, System.Opened, a]
theorem run_via (C : Keyed Q A O) {kg v} (h₁ : C.keygen.via f = kg) (h₂ : ∀ pk k x, (C.value pk k x).via f = v pk k x) (B) :
    ((C.values.guessing.game C.lists).run B ()).via f =
      ((carry C kg v).values.guessing.game (carry C kg v).lists).run (fun pk => (B pk).via (lifted f)) () := by
  simp only [Quantum.Code.run, System.game, via_bind, via_map, h₁, via_serve, serve_via, Keyed.lists, via_pure, early_carry]
  congr 1; funext y; congr 2; funext c s
  rcases c with c | e | (a | g) | p
  · simp only [System.host, lifted, via_map, via_call, left, serve_via, serve_call, serve_still, via_self]
  · simp only [System.host, lifted, via_map, Core.right, via_call, serve_call, h₂]
  · exact a.elim
  · rfl
  · exact p.elim
theorem listing_via {E : Env Q A} {E' : Env Q' A'} (u : Via E E' f) (C : Keyed Q A O) {kg v} (h₁ : C.keygen.via f = kg)
    (h₂ : ∀ pk k x, (C.value pk k x).via f = v pk k x) (B) :
    C.listing E B = (carry C kg v).listing E' fun pk => (B pk).via (lifted f) := (u.pr _).trans (congrArg _ (run_via f C h₁ h₂ B))
theorem calls_lifted {o : Q ⊕ M → Bool} {o' : Q' ⊕ M → Bool} (h : ∀ c, Law.Calls (o' ∘ .inl) (f c) (o (.inl c)).toNat)
    (h' : ∀ m, (o' (.inr m)).toNat ≤ (o (.inr m)).toNat) {p : Prog _ (Two A RM) α} {n} (c : Law.Calls o p n) :
    Law.Calls o' (p.via (lifted f)) n :=
  Nizk.calls_via_one (fun | .inl x => Symmetric.calls_left (h x) | .inr m => Hop.calls_call _ (h' m)) c
/-- A primitive, computed. -/
def filled {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : (c : Q ⊕ Z) → Prog Q A (Two A V c) | .inl c => call c | .inr z => pure (g z)
theorem via_filled {Z : Type} {V : Z → Type} (E : Env Q A) (g : (z : Z) → V z) : Via (beside E (.fixed g)) E (filled g) :=
  (Via.swap.trans (Via.fill g)).congr fun | .inl _ | .inr _ => via_call ..
theorem left_filled {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Q A α) : (left p).via (filled g) = p := by
  simp only [left, via_via, via_call, filled, via_self]
theorem computed_eq {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog ((Q ⊕ Z) ⊕ M) (Two (Two A V) RM) α) :
    p.via (lifted (filled g)) = computed g p := congrArg (Prog.via · p) (funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl)
end Vrf.Symmetric.Rows
