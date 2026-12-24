import Shared.Complexity.Definitions.Netlist
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.Indist

/-!
# Sealing one message

A one-time key masks a message and signs the result bit by bit, in the manner of Lamport. The verifier for that key holds
the mask, and the images of the signature's pieces under a generator `G`. Given one sealed message, the verifier looks
like a fake one that accepts nothing else.
-/

noncomputable section
namespace PathHiding.FunctionalEncryption.OneTime
open Complexity Cryptography

/-- A mask, and a piece of signature for each position and each bit. -/
abbrev Key (τ : ℕ) : Type := Str τ × (Fin τ → F2 → Str τ)

abbrev Verifier (τ : ℕ) : Type := Str τ × (Fin τ → F2 → Str τ × Str τ)

/-- A masked message and its signature. -/
abbrev Sealed (τ : ℕ) : Type := Str τ × (Fin τ → Str τ)

variable {τ S : ℕ} {ε : ℝ} (G : Str τ → Str τ × Str τ)

def verifier (u : Key τ) : Verifier τ := (u.1, fun i b => G (u.2 i b))

def sealed (u : Key τ) (x : Str τ) : Sealed τ := (u.1 + x, fun i => u.2 i (u.1 i + x i))

/-- Checks the signature, removes the mask and applies `f`. -/
def evaluate (f : Gates (Fin τ) Unit τ) (v : Verifier τ) (c : Sealed τ) : F2 :=
  if ∀ i, G (c.2 i) = v.2 i (c.1 i) then f.run (c.1 + v.1) () else 0

theorem evaluate_sealed (f : Gates (Fin τ) Unit τ) (u : Key τ) (x : Str τ) :
    evaluate G f (verifier G u) (sealed u x) = f.run x () :=
  (ite_eq_left fun _ => rfl).trans (congrArg (f.run · ()) (LinearBits.add_add_cancel_middle u.1 x))

/-- The coins of a fake verifier: a string in place of each unused image, and the sealed message. -/
abbrev FakeCoins (τ : ℕ) : Type := (Fin τ → Str τ × Str τ) × Sealed τ

/-- A verifier that opens the sealed message `p.2` to `x`. -/
def fake (p : FakeCoins τ) (x : Str τ) : Verifier τ := (p.2.1 + x, fun i b => if b = p.2.1 i then G (p.2.2 i) else p.1 i)

/-- One of the strings happens to be an image, so the fake verifier accepts a second masked message. -/
def Forgeable (p : FakeCoins τ) : Prop := ∃ i σ, p.1 i = G σ

theorem pr_forgeable : (unif (FakeCoins τ)).pr (Forgeable G) ≤ τ * (1 / 2 ^ τ) := by
  refine (pr_unif_fst fun z : Fin τ → Str τ × Str τ => ∃ i σ, z i = G σ).trans_le ?_
  rw [unif_pi]
  exact (Law.pr_exists_le_card_mul_const _ fun i => Law.pr_exists_le_card_mul_const _ fun σ =>
    ((Law.pr_pi_apply (fun _ : Fin τ => unif (Str τ × Str τ)) i (· = G σ)).trans (pr_unif_eq _)).le).trans (by simp)

variable {G}

/-- Otherwise what it computes depends on `x` only through `f x`. -/
theorem evaluate_fake {p : FakeCoins τ} (h : ¬Forgeable G p) {f : Gates (Fin τ) Unit τ} {x x' : Str τ}
    (same : f.run x = f.run x') (c : Sealed τ) : evaluate G f (fake G p x) c = evaluate G f (fake G p x') c := by
  by_cases accepted : ∀ i, G (c.2 i) = if c.1 i = p.2.1 i then G (p.2.2 i) else p.1 i
  · have masked : c.1 = p.2.1 := funext fun i => by_contra fun ne => h ⟨i, c.2 i, ((accepted i).trans (ite_eq_right ne)).symm⟩
    have value (y : Str τ) : evaluate G f (fake G p y) c = f.run y () :=
      (ite_eq_left accepted).trans (by rw [masked]; exact congrArg (f.run · ()) (LinearBits.add_add_cancel_left p.2.1 y))
    rw [value, value, same]
  · exact (ite_eq_right accepted).trans (ite_eq_right accepted).symm

theorem indist_fake (h : Pseudorandom (law G) S ε) (x : Str τ) :
    (law fun u => (verifier G u, sealed u x)) ≈[S, τ * ε] law fun p => (fake G p x, p.2) := by
  -- A key amounts to its unused pieces and the sealed message.
  let key (p : (Fin τ → Str τ) × Sealed τ) : Key τ := (p.2.1 + x, fun i b => if b = p.2.1 i then p.2.2 i else p.1 i)
  have seals (p) : sealed (key p) x = p.2 :=
    Prod.ext (LinearBits.add_add_cancel_right _ _) (funext fun i => ite_eq_left (LinearBits.add_add_cancel_right _ (x i)))
  have uniform : law key = unif _ := law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun u => (fun i => u.2 i ((sealed u x).1 i + 1), sealed u x),
      fun p => by
        simp only [seals]
        exact Prod.ext (funext fun i => ite_eq_right (succ_ne_self _)) rfl,
      fun u => Prod.ext (LinearBits.add_add_cancel_right _ _) <| funext fun i => funext fun b => by
        by_cases used : b = u.1 i + x i
        · exact (ite_eq_left used).trans (congrArg (u.2 i) used.symm)
        · exact (ite_eq_right used).trans (congrArg (u.2 i) (F2.add_one_eq_of_ne used))⟩
  have verifies (p) : verifier G (key p) = fake G (fun i => G (p.1 i), p.2) x := by simp only [verifier, key, fake, apply_ite G]
  have images : (law fun (σ : Fin τ → Str τ) i => G (σ i)) ≈[S, τ * ε] unif _ := by
    rw [law_pi_eq_pi fun _ : Fin τ => G, unif_fun]
    simpa using Indist.iid h (Fin τ)
  rw [← law_comp uniform]
  simp only [seals, verifies]
  exact Indist.law_prod' fun c => images.map_proj (f := fun z => (fake G (z, c) x, c)) <|
    ((IsProj.const (c.1 + x)).prodMk
      (.pi fun i => .pi fun b => .ite (b = c.1 i) (.const (G (c.2 i))) (.apply i))).prodMk (.const c)

end PathHiding.FunctionalEncryption.OneTime
