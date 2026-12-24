import ApproximateObfuscation.Construction
import ApproximateObfuscation.Background.Attackers

/-! # The construction runs in polynomial time -/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

variable {α β : Type} {e : α → Tree} {e' : β → Tree} {n : α → ℕ}

/-- Given the code `e a`, all that the services use of `s a` can be computed in polynomial time. -/
structure Secrets.Computed (e : α → Tree) {n : α → ℕ} (s : ∀ a, Secrets (n a)) : Prop where
  length : PTime e n
  H : PTime (ext e fun a => Str (n a)) fun p => (s p.1).H p.2
  π₁ : PTime (ext e fun a => Str (n a)) fun p => (s p.1).π₁ p.2
  π₂ : PTime (ext e fun a => Str (n a)) fun p => (s p.1).π₂ p.2
  π₃ : PTime (ext e fun a => Str (n a)) fun p => (s p.1).π₃ p.2
  π₄ : PTime (ext e fun a => Str (n a)) fun p => (s p.1).π₄ p.2
  π₅ : PTime (ext e fun a => Str (n a)) fun p => (s p.1).π₅ p.2
  π₁_symm : PTime (ext e fun a => Str (n a)) fun p => (s p.1).π₁.symm p.2
  π₂_symm : PTime (ext e fun a => Str (n a)) fun p => (s p.1).π₂.symm p.2
  M : PTime e fun a => (s a).M

@[ptime] theorem listed_digits (hn : PTime e n) : Listed e fun a => Idx (Fin (n a)) := (pspace_fin hn).idx

@[ptime] theorem ptime_bitAt {x : ∀ a, Str (n a)} {p : ∀ a, Position (n a)} (hn : PTime e n) (hx : PTime e x)
    (hp : PTime e p) : PTime e fun a => bitAt (x a) (p a) := by
  obtain ⟨positions, read, -⟩ := pspace_fin hn
  have all : Listed e fun a => Position (n a) :=
    .tables positions ((pbound_two_pow_clog hn).of_le fun a => by simp [card_idx])
  exact .app _ _ (.extend (c := fun _ => bits) (by unfold bits; ptime) (fun _ => Faithful.inj) hx (by ptime)) hp

@[ptime] theorem ptime_maj {b : α → Fin 3 → F2} (hb : PTime e b) : PTime e fun a => maj (b a) := by
  unfold maj
  ptime

@[ptime] theorem ptime_hash {M : ∀ a, HashMatrix (n a)} {v : ∀ a, Instruction (n a) × Str (n a)} (hn : PTime e n)
    (hM : PTime e M) (hv : PTime e v) : PTime e fun a => (M a).hash (v a) := by
  obtain ⟨positions, read, -⟩ : PSpace e fun a => Instruction (n a) := by ptime
  have hq : PTime e fun a => bits (v a).1 := .bits read positions hv.fst
  unfold HashMatrix.hash
  ptime

namespace Secrets.Computed

variable {s : ∀ a, Secrets (n a)} {K : α → Type} [∀ a, Coded (K a)] [∀ a, AddCommGroup (K a)]

theorem pull (h : Computed e s) (φ : β → α) (hφ : PTree e' fun b => e (φ b)) : Computed e' fun b => s (φ b) :=
  have along := hφ.ext_map fun a => Str (n a)
  ⟨h.length.pull φ hφ, h.H.pull _ along, h.π₁.pull _ along, h.π₂.pull _ along, h.π₃.pull _ along, h.π₄.pull _ along,
    h.π₅.pull _ along, h.π₁_symm.pull _ along, h.π₂_symm.pull _ along, h.M.pull φ hφ⟩

@[ptime] theorem val {q : ∀ a, Instruction (n a)} (h : Computed e s) (hq : PTime e q) : PTime e fun a => (s a).val (q a) := by
  obtain ⟨hn, H, -, -, -, π₄, -, -, -, -⟩ := h
  unfold Secrets.val Secrets.decrypt
  ptime

@[ptime] theorem matching {p : ∀ a, Point (n a)} (h : Computed e s) (hp : PTime e p) :
    PTime e fun a => (s a).matching (p a) := by
  obtain ⟨hn, H, -, -, -, π₄, π₅, -, -, -⟩ := h
  unfold Secrets.matching
  ptime

/-- The function that offers the services is efficient, if `Mask` and `Key` are. -/
@[ptime] theorem answer {mask key : ∀ a, Point (n a) → K a} {x : ∀ a, Query (n a)} (h : Computed e s)
    (zero : PTime e fun a => (0 : K a)) (hmask : PTime e fun a => mask a (x a).2.2.2)
    (hkey : PTime e fun a => key a (x a).2.2.2) (hx : PTime e x) :
    PTime e fun a => ((s a).services (mask a) (key a)).answer (x a) := by
  have ⟨hn, H, π₁, π₂, π₃, _, π₅, π₁_symm, π₂_symm, M⟩ := h
  simp only [Services.answer, Secrets.services]
  ptime

theorem partner {x : ∀ a, Query (n a)} (h : Computed e s) (hx : PTime e x) : PTime e fun a => (s a).partner (x a) := by
  unfold Secrets.partner
  ptime

/-- Given the key, an error can be recognized in polynomial time. -/
theorem errs {k : ∀ a, K a} {x : ∀ a, Query (n a)} {y y' : ∀ a, Answer (n a) (K a)} (h : Computed e s) (hK : PAdd e K)
    (hk : PTime e k) (hx : PTime e x) (hy : PTime e y) (hy' : PTime e y') :
    PDec e fun a => (s a).Errs (k a) (x a) (y a) (y' a) := by
  unfold Secrets.Errs
  ptime

end Secrets.Computed

end ApproximateObfuscation
