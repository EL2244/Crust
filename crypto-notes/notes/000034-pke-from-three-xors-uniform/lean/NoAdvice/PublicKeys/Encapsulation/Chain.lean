import NoAdvice.PublicKeys.Encapsulation.HiddenBranch
import NoAdvice.PublicKeys.Encapsulation.Puncturable

/-! # The chain of programs is a puncturable key encapsulation

The receiver evaluates the last secret key at the capsule. That key is the root of a tree, so it can be punctured. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst
namespace NoAdvice.Encapsulation
open Fast Pke Pke.Path Unif
reuse Pke.Path in ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain :
  Generators.Computed.prf Parts.Computed.cutPrf

/-- The chain of programs. A punctured key consists of the capsule and the keys beside the path to it. -/
def ofParts {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] (S : Parts n ρ s Ks R₀ E₀ R₁ E₁) :
    Puncturable (KeyChain n ρ × Rest n ρ s Ks R₀ R₁) (Path.Key ρ E₀ E₁) (V (ρ + 1)) (Path.Blocks (ρ + 1) s)
      (Path.Blocks (ρ + 1) s × (Fin ((ρ + 1) * s) → V n)) Ks where
  key := S.kem.key
  encap p := ((S.walk p.1 p.2).1, (S.walk p.1 p.2).2.2)
  decap p := (S.prf (p.1.1 (Fin.last _)) p.2).1.2
  puncture p := (p.2, S.tree.leaving (p.1.1 (Fin.last _)) (flat p.2))
  decapOff p := (S.cutPrf (Path.cut (flat p.1.1) p.1.2 0) p.2).1.2
  off _ _ _ ne := by rw [Parts.cutPrf_cut_leaving _ 0 ne]

variable {α : Type} {e : α → Unif.Tree} {n ρ s : α → ℕ} {Ks R₀ E₀ R₁ E₁ : α → Type}
  [∀ a, Bits (Ks a)] [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))]
  [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)] [∀ a, Finite (Ks a)]
  [∀ a, Coded (R₀ a)] [∀ a, Finite (R₀ a)] [∀ a, Nonempty (R₀ a)] [∀ a, Coded (E₀ a)]
  [∀ a, Coded (R₁ a)] [∀ a, Finite (R₁ a)] [∀ a, Nonempty (R₁ a)] [∀ a, Coded (E₁ a)]
  {S : ∀ a, Parts (n a) (ρ a) (s a) (Ks a) (R₀ a) (E₀ a) (R₁ a) (E₁ a)}

omit [∀ a, Finite (Ks a)] [∀ a, Finite (R₀ a)] [∀ a, Nonempty (R₀ a)] [∀ a, Finite (R₁ a)] [∀ a, Nonempty (R₁ a)] in
theorem runs_ofParts (h : Parts.Computed e S) : Puncturable.Runs e fun a => ofParts (S a) := by
  have := h.seed
  have := h.rounds
  have := h.width
  have := h.session.pAdd
  have := h.walk
  have := h.tree.leaving (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)
  have := Generators.Computed.prf h.toComputed
  have := Parts.Computed.cutPrf h
  refine ⟨h.kem.key, ?_, ?_, ?_, ?_⟩ <;> unfold ofParts <;> ptime

/-- The chain is correct, and its session key looks uniform to algorithms. -/
theorem SecureParts.works [HasInput α] (h : SecureParts e S) : Puncturable.Works e fun a => ofParts (S a) where
  correct := h.seed.mono fun a => by
    refine le_trans (Law.pr_mono _ ?_) ((Parts.kem_correct (h.correct a)).trans_eq (by simp))
    exact fun ω ⟨r, wrong⟩ => ⟨r, fun right => wrong (Prod.ext_iff.1 right).2⟩
  secure := by
    have := coins_of_space h.computed.session
    -- Both sides look like the view with a uniform capsule and a uniform session key.
    have kept := h.real_ideal.map fun _ v => ((v.1, v.2.1, v.2.1, v.2.2.1), v.2.2.2)
    have redrawn := h.real_ideal.random_map fun a v (k : Ks a) => ((v.1, v.2.1, v.2.1, v.2.2.1), k)
    refine kept.trans (redrawn.symm.congr (fun a => ?_) fun _ => law_prod _)
    rw [idealView, law_map, law_prod, law_prod (Ω := Ks a), Law.bind_bind]
    exact Law.bind_congr _ fun _ => (Law.bind_const (unif (Ks a)) _).symm

end NoAdvice.Encapsulation
