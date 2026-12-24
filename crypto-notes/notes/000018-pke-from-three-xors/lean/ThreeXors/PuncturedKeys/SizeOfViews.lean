import ThreeXors.PuncturedKeys.Chain
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain

/-! # The views of the chain have small circuits

They are computed in polynomial time, like the scheme itself. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.Keys
open Pke.Path Unif

variable {α : Type} {e : α → Unif.Tree}

section Wrap
variable {C M T : α → Type} [∀ a, Coded (C a)] [∀ a, Bits (C a)] [∀ a, Coded (Idx (C a))] [∀ a, Bits (M a)]
  [∀ a, Coded (M a)] [∀ a, Coded (Idx (M a))] [∀ a, AddCommGroup (M a)] [∀ a, LinearBits (M a)] [∀ a, Fintype (T a)]
  [∀ a, Coded (T a)] (hC : PSpace e C) (hM : PSpace e M) (hT : Listed e T)
include hC hM hT

theorem ptime_wrap :
    PTime (ext e fun a => C a × Cca.Session (C a) (M a) (T a) × M a) fun p => Cca.wrap p.2.1 p.2.2.1 p.2.2.2 := by
  have := hC.read
  have := hM.read
  have := hM.pAdd
  unfold Cca.wrap
  ptime

theorem ptime_unwrap :
    PTime (ext e fun a => (F2 × Cca.Session (C a) (M a) (T a)) × (C a × M a) × (T a → F2)) fun p =>
      Cca.unwrap p.2.1 p.2.2 := by
  have := hC.read
  have := hM.read
  have := hM.pAdd
  unfold Cca.unwrap
  ptime

end Wrap

/-- A polynomial-time function of the secret key, a capsule and a session key stays so when an honest sender computes
the last two. -/
theorem ptime_of_honest_sender {Ω PK R C T K Y : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (PK a)] [∀ a, Coded (R a)]
    [∀ a, Coded (C a)] [∀ a, Coded (K a)] [∀ a, Coded (Y a)] {E : ∀ a, Cca.Kem (Ω a) (PK a) (R a) (C a) (T a) (K a)}
    {F : ∀ a, (Ω a × C a) × K a → Y a} (h : Cca.Kem.Computed e E)
    (hF : PTime (ext e fun a => (Ω a × C a) × K a) fun p => F p.1 p.2) :
    PTime (ext e fun a => Ω a × R a) fun p =>
      F p.1 ((p.2.1, (E p.1).capsule ((E p.1).key p.2.1) p.2.2), (E p.1).session ((E p.1).key p.2.1) p.2.2) := by
  obtain ⟨key, capsule, session, -⟩ := h
  ptime

variable {n r₀ b₀ r₁ b₁ : α → ℕ}
  {S : ∀ a, Parts (n a) (3 * n a) (n a + 1) (Session (n a)) (V (r₀ a)) (V (b₀ a)) (V (r₁ a)) (V (b₁ a))}

theorem ptime_encryptBoth (seed : PTime e n) :
    PTime (ext e fun a => Parts.View (n a) (3 * n a) (n a + 1) (Session (n a)) (V (b₀ a)) (V (b₁ a))) fun p =>
      encryptBoth p.2 := by
  have := ptime_wrap (e := e) (C := fun a => Capsule (n a)) (M := fun _ => F2) (T := fun a => Fin (n a)) (by ptime)
    (by ptime) (by ptime)
  unfold encryptBoth
  ptime

theorem ptime_idealView (h : Parts.Computed e S) :
    PTime (ext e fun a => (KeyCoins (n a) (V (r₀ a)) (V (r₁ a)) × Capsule (n a)) × Session (n a)) fun p =>
      idealView (S p.1) p.2 := by
  have seed := h.seed
  have key : PTime (ext e fun a => KeyCoins (n a) (V (r₀ a)) (V (r₁ a))) fun p => (S p.1).key p.2.1 p.2.2 := h.kem.key
  have := h.tree.leaving (d := fun a => (3 * n a + 1) * (n a + 1)) (by ptime) (by ptime)
  have := ptime_encryptBoth (b₀ := b₀) (b₁ := b₁) seed
  unfold idealView Parts.challenge
  ptime

theorem ptime_realView (h : Parts.Computed e S) :
    PTime (ext e fun a => KeyCoins (n a) (V (r₀ a)) (V (r₁ a)) × V (3 * n a + 1)) fun p => realView (S p.1) p.2 :=
  ptime_of_honest_sender (F := fun a => idealView (S a)) h.kem (ptime_idealView h)

/-- One polynomial bounds the circuits for the two views, for decryption with a punctured key, and for forming the two
ciphertexts. -/
theorem exists_size_of_views (h : Parts.Computed e S) (hr₀ : PTime e r₀) (hb₀ : PTime e b₀) (hr₁ : PTime e r₁)
    (hb₁ : PTime e b₁) :
    ∃ w, PBound e w ∧ ∀ a, Cca.HaveSize (realView (S a)) (idealView (S a)) (puncturedDecryption (S a)) (w a) ∧
      Cca.HasGates (encryptBoth (n := n a) (E₀ := V (b₀ a)) (E₁ := V (b₁ a))) (w a) := by
  have seed := h.seed
  -- Each of the maps runs in polynomial time, and so has circuits of polynomial size.
  obtain ⟨c₀, h₀, small⟩ := h.exists_small (by ptime) (by ptime) (by ptime) (by ptime)
  obtain ⟨c₁, h₁, real⟩ := (ptime_realView h).hasCirc (f := fun a => realView (S a)) (by ptime) (by ptime)
  obtain ⟨c₂, h₂, ideal⟩ := (ptime_idealView h).hasCirc (f := fun a => idealView (S a)) (by ptime) (by ptime)
  obtain ⟨c₃, h₃, encrypts⟩ :=
    (ptime_encryptBoth (b₀ := b₀) (b₁ := b₁) seed).hasCirc (f := fun _ => encryptBoth) (by ptime) (by ptime)
  obtain ⟨c₄, h₄, unwraps⟩ := (ptime_unwrap (e := e) (C := fun a => Capsule (n a)) (M := fun _ => F2)
    (T := fun a => Fin (n a)) (by ptime) (by ptime) (by ptime)).hasCirc
    (f := fun _ (p : _ × _) => Cca.unwrap p.1 p.2) (by ptime) (by ptime)
  -- The coins and the punctured key have polynomial length.
  have coins : PSpace e fun a => (KeyCoins (n a) (V (r₀ a)) (V (r₁ a)) × V (3 * n a + 1)) ×
    (KeyCoins (n a) (V (r₀ a)) (V (r₁ a)) × Capsule (n a)) × Session (n a) := by ptime
  have keys : PSpace e fun a => PuncturedKey (n a) := by ptime
  obtain ⟨c₅, h₅, lengths⟩ := ((PTime.len coins.idx).addNat (PTime.len keys.idx)).pbound.exists_ptime
  refine ⟨fun a => c₀ a + c₁ a + c₂ a + c₃ a + c₄ a + c₅ a + 1,
    (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅.pbound).add (.const 1), fun a => ?_⟩
  -- To decrypt, decapsulate with the punctured key and then unwrap.
  have decrypts := (unwraps a).comp (((small a).oracle.comp_proj
    (f := fun p : PuncturedKey (n a) × Ciphertext (n a) => (p.1, p.2.1.1)) (by fun_prop)).prodMk
      (IsProj.id.snd.hasCirc (s := 0)))
  beta_reduce
  exact ⟨⟨(lengths a).trans_lt (by omega), ((real a).mono (by omega)).hasGates, ((ideal a).mono (by omega)).hasGates,
    (decrypts.mono (by omega)).hasGates⟩, ((encrypts a).mono (by omega)).hasGates⟩

end Pke.Keys
