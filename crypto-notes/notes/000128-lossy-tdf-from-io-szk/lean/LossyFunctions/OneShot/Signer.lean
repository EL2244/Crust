import LossyFunctions.OneShot.Signing
import LossyFunctions.Hybrids.Instances
import Shared.Cryptography.Efficient

/-!
# The honest algorithms

If the three programs can be evaluated in polynomial time, given the reference string, then the two quantum circuits can
be written down in polynomial time.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix Shared.Quantum

section
variable {α : Type} {e : α → Tree} {a b s t src base : α → ℕ}

@[ptime] theorem ptime_addProduct {c : α → F2} (hc : PTime e c) (ha : PTime e a) (hb : PTime e b) (ht : PTime e t) :
    PTime e fun x => addProduct (c x) (a x) (b x) (t x) := by
  unfold addProduct
  ptime

@[ptime] theorem ptime_wirePlace {v : ∀ x, Fin (a x) ⊕ F2 ⊕ Fin (s x)} (hsrc : PTime e src) (hbase : PTime e base)
    (hv : PTime e v) : PTime e fun x => wirePlace (src x) (base x) (v x) := by
  unfold wirePlace
  ptime

@[ptime] theorem ptime_compute {C : ∀ x, Gates (Fin (a x)) (Fin (b x)) (s x)} (hsrc : PTime e src)
    (hbase : PTime e base) (hs : PTime e s) (hC : PTime e C) : PTime e fun x => compute (src x) (base x) (C x) := by
  unfold compute gateCode source
  ptime

end

/-- The honest algorithms, if `read` gives the table of a reference string. -/
theorem exists_signer {p N : ℕ → ℕ} (hN : PTime enc N) (read : ∀ n, Str (p n) → Table (N n) (n + (n + 1)))
    (hread : Efficient fun n => uncurry (read n)) :
    ∃ (qubits : ∀ n, Str (p n) → ℕ) (generate : ∀ n, Str (p n) → QuantumCode)
      (sign : ∀ n, Str (p n) × Str 1 → QuantumCode), Efficient qubits ∧ Efficient generate ∧ Efficient sign ∧
      ∀ n > 0, ∀ r message, WellFormed (read n r) →
        ∑ key : Str (N n), outcomeProb (act (qubits n r) (sign n (r, message)) *ᵥ proj (firstBits (N n) · = key) *ᵥ
          act (qubits n r) (generate n r) *ᵥ zeros) (fun z => Verifies (read n r) key message (firstBits _ z)) = 1 := by
  have length : PTime enc fun x : Σ n, Str (p n) => N x.1 := by ptime [called hN]
  obtain ⟨P, hP, runP⟩ := PTime.exists_netlist (e := enc) (f := fun x : Σ n, Str (p n) => forward (read x.1 x.2))
    (by unfold forward; ptime [hread.call₂])
  obtain ⟨Q, hQ, runQ⟩ := PTime.exists_netlist (e := enc) (f := fun x : Σ n, Str (p n) => backward (read x.1 x.2))
    (by unfold backward Fin.tail; ptime [hread.call₂])
  obtain ⟨D, hD, runD⟩ := PTime.exists_netlist (e := enc)
    (f := fun (x : Σ n, Str (p n)) s (_ : Fin 1) => dual (read x.1 x.2) s) (by unfold dual; ptime [hread.call₂])
  have turns : Efficient fun n r => turnCode (N n) _ (D ⟨n, r⟩) := by unfold turnCode hadamards phaseIf; efficient
  exact ⟨fun n r => N n + (n + (n + 1)) + (n + (n + 1)) + 2 + (P ⟨n, r⟩).1 + (Q ⟨n, r⟩).1 + (D ⟨n, r⟩).1,
    fun n r => generateCode (N n) _ (P ⟨n, r⟩) (Q ⟨n, r⟩), fun n x => signCode (N n) _ (D ⟨n, x.1⟩) x.2,
    by efficient, by unfold generateCode hadamards addOutput; efficient,
    by unfold signCode phaseAt; efficient [turns.call],
    fun n pos r message ht =>
      sum_outcomeProb_verifies pos ht (runP ⟨n, r⟩) (runQ ⟨n, r⟩) (fun s => by rw [runD ⟨n, r⟩]) le_rfl⟩

/-- A reference string that always holds the three programs, and from which no attacker forges, gives a one-shot
signature for one bit. -/
theorem exists_of_reference {M : QuantumModel} {p N : ℕ → ℕ} (hN : PTime enc N) (setup : ∀ n, Law (Str (p n)))
    (read : ∀ n, Str (p n) → Table (N n) (n + (n + 1))) (hsetup : Samplable setup)
    (hread : Efficient fun n => uncurry (read n))
    (holds : ∀ n, ∀ r ∈ (setup n).support, WellFormed (read n r))
    (secure : Polynomially fun n S ε => ∀ A : Str (p n) → Law (Forgery (N n) n), M.Runs A S →
      ((setup n).ex fun r => (A r).pr (Forgery.Valid (read n r))) ≤ ε) :
    ∃ E : ℕ → OneShotScheme 1, IsOneShotSignature E M := by
  classical
  obtain ⟨qubits, generate, sign, hqubits, hgenerate, hsign, correct⟩ := exists_signer hN read hread
  obtain ⟨verify, hverify, verifies⟩ : ∃ verify : ∀ n, Str (p n) × Str (N n) × Str 1 × Named (N n) n → Bool,
      Efficient verify ∧ ∀ n x, verify n x = true ↔ Verifies (read n x.1) x.2.1 x.2.2.1 x.2.2.2 :=
    ⟨fun n x => Verifies (read n x.1) x.2.1 x.2.2.1 x.2.2.2,
      by unfold Verifies Says forward backward Fin.tail; efficient [hread.call₂], by simp⟩
  refine ⟨fun n => ⟨_, _, _, setup n, qubits n, generate n, sign n, verify n⟩, by dsimp only; efficient, hsetup,
    hqubits, hgenerate, hsign, hverify, fun n pos r mem message => ?_, fun c => (secure c).mono fun n h A runs => ?_⟩
  · simp only [OneShotScheme.acceptance, verifies]
    exact correct n pos r message (holds n r mem)
  · exact (Law.ex_mono _ fun r => Law.pr_mono _ fun f h =>
      ⟨h.1, (verifies _ _).1 h.2.1, (verifies _ _).1 h.2.2⟩).trans (h A runs)

end LossyFunctions.OneShot
