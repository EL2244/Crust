import LatticeGap.Sampling.Basic
import LatticeGap.Definitions.Scheme
import Shared.Complexity.Classes.RecognizedNumbers
/-!
# Taking the chosen modulus on trust

The machine that chooses the modulus may err, and then hands on a number that is not prime. An algorithm that was
written for primes is made safe against this by giving it a clock.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography

instance {n : ℕ} : Coded (Modulus n) :=
  .comap (fun q => Binary.mk q.val) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- Residues modulo the chosen prime are written in binary. -/
instance (priority := high) {n : ℕ} (q : Modulus n) : Coded (ZMod q.val) := Binary.code _

variable {α γ : Type} {e : α → Tree} {Y : α → Type} [∀ a, Coded (Y a)] {n : α → ℕ}

/-- With a clock, a machine takes polynomial time on all inputs, and not only on those that it was meant for. -/
private theorem exists_clocked {g : α → Tree} (h : PTree e g) :
    ∃ G : Tree → Tree, PolyTime G ∧ ∀ a, G (e a) = g a := by
  have input : PTime (fun a => enc (encode (e a))) e := .of_encode PTree.self
  have output : PTime (fun a => enc (encode (e a))) g := h.pull id input
  obtain ⟨M, c, runs⟩ := PTime.exists_machine output.encode
  refine ⟨fun t => (ofPrefix Tree ((M.result (encode t) (((encode t).length + 2) ^ c)).getD [])).getD t, by polytime,
    fun a => ?_⟩
  simp [TuringMachine.result_eq_some.2 (runs a)]

/-- A function that is computed on the inputs `φ c` extends to all inputs. -/
private theorem exists_ptime_extension (φ : γ → α) {f : ∀ c, Y (φ c)} {junk : ∀ a, Y a}
    (hf : PTime (fun c => e (φ c)) f) (hY : Recognized e Y) (hjunk : PTime e junk) :
    ∃ F : ∀ a, Y a, PTime e F ∧ f = fun c => F (φ c) := by
  obtain ⟨G, hG, eq⟩ := exists_clocked hf
  have run : PTime e fun a => G (e a) := hG.ptime.pull e PTree.self
  exact ⟨fun a => (ofCode (Y a) (G (e a))).getD (junk a), by polytime, funext fun c => by simp [eq c]⟩

/-- The same for a sampler. -/
private theorem exists_psample_extension (φ : γ → α) {μ : ∀ c, Law (Y (φ c))} {junk : ∀ a, Y a}
    (hμ : PSample (fun c => e (φ c)) μ) (hY : Recognized e Y) (hjunk : PTime e junk) :
    ∃ ν : ∀ a, Law (Y a), PSample e ν ∧ ∀ c, μ c = ν (φ c) := by
  obtain ⟨r, g, hr, hg, eq⟩ := hμ
  obtain ⟨R, hR, rfl⟩ := exists_ptime_extension (e := e) (Y := fun _ => ℕ) φ hr .nat (.const 0)
  obtain ⟨G, hG, same⟩ := exists_ptime_extension (e := ext e fun a => Str (R a)) (Y := fun p => Y p.1)
    (fun p : Σ c, Str (R (φ c)) => ⟨φ p.1, p.2⟩) (f := fun p => g p.1 p.2) hg (hY.pull _ ptree_ext) hjunk.weaken
  exact ⟨fun a => law fun coins => G ⟨a, coins⟩, ⟨R, fun a coins => G ⟨a, coins⟩, hR, hG, fun _ => rfl⟩,
    fun c => (eq c).trans (law_congr fun coins => congrFun same ⟨c, coins⟩)⟩

/-- An algorithm may take for granted that the modulus is a prime in the right range. If the machine that chooses it
errs, which is rare, the algorithm is stopped at its time limit, and `junk` is returned unless it has a result. -/
theorem papprox_bind_modulus (P : PrimeChoice) {f : ∀ a, Modulus (n a) → Law (Y a)} {junk : ∀ a, Y a} (hn : PTime e n)
    (hY : Recognized e Y) (hjunk : PTime e junk) (hf : PApprox (ext e fun a => Modulus (n a)) fun p => f p.1 p.2) :
    PApprox e fun a => (P.law (n a)).bind (f a) := by
  obtain ⟨ρ, hρ, close⟩ := hf
  obtain ⟨σ, hσ, same⟩ := exists_psample_extension (e := ext (ext e fun _ => Binary ℕ) fun _ => ℕ)
    (Y := fun p => Y p.1.1) (fun p : Σ _ : Σ a, Modulus (n a), ℕ => ⟨⟨p.1.1, ⟨p.1.2.val⟩⟩, p.2⟩) (μ := ρ) hρ
    ((hY.pull _ ptree_ext).pull _ ptree_ext) hjunk.weaken.weaken
  have choice := ((nearlySamplable_iff.1 P.efficient).pull n hn).pull _ (ptree_ext (ι := fun _ => ℕ))
  have rest := hσ.approx.pull (fun p : Σ _ : Σ _ : α, ℕ, Binary ℕ => ⟨⟨p.1.1, p.2⟩, p.1.2⟩)
    (e' := ext (ext e fun _ => ℕ) fun _ => Binary ℕ) ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)
  have both := PApprox.bind (α := Σ _ : α, ℕ) (X := fun _ => Binary ℕ) (Y := fun p => Y p.1)
    (f := fun p q => σ ⟨⟨p.1, q⟩, p.2⟩) choice rest
  refine papprox_of_limit (fun a κ => (P.law (n a)).bind fun q => σ ⟨⟨a, ⟨q.val⟩⟩, κ⟩) 1
    both fun a κ => .bind _ fun q => ?_
  simpa only [same, Nat.cast_one] using close ⟨⟨a, q⟩, κ⟩

end LatticeGap
