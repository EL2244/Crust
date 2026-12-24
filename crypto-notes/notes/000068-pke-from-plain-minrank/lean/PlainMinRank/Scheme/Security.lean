import PlainMinRank.Scheme.Duality
import PlainMinRank.Scheme.Hybrids
import PlainMinRank.Attackers.Matrices

/-!
# The scheme is secure if support learning is hard (Proposition 13.3)

Support learning is used twice: to replace the public key by uniform matrices, and then, in its dual form, to replace the
ciphertext. The paper takes a basis of the dual code. We take independent random checks, which are simpler to sample, and so the
second use has a number `K'` of public matrices that leaves some room in the dual code.
-/

noncomputable section
namespace PlainMinRank.Scheme
open Complexity Cryptography Filter Shared

variable {𝒞 : Circuits} {level : Growth} {r K K' v : ℕ → ℕ}

/-! ## The two reductions have small circuits -/

theorem polyBounded_view (hK : PolyBounded K) (hv : PolyBounded v) : PolyBounded fun n => len (View n (K n) (v n)) := by
  simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin]
  fun_prop

theorem polySize_encryptZero (hr : PolyBounded r) (hK : PolyBounded K) (hv : PolyBounded v) :
    PolySize fun n (p : PublicKey n (K n) (v n) × (Fin (v n) → Mat n (r n)) × Mat (r n) n) => encryptZero p.1 p.2 := by
  refine .of_advice (fun n => (r n, K n, v n)) ((short_advice hr).pair ((short_advice hK).pair (short_advice hv)))
    fun e hn h => ?_
  have : PTime e r := h.fst
  have : PTime e K := h.snd.fst
  have : PTime e v := h.snd.snd
  dsimp only [encryptZero, table, innerProduct]
  refine ⟨?_, ?_, ?_⟩ <;> ptime

theorem polySize_dual (hK : PolyBounded K) (hK' : PolyBounded K') (hv : PolyBounded v) :
    PolySize fun n (p : PublicKey n (K' n) (v n) × (Fin (K n) ⊕ Fin (v n) → Fin n × Fin n → F2)) => dual p.1 p.2 := by
  refine .of_advice (fun n => (K n, K' n, v n)) ((short_advice hK).pair ((short_advice hK').pair (short_advice hv)))
    fun e hn h => ?_
  have : PTime e K := h.fst
  have : PTime e K' := h.snd.fst
  have : PTime e v := h.snd.snd
  unfold dual arrange flatten Matrix.vec
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ptime

/-! ## The hybrid argument -/

/-- A public key with an encryption of 0 looks uniform. -/
theorem zero_looks_uniform (hr : PolyBounded r) (hK : PolyBounded K) (hK' : PolyBounded K') (hv : PolyBounded v)
    (room : ∀ᶠ n in atTop, K n + v n + K' n + n < n ^ 2) (key : Hard 𝒞 level fun n => supportLearning n n (K n) (r n) (v n))
    (text : Hard 𝒞 level fun n => supportLearning n n (K' n) (r n) (v n)) :
    Hard 𝒞 level fun n => (supportLearning n n (K n) (r n) (v n)).bind fun key => law (encryptZero (r := r n) key) := by
  have small := room.mono fun _ => dualError_le
  have uniform_key := Alike.process key (fun n => encryptZero (r := r n)) (polySize_encryptZero hr hK hv) (polyBounded_view hK hv)
  have uniform_text := Alike.process text (fun n => dual (K := K n)) (polySize_dual hK hK' hv) (polyBounded_view hK hv)
  exact ((uniform_key.trans (.of_close (fun _ => dual_instance.symm) small)).trans uniform_text).trans
    (.of_close (fun _ => dual_unif) small)

/-- From a key with an encryption of 0 to a key with an encryption of the message. -/
def setMessage {n K v : ℕ} (message : F2) (x : View n K v) (U : Mat v v) : View n K v :=
  (x.1, x.2.1, if message = 0 then x.2.2 else U)

/-- **Proposition 13.3.** Whatever the message, the eavesdropper's view looks uniform. -/
theorem secure_of_supportLearning (hr : PolyBounded r) (hK : PolyBounded K) (hK' : PolyBounded K') (hv : PolyBounded v)
    (room : ∀ᶠ n in atTop, K n + v n + K' n + n < n ^ 2) (key : Hard 𝒞 level fun n => supportLearning n n (K n) (r n) (v n))
    (text : Hard 𝒞 level fun n => supportLearning n n (K' n) (r n) (v n)) :
    level.holds fun n => 𝒞.Secure (schemeWith n (r n) (K n) (v n)) := by
  have uniform (message : F2) :
      Alike 𝒞 level (fun n => (schemeWith n (r n) (K n) (v n)).view fun _ => message) fun _ => unif _ := by
    refine (Alike.process (zero_looks_uniform hr hK hK' hv room key text) (fun _ => setMessage message)
      (.of_isProj fun n => ?_) (polyBounded_view hK hv)).congr (fun n => ?_) fun n => ?_
    · by_cases h : message = 0 <;> simp only [setMessage, h, ite_true, ite_false] <;> fun_prop
    · simp only [supportLearning, Encryption.view, schemeWith]
      same_law
      rfl
    · unfold setMessage
      by_cases h : message = 0 <;> simp only [h, ite_true, ite_false] <;> same_law
  exact (uniform 0).trans (uniform 1).symm

end PlainMinRank.Scheme
