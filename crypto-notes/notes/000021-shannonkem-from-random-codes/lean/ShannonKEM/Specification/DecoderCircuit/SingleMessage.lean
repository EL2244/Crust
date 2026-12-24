import ShannonKEM.GeneralForm.Circuits
import ShannonKEM.DecryptionFailures.Decapsulation.FromMessageCode
import ShannonKEM.Specification.EncryptionCircuit.EncryptAndStrip
import ShannonKEM.DecryptionFailures.Decapsulation.KeysAgree
import ShannonKEM.Specification.EncryptionCircuit.Relabel
/-! This file treats message decoders that return a single message, so that decryption does not have
to choose among candidates. Its main result, `oneMessage`, derives `SingleMessageDecoders` from
bounds on the failure probability, conditions on the sizes, and a decoder that returns every
decodable message and has a circuit of cost at most `c`. In particular, every decoder that returns
all decodable messages gives an admissible `Coding`, for which the sender's and the recipient's
shared keys differ with probability at most `1 / 2 ^ f`, and for which a circuit of cost at most `e`
for the decoder yields a circuit of cost at most `s + e` for decryption. -/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Scheme
open Classical Sum Transform Counting Gates
variable {R : Parameters} {dec : R.Decoder}
theorem fit_one {lm : ℕ} (μ : Fin lm → Bit) (fits) : firstFit [μ] fits = μ := by
  by_cases q : fits μ <;> simp [firstFit, q]
/-- If decryption does not look at the tag, the shared keys agree whenever it finds the message. -/
theorem agrees1 {lm} {P : Encryption lm} (n : ∀ sk x g c f f', P.decrypt sk x g c f = P.decrypt sk x g c f') {dig H seed sk w} (z : Bytes40) (q : ¬ Lost P H seed sk w) : P.decaps dig H seed sk z False (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) =
    P.sharedKey dig H seed (P.publicKey (P.matrix H seed) sk) (first40 (P.coins H seed w 0)) (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) := by
  have e : P.decryptAndCheck H seed sk (P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w) = fun o => o.elim 1 (first40 (P.coins H seed w 0)) := by
    exact (congrArg (fun v => if P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed v) v = P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w then fun o : Option (Fin 320) => o.elim 1 (first40 (P.coins H seed v 0)) else fun _ => 0)
      ((congrArg (Sum.elim (w ∘ inl)) ((n ..).trans (byContradiction q))).trans (Sum.elim_comp_inl_inr w))).trans (ite_eq_left rfl)
  rw [Encryption.decaps, e, ite_eq_left ⟨id, rfl⟩]; rfl
variable [Coding]
/-- With a decoder that returns one message, the recipient decodes, encrypts again and compares. -/
theorem untested (q : R.Returns dec) : R.Untested dec := fun p H seed sk ct => by
  intro P w
  exact congrArg (fun μ => let w := Sum.elim ((ct ∘ inl) ∘ inl) μ; if P.encryptWith H seed (P.publicKey (P.matrix H seed) sk) (P.coins H seed w) w = ct then fun o : Option (Fin 320) => o.elim 1 (first40 (P.coins H seed w 0)) else fun _ => 0) ((q ..).2 _)
/-- A circuit for the decoder gives one for decryption, with further gates for the decoding table and
the received bits. -/
theorem circuit {D O : Type} {e h : ℕ} (H : ((Fin R.lm → Bit) → Prop) → (D → Bit) → O → Bit) (q : R.Returns dec) (c : R.Computes dec e) :
    ∃ P : Program D O (Fin R.lm) (Fin R.la × Fin R.k2 ⊕ (Fin R.encryption.matrixBlocks ⊕ Fin R.encryption.maskBlocks) × Fin 1088 ⊕ R.encryption.withLongTag.Ct), IsCircuit P ∧ P.cost h ≤ (R.slots + R.lb) * (R.la * (R.k2 * 2 + 1)) + 2 + e ∧
    ∀ (sk : R.encryption.Sk) (x : _ → Block) g ct fits m, P.run (H fits) (Sum.elim (fun (i, r) => R.keyVectors sk i (inr r)) (Sum.elim (fun (j, b) => Sum.elim x g j b) ct)) m = R.encryption.withLongTag.decrypt sk x g ct fits := by
  obtain ⟨M, pl, cM, r⟩ := c
  obtain ⟨N, p, a, z⟩ := Comp.top (w := given R) (h := h) (H := fun x => H x.2.2.2) (inr (inr (inl 0))) (.gates (stripped M pl) fun V _ t => .out (hasV t))
  exact ⟨N, p, Nat.le_trans a (by omega), fun sk A g ct fits m => (z (sk, Sum.elim A g, ct, fits) m).trans ((r ..).trans ((q ..).2 fits).symm)⟩
attribute [local irreducible] avg in
/-- For such a decoder, the shared keys differ with at most the mean probability that it misses the
message. -/
theorem agreeOne {δ δ' δ'' ε : ℚ} (q : R.Returns dec) (m : R.MissBounds δ δ' δ'' ε) (sz : SizesFit R) : R.KeysAgree δ := fun dig a b z w => by
  obtain ⟨d, d1, d2⟩ := m.mean
  exact Rat.le_trans (avg_le fun H => ind_le fun v => byContradiction fun u => v ((congrArg (R.encryption.withLongTag.decaps dig _ _ _ z False) (turn_turn ..)).trans (agrees1 (P := R.encryption.withLongTag) (fun _ _ _ _ _ _ => ((q ..).2 _).trans ((q ..).2 _).symm) z u))) (lost d1 d2 sz a (zeroPad b) w)
omit [Coding] in
/-- Every function that returns all decodable messages is an admissible decoder, with the failure
bound and the cost of decryption that `SingleMessageDecoders` states. -/
theorem oneMessage {D : Slots.MessageCode} {k ta tb lm kc f s c : ℕ} {K : OverlapBounds} {δ' δ'' ε : ℚ} (e : R = parametersOf D k ta tb lm kc K) (m : ∀ [C : Coding], Admissible D k ta tb lm kc K C → R.MissBounds (1 / 2 ^ f) δ' δ'' ε) (ok : SizesFit R ∧ (R.slots + R.lb) * (R.la * (R.k2 * 2 + 1)) + 2 ≤ s)
    (l : ∃ dec : (parametersOf D k ta tb lm kc K).Decoder, (∀ T g y μ, D.Decodable (streams D g) (tableLines T) (flat y) μ → dec T g y = μ) ∧ Parameters.Computes _ dec c) : SingleMessageDecoders D k ta tb lm kc K f s c := by
  subst e
  have a (dec : (parametersOf D k ta tb lm kc K).Decoder) (q : ∀ T g y μ, D.Decodable (streams D g) (tableLines T) (flat y) μ → dec T g y = μ) : ∃ C, Admissible D k ta tb lm kc K C ∧ @Parameters.Returns _ dec C := by
    obtain ⟨C, c1, c2, c3⟩ := opened' (parametersOf D k ta tb lm kc K) (fun o μ j => D.selectedSlot (fun s x => flat o ((s - 2 ^ D.b * (D.n * D.G)) * 1088 + x)) μ j) fun T g y => [dec T g y]
    exact ⟨C, ⟨fun g μ j => by rw [c1]; exact sent_own g μ j, fun T g y μ z => by rw [c2]; exact List.mem_singleton.2 (q T g y μ z).symm⟩, fun T g y => ⟨by rw [c2], fun fits => by rw [c3]; exact fit_one ..⟩⟩
  obtain ⟨dec, q, w⟩ := l
  exact ⟨a, fun dec u q => ⟨untested q, agreeOne q (m u) ok.1, fun e c => (circuit (fun _ => id) q c).imp fun _ z => ⟨z.1, Nat.le_trans z.2.1 (Nat.add_le_add_right ok.2 e), z.2.2⟩⟩,
    (a dec q).imp fun C z => ⟨dec, z.1, z.2, w⟩⟩
end ShannonKEM.Scheme
