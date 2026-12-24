import UnconditionalEncryption.Parameters
import UnconditionalEncryption.Attack.EncryptionCost.BobsFlag
import UnconditionalEncryption.Attack.EncryptionCost.Sensitivity

/-!
# Encryption works through the public key

The paper observes that its circuit for encryption has `Ω(k N ν)` gates. So has any circuit that agrees with it on the keys that Alice can
generate. Bob's flag depends on a constant fraction of the cells, a cell depends on every bit of the words of its look-ups, and a
circuit must read all these bits.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Function
set_option synthInstance.maxSize 2048

namespace Design
variable {ℓ : ℕ} (D : Design ℓ) (j : Fin D.lengths)

/-- A bit of the word of a look-up of word length number `j`. -/
abbrev WordBit : Type := (D.Cells × Fin (D.layout j).perCell) × Fin (D.layout j).w

/-- Its position in the public key. -/
def position (q : D.WordBit j) : Idx D.PublicKey :=
  Sum.inl (Sigma.mk j (Sum.inr (Sigma.mk q.1 (Sum.inr (Sigma.mk q.2 ())))))

/-- The position in the ciphertext of Bob's flag in execution `i`. -/
def flagPosition (i : Fin D.k) : Idx D.Ciphertext := Sum.inl (Sigma.mk i (Sum.inr ()))

theorem position_injective : Injective (D.position j) := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl

/-- The description whose databases are full of ones and whose look-ups are all zero. -/
def blank : D.Description := fun _ => (1, 0)

/-- The same with the bit `q` set. -/
def probe (q : D.WordBit j) : D.Description := update D.blank j (1, update 0 q.1 (0, update 0 q.2 1))

theorem agreeExcept_probe (q : D.WordBit j) (rest) :
    AgreeExcept (X := D.PublicKey) (D.position j q) (D.blank, rest) (D.probe j q, rest) :=
  have word := AgreeExcept.update (0 : Str (D.layout j).w) q.2 (.single 0 1)
  have lookups := AgreeExcept.update (0 : D.Cells × Fin (D.layout j).perCell → (D.layout j).Lookup) q.1
    (word.right (0 : Str (D.layout j).v))
  (AgreeExcept.update D.blank j (lookups.right (1 : Fin (D.layout j).groups → (D.layout j).Database))).left rest

theorem cell_blank (c : D.Cells) : (D.layout j).cell (D.blank j) c = 0 := sum_eq_zero fun _ _ => dotProduct_zero _

theorem F_blank (c : D.Cells) : D.F D.blank c = 0 := sum_eq_zero fun j _ => D.cell_blank j c

/-- Setting the bit flips its cell. -/
theorem F_probe (q : D.WordBit j) (c : D.Cells) : D.F (D.probe j q) c = if c = q.1.1 then 1 else 0 := by
  have answer (q') : (D.layout j).answer (D.probe j q j) q' = if q' = q.1 then 1 else 0 := by
    rw [probe, update_self, Layout.answer]
    by_cases here : q' = q.1
    · simp [here, dotProduct, update_apply]
    · simp [here]
  rw [F, sum_eq_single j (fun j' _ ne => by rw [probe, update_of_ne ne, cell_blank]) (by simp), Layout.cell]
  simp only [answer]
  obtain ⟨⟨c', t⟩, s⟩ := q
  by_cases here : c = c' <;> simp [here]

end Design

variable {ℓ h : ℕ} {D : Design ℓ} {S : Scheme ℓ}

/-- If a cell can change Bob's flag, then so can every bit of the words of its look-ups. -/
theorem Implementation.flag_sensitive (I : Implementation D S)
    {E : Netlist (Fin S.pkLength ⊕ Fin ℓ ⊕ Fin S.encCoins) (Fin S.ctLength)}
    (computes : ∀ x m y, E.run (Sum.elim (S.publicKey x) (Sum.elim m y)) = S.encrypt (S.publicKey x) m y)
    {j : Fin D.lengths} (q : D.WordBit j) {b α γ}
    (kept : D.protocol.aliceMessage (b + Pi.single q.1.1.2 1) α = D.protocol.aliceMessage b α)
    (critical : (D.protocol.bobMessage b (D.protocol.aliceMessage b α) γ).2 ≠
      (D.protocol.bobMessage (b + Pi.single q.1.1.2 1) (D.protocol.aliceMessage b α) γ).2) :
    ∃ x x', (∀ i ≠ .inl (I.pk.symm (D.position j q)), x i = x' i) ∧
      E.run x (I.ct.symm (D.flagPosition q.1.1.1)) ≠ E.run x' (I.ct.symm (D.flagPosition q.1.1.1)) := by
  let pk (x : D.Description) : D.PublicKey := (x, fun c => b c.2, fun _ => D.protocol.aliceMessage b α)
  let input (x : D.Description) := Sum.elim (listBits I.pk (pk x)) (Sum.elim (0 : Str ℓ) (listBits I.encCoins fun _ => γ))
  have flag_eq (x : D.Description)
      (generated : ∀ i, D.protocol.aliceMessage (D.table x (fun c => b c.2) i) α = D.protocol.aliceMessage b α) :
      E.run (input x) (I.ct.symm (D.flagPosition q.1.1.1)) =
        (D.protocol.bobMessage (D.table x (fun c => b c.2) q.1.1.1) (D.protocol.aliceMessage b α) γ).2 := by
    have key : D.publicKey (x, fun c => b c.2, fun _ => α) = pk x := Prod.ext rfl (Prod.ext rfl (funext generated))
    have run := computes (listBits I.genCoins (x, fun c => b c.2, fun _ => α)) 0 (listBits I.encCoins fun _ => γ)
    rw [I.publicKey_eq, key, I.encrypt_eq] at run
    exact (congrFun run _).trans (congrArg (bit · _) (I.ct.apply_symm_apply _))
  have before (i) : D.table D.blank (fun c => b c.2) i = b := funext fun c => by rw [Design.table, D.F_blank, add_zero]
  have after : D.table (D.probe j q) (fun c => b c.2) q.1.1.1 = b + Pi.single q.1.1.2 1 := funext fun c => by
    rw [Design.table, D.F_probe, Pi.add_apply, Pi.single_apply]
    exact congrArg _ (if_congr ⟨congrArg Prod.snd, congrArg (Prod.mk _)⟩ rfl rfl)
  have elsewhere (i) (ne : i ≠ q.1.1.1) : D.table (D.probe j q) (fun c => b c.2) i = b := funext fun c => by
    rw [Design.table, D.F_probe, ite_eq_right fun eq => ne (congrArg Prod.fst eq), add_zero]
  refine ⟨input D.blank, input (D.probe j q), ?_, ?_⟩
  · rintro (i | _) ne
    · exact D.agreeExcept_probe j q _ (I.pk i) fun eq => ne (congrArg _ (I.pk.eq_symm_apply.2 eq))
    · rfl
  · rwa [flag_eq _ fun i => by rw [before], flag_eq _ fun i => ?_, before, after]
    by_cases here : i = q.1.1.1
    · rw [here, after, kept]
    · rw [elsewhere i here]

/-- Any circuit that encrypts under the keys that Alice can generate has `Ω(k N ν)` gates. -/
theorem Implementation.le_gates_enc (I : Implementation D S) (std : D.protocol.IsStandard h) (sparse : 5 ≤ h) (j : Fin D.lengths)
    {E : Netlist (Fin S.pkLength ⊕ Fin ℓ ⊕ Fin S.encCoins) (Fin S.ctLength)}
    (computes : ∀ x m y, E.run (Sum.elim (S.publicKey x) (Sum.elim m y)) = S.encrypt (S.publicKey x) m y) :
    D.k * D.protocol.N * ((D.layout j).perCell * (D.layout j).w) ≤ 2048 * gates E := by
  obtain ⟨cells, many, critical⟩ := std.exists_critical_cells sparse
  let wordBit (q : (Fin D.k × cells) × Fin (D.layout j).perCell × Fin (D.layout j).w) : D.WordBit j :=
    (((q.1.1, q.1.2.1), q.2.1), q.2.2)
  have distinct : Injective wordBit := by rintro ⟨⟨_, _, _⟩, _, _⟩ ⟨⟨_, _, _⟩, _, _⟩ ⟨⟩; rfl
  have read := card_le_of_sensitive E
    (Sum.inl_injective.comp (I.pk.symm.injective.comp ((D.position_injective j).comp distinct)))
    (fun i : Fin D.k => I.ct.symm (D.flagPosition i)) fun q => by
      obtain ⟨b, α, γ, kept, flips⟩ := critical _ q.1.2.2
      obtain ⟨x, x', sensitive⟩ := I.flag_sensitive computes (wordBit q) kept flips
      exact ⟨x, x', q.1.1, sensitive⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at read
  generalize (D.layout j).perCell * (D.layout j).w = ν at read ⊢
  rcases ν.eq_zero_or_pos with rfl | pos
  · exact Nat.zero_le _
  have large : 1024 ≤ D.protocol.N := (Nat.pow_le_pow_right two_pos (show 10 ≤ _ by omega)).trans_eq std.N_eq.symm
  have critical_bits : D.k * D.protocol.N * ν ≤ D.k * (512 * #cells) * ν := by gcongr
  have few_flags : D.k * 1024 * 1 ≤ D.k * D.protocol.N * ν := Nat.mul_le_mul (Nat.mul_le_mul_left _ large) pos
  linarith

end UnconditionalEncryption
