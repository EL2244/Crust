import UnconditionalEncryption.KeyLength
import Shared.Complexity.PolyTime.Circuit.Sized

/-!
# Writing the scheme down

A scheme has numbered inputs and outputs. So we put the bits of the coins, the keys and the ciphertext in some order.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Fintype
set_option synthInstance.maxSize 2048

variable {α : Type} {e : α → Tree}

section
variable {X Y ι κ : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]
  [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]

/-- An order of the bits that is computed in polynomial time. -/
private theorem exists_order (h : Listed e fun a => Idx (X a)) : ∃ (n : α → ℕ) (σ : ∀ a, Fin (n a) ≃ Idx (X a)),
    PTime e n ∧ (PTime e fun a i => σ a i) ∧ (PTime e fun a j => (σ a).symm j) ∧ ∀ a, n a = len (X a) :=
  let ⟨φ, forth, back⟩ := h.exists_equivFin
  ⟨_, fun a => (φ a).symm, (PTime.len h).congr fun _ => card_idx, back, forth, fun _ => card_idx⟩

/-- A circuit whose inputs and outputs have been given new names. -/
private theorem exists_netlist {f : ∀ a, X a → Y a} {s : α → ℕ} (h : UCirc e f s) (input : ∀ a, Idx (X a) → ι a)
    (output : ∀ a, κ a → Idx (Y a)) (hκ : Listed e κ) (hin : PTime e input) (hout : PTime e output) :
    ∃ C : ∀ a, Netlist (ι a) (κ a), PTime e C ∧ (∀ a, gates (C a) ≤ s a) ∧
      ∀ a x z, (∀ i, z (input a i) = bit i x) → ∀ k, (C a).run z k = bit (output a k) (f a x) := by
  obtain ⟨g, C, written, computes⟩ := h
  obtain ⟨size, op, left, right, out⟩ := written.relabel hin.unlam hout.unlam
  have listed := Listed.fin size
  refine ⟨fun a => ⟨g a, (C a).rename (input a) (output a)⟩,
    size.pair ((PTime.lam listed op).pair ((PTime.lam listed left).pair ((PTime.lam listed right).pair (PTime.lam hκ out)))),
    fun a => (computes a).1, fun a x z same k => ?_⟩
  simp only [Netlist.run, Gates.run_rename, same]
  exact congrFun ((computes a).2 x) _

end

private theorem join {ι κ β : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]
    [∀ a, Coded (β a)] {γ : α → Type} [∀ a, Coded (γ a)] {f : ∀ a, ι a → β a} {g : ∀ a, κ a → γ a} (hf : PTime e f)
    (hg : PTime e g) : PTime e fun a => Sum.map (f a) (g a) := by
  have := hf.listed
  have := hg.listed
  change PTime e fun a (x : ι a ⊕ κ a) => x.elim (fun i => Sum.inl (f a i)) fun j => Sum.inr (g a j)
  ptime

/-- Circuits for the three algorithms make a scheme. -/
theorem exists_implementation {ℓ s₁ s₂ s₃ : α → ℕ} {D : ∀ a, Design (ℓ a)} (hℓ : PTime e ℓ)
    (genCoins : Listed e fun a => Idx (D a).GenCoins) (encCoins : Listed e fun a => Idx (D a).EncCoins)
    (pk : Listed e fun a => Idx (D a).PublicKey) (sk : Listed e fun a => Idx (D a).SecretKey)
    (ct : Listed e fun a => Idx (D a).Ciphertext)
    (gen : UCirc e (fun a x => ((D a).publicKey x, (D a).secretKey x)) s₁)
    (enc : UCirc e (fun a (x : (D a).PublicKey × Str (ℓ a) × (D a).EncCoins) => (D a).encrypt x.1 x.2.1 x.2.2) s₂)
    (dec : UCirc e (fun a (x : (D a).SecretKey × (D a).Ciphertext) => (D a).decrypt x.1 x.2) s₃) :
    ∃ S : ∀ a, Scheme (ℓ a), PTime e S ∧
      ∀ a, Nonempty (Implementation (D a) (S a)) ∧ (S a).size ≤ s₁ a + s₂ a + s₃ a + (D a).bits := by
  obtain ⟨nx, x, hnx, to_x, of_x, nx_eq⟩ := exists_order genCoins
  obtain ⟨ny, y, hny, -, of_y, ny_eq⟩ := exists_order encCoins
  obtain ⟨np, p, hnp, to_p, of_p, np_eq⟩ := exists_order pk
  obtain ⟨ns, s, hns, to_s, of_s, ns_eq⟩ := exists_order sk
  obtain ⟨nc, c, hnc, to_c, of_c, nc_eq⟩ := exists_order ct
  have of_m : PTime e fun a (i : Idx (Str (ℓ a))) => i.1 := .lam (by ptime) PTime.var.sigmaFst
  have to_m : PTime e fun a (i : Fin (ℓ a)) => (⟨i, ()⟩ : Idx (Str (ℓ a))) :=
    .lam (.fin hℓ) (PTime.var.sigmaMk (δ := fun _ _ => Idx F2) (.const ()))
  obtain ⟨Gen, hGen, gen_le, gen_eq⟩ := exists_netlist gen (fun a i => (x a).symm i) (fun a => Sum.map (p a ·) (s a ·))
    ((Listed.fin hnp).sum (.fin hns)) of_x (join to_p to_s)
  obtain ⟨Enc, hEnc, enc_le, enc_eq⟩ := exists_netlist enc
    (fun a => Sum.map ((p a).symm ·) (Sum.map (fun i : Idx (Str (ℓ a)) => i.1) ((y a).symm ·))) (fun a i => c a i) (.fin hnc)
    (join of_p (join of_m of_y)) to_c
  obtain ⟨Dec, hDec, dec_le, dec_eq⟩ := exists_netlist dec (fun a => Sum.map ((s a).symm ·) ((c a).symm ·))
    (fun a (i : Fin (ℓ a)) => ⟨i, ()⟩) (.fin hℓ) (join of_s of_c) to_m
  refine ⟨fun a => ⟨nx a, ny a, np a, ns a, nc a, Gen a, Enc a, Dec a⟩,
    hnx.pair (hny.pair (hnp.pair (hns.pair (hnc.pair (hGen.pair (hEnc.pair hDec)))))), fun a => ⟨⟨?_⟩, ?_⟩⟩
  · exact
      { genCoins := x a, encCoins := y a, pk := p a, sk := s a, ct := c a
        publicKey_eq coins := funext fun i => gen_eq a coins _ (by simp [listBits]) (.inl i)
        secretKey_eq coins := funext fun i => gen_eq a coins _ (by simp [listBits]) (.inr i)
        encrypt_eq key m γ := funext <| enc_eq a (key, m, γ) _ <| by
          rintro (i | i | i)
          exacts [congrArg (bit · key) ((p a).apply_symm_apply i), rfl, congrArg (bit · γ) ((y a).apply_symm_apply i)]
        decrypt_eq η z := funext <| dec_eq a (η, z) _ <| by
          rintro (i | i)
          exacts [congrArg (bit · η) ((s a).apply_symm_apply i), congrArg (bit · z) ((c a).apply_symm_apply i)] }
  · have := gen_le a
    have := enc_le a
    have := dec_le a
    rw [Design.bits, ← nx_eq, ← ny_eq, ← np_eq, ← ns_eq, ← nc_eq]
    dsimp only [Scheme.size]
    omega

end UnconditionalEncryption
