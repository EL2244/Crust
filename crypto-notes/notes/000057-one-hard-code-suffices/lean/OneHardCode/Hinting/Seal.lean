import OneHardCode.Hinting.Schemes

/-!
# From soundness one half to full soundness

Both recursions of the paper's first tool build a conditional encryption that is only weakly sound. Each *copy* of it has a key
bit. If the claim is true, the hidden key determines this bit. If the claim is false, then with probability one half the bit is
independent of everything else. So take many copies, and *seal* them: encrypt them all under sums of their key bits.

The paper does this in two different ways, with sums of bits in Section 13.5 and with mutual masks in Section 13.6. Here the
first way serves for both.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 Ω In P T T' U X Q F V L W : Type} [Fintype 𝒦] [AddCommGroup In] [AddCommGroup P] [AddCommGroup T] [AddCommGroup T']
  [Module F2 T'] [AddCommGroup U] [AddCommGroup F] [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup L] [Module F2 L]
  [AddCommGroup W] {size : ℕ} {ε δ : ℝ}

/-- With probability one half, the bit is uniform and independent of the rest. -/
def HalfHidden (μ : Law (Ω × F2)) : Prop :=
  ∃ A : F2 → Law (Ω × F2), μ = (unif F2).bind A ∧ ∀ d, ((A 1).map fun p => (p.1, p.2 + d)) = A 1

/-- The key: each of its bits is the sum of the key bits in one row of copies. -/
def jointKey (bits : 𝒦 × 𝒦 → F2) (l : 𝒦) : F2 := ∑ l', bits (l, l')

/-- Of fair coins in a square, almost certainly each row shows a one. -/
theorem pr_row_of_zeros :
    (((unif F2).iid (𝒦 × 𝒦)).pr fun coin => ¬∀ l, ∃ l', coin (l, l') = 1) ≤ card 𝒦 * (1 / 2) ^ card 𝒦 := by
  simp only [not_forall, not_exists]
  refine Law.pr_exists_le_card_mul_const _ fun l => le_of_eq ?_
  refine (congrArg (·.pr fun row => ∀ l', ¬row l' = 1)
    (Law.pi_map_comp (fun _ : 𝒦 × 𝒦 => unif F2) (e := fun l' => (l, l')) fun _ _ h => congrArg Prod.snd h)).trans ?_
  refine ((unif F2).pr_iid_forall (¬· = 1)).trans (congrArg (· ^ _) ?_)
  rw [Law.pr_not, pr_unif_eq, ZMod.card]
  norm_num

/-- If each row has a hidden bit, the key is uniform and independent of the rest. -/
theorem jointKey_fresh {μ : 𝒦 × 𝒦 → Law (Ω × F2)} (use : (𝒦 × 𝒦 → Ω) → (𝒦 → F2) → Law X)
    (hidden : ∀ l, ∃ l', ∀ d, ((μ (l, l')).map fun p => (p.1, p.2 + d)) = μ (l, l')) :
    ((Law.pi μ).bind fun c => (unif _).bind (use fun ν => (c ν).1)) =
      (Law.pi μ).bind fun c => use (fun ν => (c ν).1) (jointKey fun ν => (c ν).2) := by
  classical
  choose spot hidden using hidden
  have shift (ζ : 𝒦 → F2) : ((Law.pi μ).bind fun c => use (fun ν => (c ν).1) (ζ + jointKey fun ν => (c ν).2)) =
      (Law.pi μ).bind fun c => use (fun ν => (c ν).1) (jointKey fun ν => (c ν).2) := by
    have same : ((Law.pi μ).map fun c ν => ((c ν).1, (c ν).2 + if ν.2 = spot ν.1 then ζ ν.1 else 0)) = Law.pi μ := by
      refine (Law.pi_map _ fun (ν : 𝒦 × 𝒦) (p : Ω × F2) => (p.1, p.2 + if ν.2 = spot ν.1 then ζ ν.1 else 0)).symm.trans
        (congrArg _ (funext fun ⟨l, l'⟩ => ?_))
      by_cases h : l' = spot l <;> simp [h, hidden]
    conv_rhs => rw [← same, Law.map_bind]
    refine (Law.pi μ).bind_congr fun c => congrArg (use _) (funext fun l => ?_)
    simp [jointKey, Finset.sum_add_distrib, add_comm]
  exact ((Law.pi μ).bind_congr fun c => (bind_shift (jointKey fun ν => (c ν).2) (use fun ν => (c ν).1)).symm).trans
    ((Law.bind_comm _ _ _).trans ((Law.bind_congr _ shift).trans (Law.bind_const _ _)))

/-- **The seal holds** if every key bit is hidden with probability one half, even though the plaintext depends on the copies. -/
theorem Cipher.seals (C : Cipher (𝒦 → F2) P T' size δ) {μ : 𝒦 × 𝒦 → Law (Ω × F2)} (half : ∀ ν, HalfHidden (μ ν))
    (seen : (𝒦 × 𝒦 → Ω) → W) (plain : (𝒦 × 𝒦 → Ω) → P) :
    ((Law.pi μ).bind fun c => C.enc.map fun e => (seen fun ν => (c ν).1, e (jointKey fun ν => (c ν).2, plain fun ν => (c ν).1)))
      ∼[δ + card 𝒦 * (1 / 2) ^ card 𝒦] ((Law.pi μ).map fun c => seen fun ν => (c ν).1).prod C.dummy := by
  choose A eq invariant using half
  obtain rfl := funext eq
  simp only [Law.pi_bind, Law.prod, Law.map_bind, Law.bind_bind]
  refine Near.bind_unless _ pr_row_of_zeros (C.hides 0).nonneg fun coin _ good => ?_
  have fresh := jointKey_fresh (μ := fun ν => A ν (coin ν)) (fun x ζ => C.enc.map fun e => (seen x, e (ζ, plain x)))
    fun l => (good l).imp fun l' h => by rw [h]; exact invariant _
  exact (Near.bind (Law.pi fun ν => A ν (coin ν)) fun c _ =>
    (C.hides (plain fun ν => (c ν).1)).map fun t => (seen fun ν => (c ν).1, t)).congr fresh rfl

/-! ## Sealed copies -/

variable (C : Cipher (𝒦 → F2) ((𝒦 × 𝒦 → T) × V) T' size δ) (D : Decrypt T U X (Q → F) V L) (bit : U × (X → F2) × (Q → F) → F2)

/-- Compute the key, remove the seal, decrypt every copy, and add up the shares of the message. -/
def sealedDecrypt : Decrypt T' (𝒦 × 𝒦 → U) ((𝒦 × 𝒦) × X) ((𝒦 × 𝒦) × Q → F) V L := fun p =>
  let key (ν : 𝒦 × 𝒦) := (p.2.1 ν, fun a => p.2.2.1 (ν, a), fun q => p.2.2.2 (ν, q))
  let copies := C.dec (p.1, jointKey fun ν => bit (key ν))
  (copies.2 + ∑ ν, (D (copies.1 ν, key ν)).1, fun a => (D (copies.1 a.1, key a.1)).2 a.2)

/-- The simulator for the sealed copies. -/
def sealedSim (sim : Law (Run T U X V L)) (side : U → Q → F) : Law (Run T' (𝒦 × 𝒦 → U) ((𝒦 × 𝒦) × X) V L) :=
  (sim.iid (𝒦 × 𝒦)).bind fun runs => (unif (𝒦 × 𝒦 → V)).bind fun share => C.enc.map fun e =>
    ⟨fun ν => (runs ν).u, fun a => (runs a.1).x a.2, fun m => e (jointKey fun ν => bit ((runs ν).u, (runs ν).x, side (runs ν).u),
      fun ν => (runs ν).put (share ν, fun a => m.2 (ν, a)), m.1 + ∑ ν, share ν)⟩

theorem sealedSim_map_u (sim : Law (Run T U X V L)) (side : U → Q → F) :
    (sealedSim C bit sim side).map Run.u = (sim.map Run.u).iid (𝒦 × 𝒦) := by
  simp only [sealedSim, Law.iid, Law.pi_map]
  rearrange

variable {D}

theorem sealedSim_valid {sim : Law (Run T U X V L)} {side : U → Q → F} (valid : ∀ r ∈ sim.support, r.Valid D (side r.u)) :
    ∀ r ∈ (sealedSim C bit sim side).support, r.Valid (sealedDecrypt C D bit) fun q => side (r.u q.1) q.2 := by
  refine always_bind fun runs mem => always_bind fun share _ => always_map fun e he => ?_
  have each (ν) := valid _ (Law.mem_support_pi.1 mem ν)
  have linear (ν) := (each ν).linear
  have encrypting := C.affine_enc e he
  refine ⟨by dsimp only; affine, fun m => ?_, fun m a active => ?_⟩ <;>
    simp only [sealedDecrypt, C.correct e he]
  · exact (congrArg _ (Finset.sum_congr rfl fun ν _ => (each ν).message _)).trans (add_add_cancel_right _ _)
  · exact (each a.1).entries _ a.2 active

theorem Sized.sealed [Module F2 U] [Finite U] [Module F2 T] [Fintype X] {w z c : ℕ} (h : Sized D w z) (linear : Affine bit)
    (copies : card 𝒦 * card 𝒦 ≤ c) : Sized (sealedDecrypt C D bit) (c * w) (c * z + size) := by
  refine ⟨by simpa using Nat.mul_le_mul copies h.twoSided, by simpa using Nat.mul_le_mul copies h.oneSided,
    C.short.trans (by omega), ?_⟩
  let Key := (𝒦 × 𝒦 → U) × ((𝒦 × 𝒦) × X → F2) × ((𝒦 × 𝒦) × Q → F)
  have unlock := C.ands.pre fun p : T' × Key =>
    (p.1, fun l => ∑ l', bit (p.2.1 (l, l'), fun a => p.2.2.1 ((l, l'), a), fun q => p.2.2.2 ((l, l'), q)))
  have all := (Ands.pi (f := fun (p : (T' × Key) × (𝒦 × 𝒦 → T) × V) ν =>
    D (p.2.1 ν, p.1.2.1 ν, fun a => p.1.2.2.1 (ν, a), fun q => p.1.2.2.2 (ν, q))) fun ν => h.gates.pre _).share
    (.affine fun p => (p.1.2.2 + ∑ ν, (p.2 ν).1, fun a : (𝒦 × 𝒦) × X => (p.2 a.1).2 a.2))
  exact (unlock.share all).mono (by simpa using Nat.mul_le_mul_right z copies)

/-- The encryptor can make one copy with the law `μ`, consisting of a visible part, a ciphertext and a key bit. It is the
simulated copy if the claim is true, and otherwise the key bit is hidden half of the time. The visible part always has the law
`seen`. -/
structure WeaklySound (ε : ℝ) (claim : In → Prop) (simulated : In → Law ((W × T) × F2)) (seen : Law W)
    (μ : In → Law ((W × T) × F2)) : Prop where
  oblivious : Oblivious ε μ
  complete : ∀ y, claim y → μ y = simulated y
  sound : ∀ y, ¬claim y → HalfHidden (μ y)
  visible : ∀ y, ((μ y).map fun p => p.1.1) = seen

/-- **Amplification.** Sealed copies of a weakly sound scheme are a conditional encryption. -/
theorem amplify {claim : In → Prop} [DecidablePred claim] {sim : In → Law (Run T U X V L)} {side : In → U → Q → F} (view : U → W)
    {seen : Law W} (weak : ∀ f Y, Affine f → ∃ μ, WeaklySound ε claim
      (fun y => (sim y).map fun r => ((view r.u, r.ideal f Y), bit (r.u, r.x, side y r.u))) seen μ)
    (f : (𝒦 × 𝒦 → U) → V) (Y : (𝒦 × 𝒦) × X → L) (hf : Affine f) :
    Oblivious (card (𝒦 × 𝒦) * ε + (δ + card 𝒦 * (1 / 2) ^ card 𝒦)) fun y =>
      if claim y then (sealedSim C bit (sim y) (side y)).map fun r => (fun ν => view (r.u ν), r.ideal f Y)
      else (seen.iid (𝒦 × 𝒦)).prod C.dummy := by
  obtain ⟨part, split⟩ := exists_parts hf
  choose μ h using fun ν (share : V) => weak (fun u => share + part ν u) (fun a => Y (ν, a)) (by affine)
  refine (Oblivious.bind (unif (𝒦 × 𝒦 → V)) fun share _ => (Oblivious.pi fun ν => (h ν (share ν)).oblivious).process C.enc
    (fun _ c e => (fun ν => (c ν).1.1, e (jointKey fun ν => (c ν).2, fun ν => (c ν).1.2, f 0 + ∑ ν, share ν)))
    fun e he => .pair (by affine) (AffineIn.map (by unfold jointKey; affine) (C.affine_enc e he))).near fun y => ?_
  split_ifs with holds
  · refine .of_eq (add_nonneg (C.hides 0).nonneg (by positivity)) ?_
    simp only [(h _ _).complete y holds, Law.pi_map, Law.map_bind, sealedSim, Law.bind_map]
    refine (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun runs => ?_)
    refine Eq.trans (Law.bind_congr _ fun share => ?_) (bind_shift (fun ν => part ν (runs ν).u) _)
    have total : f 0 + ∑ ν, share ν = (f fun ν => (runs ν).u) + ∑ ν, (share ν + part ν (runs ν).u) := by
      rw [split fun ν => (runs ν).u, Finset.sum_add_distrib]
      cancel_pairs
    rw [total]
    rfl
  · refine (Near.bind _ fun share _ => (C.seals (fun ν => (h ν (share ν)).sound y holds) (fun c ν => (c ν).1)
      fun c => (fun ν => (c ν).2, f 0 + ∑ ν, share ν)).congr rfl (congrArg (Law.prod · C.dummy) ?_)).congr rfl
      (Law.bind_const _ _)
    exact (Law.pi_map _ fun _ (p : (W × T) × F2) => p.1.1).symm.trans (congrArg _ (funext fun ν => (h ν _).visible y))

/-- The cipher for one amplification, and what the amplification costs. -/
theorem Tools.seal {c w z : ℕ} (h : Tools 𝒦 c ε) [Module F2 U] [Finite U] [Module F2 T] [Finite T] [Fintype X]
    (sized : Sized D w z) (linear : Affine bit) (hV : dim V ≤ z) (pos : 0 < z) :
    ∃ (T' : Space) (size : ℕ) (δ : ℝ) (C : Cipher (𝒦 → F2) ((𝒦 × 𝒦 → T) × V) T' size δ),
      Sized (sealedDecrypt C D bit) (c ^ 3 * w) (c ^ 3 * z) ∧
      card (𝒦 × 𝒦) * (z * ε) + (δ + card 𝒦 * (1 / 2) ^ card 𝒦) ≤ (c ^ 3 * z : ℕ) * ε := by
  have hw := room h.large w
  have hz := room h.large z
  obtain ⟨T', ⟨C⟩⟩ := h.cipher ((𝒦 × 𝒦 → T) × V) (c * z + z)
    (by simpa using Nat.add_le_add (Nat.mul_le_mul h.copies sized.length) hV) (by omega)
  refine ⟨T', _, _, C, (sized.sealed C bit linear h.copies).mono (by omega) (by rw [mul_add]; omega), ?_⟩
  have count : card (𝒦 × 𝒦) * z + (c * z + z) + 1 ≤ c ^ 3 * z := by
    have := Nat.mul_le_mul_right z h.copies
    rw [card_prod]
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 count) h.nonneg)
  push_cast
  linarith [h.rare]

/-- The copies together have few queries. -/
theorem Tools.card_copies {c w : ℕ} (h : Tools 𝒦 c ε) [Fintype Q] (few : card Q ≤ w) : card ((𝒦 × 𝒦) × Q) ≤ c ^ 3 * w := by
  have := room h.large w
  rw [card_prod, card_prod 𝒦]
  exact (Nat.mul_le_mul h.copies few).trans (by omega)

omit [Fintype 𝒦] in
/-- The queries of all copies are affine in the input and the hidden key, if those of one copy are. -/
theorem affine_copies {query : In → U → Q → P} (h : ∀ q, Affine fun p : In × U => query p.1 p.2 q) :
    Affine fun (p : In × (𝒦 × 𝒦 → U)) (q : (𝒦 × 𝒦) × Q) => query p.1 (p.2 q.1) q.2 :=
  .pi fun q => AffineIn.map (f := fun p : In × (𝒦 × 𝒦 → U) => (p.1, p.2 q.1)) (by affine) (h q.2)

end OneHardCode.Hinting
