import OneHardCode.Hinting.Cipher

/-!
# Ciphertexts that look as if they had a hidden key (Section 13.3)

All constructions of this folder produce, by a random *affine* map of an input `y`, a string that cannot be told from a
*simulated* one. The simulator has unlimited time. It picks a hidden key `(u, x)` and writes down a ciphertext from which the key
reads

* a message `f u`, where `f` is any affine function, and
* the entries `Y a` of a table for which `x a = 1`.

The simulator learns nothing else about `f` and `Y`. In the paper's words, `u` holds the two-sided coordinates and `x` the
one-sided ones, and a matrix of labels is the special case in which `f u` lists the labels of `u`. Decryption may also need some
side information.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {Ω Ω' In In' T T' U U' X S S' V L : Type} [AddCommGroup In] [AddCommGroup In'] [AddCommGroup T] [AddCommGroup T']
  [AddCommGroup V] [AddCommGroup L] {ε δ : ℝ}

/-- An affine function of a tuple is a sum of affine functions of its entries. -/
theorem exists_parts {ι : Type} [Fintype ι] {f : (ι → T) → V} (h : Affine f) :
    ∃ part : ι → T →+ V, ∀ u, f u = f 0 + ∑ i, part i (u i) := by
  classical
  obtain ⟨ℓ, c, h⟩ := h
  refine ⟨fun i => ℓ.comp (.single (fun _ => T) i), fun u => ?_⟩
  simp only [h, AddMonoidHom.comp_apply, AddMonoidHom.single_apply, ← map_sum, Finset.univ_sum_single, map_zero, zero_add, add_comm c]

theorem affine_split [Module F2 V] {f : T × T' → V} (h : Affine f) (x : T) (y : T') :
    f (x, y) = f (x, 0) + (f (0, y) + f (0, 0)) := by
  obtain ⟨ℓ, c, h⟩ := h
  have adds : ℓ (x, y) = ℓ (x, 0) + ℓ (0, y) := by simp [← map_add]
  simp only [h, adds, show ℓ (0, 0) = 0 from map_zero ℓ]
  cancel_pairs

/-! ## Sampling without reading the input -/

/-- One random affine map, applied to any input `y`, looks like a sample of `μ y`. -/
def Oblivious (ε : ℝ) (μ : In → Law T) : Prop :=
  ∃ E : Law (In → T), (∀ e ∈ E.support, Affine e) ∧ ∀ y, (E.map fun e => e y) ∼[ε] μ y

namespace Oblivious
variable {μ ν : In → Law T}

theorem near (h : Oblivious ε μ) (h' : ∀ y, μ y ∼[δ] ν y) : Oblivious (ε + δ) ν :=
  Exists.imp (fun _ h => ⟨h.1, fun y => (h.2 y).trans (h' y)⟩) h

theorem mono (h : Oblivious ε μ) (le : ε ≤ δ) : Oblivious δ μ := Exists.imp (fun _ h => ⟨h.1, fun y => (h.2 y).mono le⟩) h

theorem congr (h : Oblivious ε μ) (eq : ∀ y, μ y = ν y) : Oblivious ε ν := funext eq ▸ h

theorem pure (e : In → T) (h : Affine e := by affine) : Oblivious 0 fun y => Law.pure (e y) :=
  ⟨.pure e, by simpa using h, fun _ => .refl _⟩

theorem comap (h : Oblivious ε μ) (g : In' → In) (hg : Affine g := by affine) : Oblivious ε fun y => μ (g y) :=
  let ⟨E, linear, near⟩ := h
  ⟨E.map fun e y => e (g y), always_map fun e he => AffineIn.map hg (linear e he), fun y => near (g y)⟩

theorem map (h : Oblivious ε μ) (F : In → T → T') (hF : Affine fun p : In × T => F p.1 p.2 := by affine) :
    Oblivious ε fun y => (μ y).map (F y) :=
  let ⟨E, linear, near⟩ := h
  ⟨E.map fun e y => F y (e y), always_map fun e he => ((AffineIn.refl _).pair (linear e he)).map hF,
    fun y => (near y).map (F y) (((AffineIn.const y).pair (.refl _)).map hF)⟩

theorem bind (coins : Law Ω) {μ : Ω → In → Law T} (h : ∀ ω ∈ coins.support, Oblivious ε (μ ω)) :
    Oblivious ε fun y => coins.bind fun ω => μ ω y := by
  have : Nonempty (Law (In → T)) := ⟨.pure 0⟩
  choose! E linear near using h
  exact ⟨coins.bind E, always_bind linear, fun y => by flatten; exact .bind coins fun ω mem => near ω mem y⟩

theorem process (h : Oblivious ε μ) (coins : Law Ω) (F : In → T → Ω → T')
    (hF : ∀ ω ∈ coins.support, Affine fun p : In × T => F p.1 p.2 ω) :
    Oblivious ε fun y => (μ y).bind fun t => coins.map (F y t) :=
  (bind coins fun ω mem => h.map (F · · ω) (hF ω mem)).congr fun _ => Law.bind_comm _ _ _

theorem prod {ν : In → Law T'} (h : Oblivious ε μ) (h' : Oblivious δ ν) : Oblivious (ε + δ) fun y => (μ y).prod (ν y) :=
  let ⟨E, linear, near⟩ := h
  let ⟨E', linear', near'⟩ := h'
  ⟨E.bind fun e => E'.map fun e' y => (e y, e' y),
    always_bind fun e he => always_map fun e' he' => AffineIn.pair (linear e he) (linear' e' he'),
    fun y => (near y).prod (near' y)⟩

theorem pi {ι : Type} [Fintype ι] {μ : ι → In → Law T} (h : ∀ i, Oblivious ε (μ i)) :
    Oblivious (card ι * ε) fun y => Law.pi fun i => μ i y := by
  choose E linear near using h
  exact ⟨(Law.pi E).map fun e y i => e i y, always_map fun e he => .pi fun i => linear i _ (Law.mem_support_pi.1 he i),
    fun y => (Near.pi fun i => near i y).congr (Law.pi_map E fun _ e => e y) rfl⟩

end Oblivious

/-! ## Simulators -/

/-- Decryption reads a ciphertext, the hidden key and side information. It returns a message and a table. -/
abbrev Decrypt (T U X S V L : Type) : Type := T × U × (X → F2) × S → V × (X → L)

/-- The coins of a simulator: a hidden key, and the map that puts a message and a table into a ciphertext. -/
structure Run (T U X V L : Type) where
  u : U
  x : X → F2
  put : V × (X → L) → T

/-- Given the side information `s`, the hidden key reads back the message and the active entries. -/
structure Run.Valid (r : Run T U X V L) (D : Decrypt T U X S V L) (s : S) : Prop where
  linear : Affine r.put
  message : ∀ m, (D (r.put m, r.u, r.x, s)).1 = m.1
  entries : ∀ m a, r.x a = 1 → (D (r.put m, r.u, r.x, s)).2 a = m.2 a

variable [Module F2 L]

/-- The simulated ciphertext. It depends only on what the hidden key is to read. -/
def Run.ideal (r : Run T U X V L) (f : U → V) (Y : X → L) : T := r.put (f r.u, fun a => r.x a • Y a)

variable [AddCommGroup U]

/-- One can encrypt, for every message and table, so that the ciphertext looks simulated. -/
def Encrypts (ε : ℝ) (sim : In → Law (Run T U X V L)) : Prop :=
  ∀ f Y, Affine f → Oblivious ε fun y => (sim y).map fun r => r.ideal f Y

/-- **Conditional encryption.** One can encrypt under the claim `β y = e`, without knowing whether it is true. If it is false, the
ciphertext looks like a dummy. -/
def EncryptsIf (ε : ℝ) (β : In → F2) (sim : In → Law (Run T U X V L)) (dummy : In → Law T) : Prop :=
  ∀ e f Y, Affine f → Oblivious ε fun y => if β y = e then (sim y).map fun r => r.ideal f Y else dummy y

/-! ## Two ciphertexts, of which one is a dummy -/

/-- The run writes into slot `s`, beside a dummy, and gets the longer hidden key `u`. -/
def Run.inSlot (r : Run T U X V L) (dummies : F2 → T) (s : F2) (u : U') : Run (F2 → T) U' X V L :=
  ⟨u, r.x, fun m => Function.update dummies s (r.put m)⟩

omit [Module F2 L] [AddCommGroup U] in
theorem Run.Valid.inSlot {r : Run T U X V L} {D : Decrypt T U X S V L} {side : S} (h : r.Valid D side) (dummies : F2 → T) (s : F2)
    {u : U'} {D' : Decrypt (F2 → T) U' X S' V L} {side' : S'} (reads : ∀ t, D' (t, u, r.x, side') = D (t s, r.u, r.x, side)) :
    (r.inSlot dummies s u).Valid D' side' := by
  refine ⟨.pi fun b => ?_, ?_, ?_⟩ <;> simp only [Run.inSlot, reads, Function.update_apply, ite_true]
  exacts [.ite _ (fun _ => h.linear) fun _ => .const _, h.message, h.entries]

theorem pi_one_slot (s : F2) (μ : F2 → Law Ω) (dummy : Law Ω) :
    (Law.pi fun b => if s = b then μ b else dummy) = (dummy.iid F2).bind fun t => (μ s).map (Function.update t s) := by
  refine Eq.trans (congrArg _ (funext fun b => ?_)) (Law.pi_update (fun _ => dummy) s (μ s))
  by_cases h : s = b <;> simp [h, Ne.symm]

/-- The simulator for the two ciphertexts under opposite claims. The true value `β` becomes a bit of the hidden key. -/
def either (sim : Law (Run T U X V L)) (dummy : Law T) (β : F2) : Law (Run (F2 → T) (F2 × U) X V L) :=
  (dummy.iid F2).bind fun t => sim.map fun r => r.inSlot t β (β, r.u)

/-- Decrypt the ciphertext that this bit selects. -/
def eitherDecrypt (D : Decrypt T U X S V L) : Decrypt (F2 → T) (F2 × U) X S V L := fun p => D (p.1 p.2.1.1, p.2.1.2, p.2.2)

/-- **A bit that nobody computes becomes part of the hidden key.** -/
theorem EncryptsIf.either {β : In → F2} {sim : In → Law (Run T U X V L)} {dummy : In → Law T} (h : EncryptsIf ε β sim dummy) :
    Encrypts (2 * ε) fun y => either (sim y) (dummy y) (β y) := fun f Y hf =>
  ((Oblivious.pi fun e : F2 => h e (fun u => f (e, u)) Y (((AffineIn.const e).pair (.refl _)).map hf)).congr
    fun y => (pi_one_slot (β y) _ _).trans rfl).mono (by simp)

omit [Module F2 L] [AddCommGroup U] in
theorem either_valid {sim : Law (Run T U X V L)} {D : Decrypt T U X S V L} {side : U → S}
    (valid : ∀ r ∈ sim.support, r.Valid D (side r.u)) (dummy : Law T) (β : F2) :
    ∀ r ∈ (either sim dummy β).support, r.Valid (eitherDecrypt D) (side r.u.2) ∧ r.u.1 = β :=
  always_bind fun t _ => always_map fun r mem => ⟨(valid r mem).inSlot t β fun _ => rfl, rfl⟩

/-- **Two outcomes (Proposition 13.11).** If the two ciphertexts stand in a random order, the bit chooses the message and the
simulator does not depend on the bit. -/
theorem EncryptsIf.twoOutcomes {M : Type} [AddCommGroup M] [Module F2 M] {β : In → F2} {sim : In → Law (Run T U X (M × V) L)}
    {dummy : In → Law T} (h : EncryptsIf ε β sim dummy) (a b : M) (f : F2 × U → V) (Y : X → L) (hf : Affine f) :
    Oblivious (2 * ε) fun y => ((unif F2).bind (Hinting.either (sim y) (dummy y))).map fun r =>
      r.ideal (fun u => (a + β y • b, f u)) Y := by
  have flipped (δ : F2) : EncryptsIf ε (fun y => δ + β y) sim dummy := fun e => by
    simpa only [eq_sub_iff_add_eq'] using h (e - δ)
  refine (Oblivious.bind (unif F2) fun δ _ => (flipped δ).either (fun u => (a + (δ + u.1) • b, f u)) Y (by affine)).congr fun y =>
    Eq.trans (Law.bind_congr _ fun δ => ?_) (bind_shift (β y) fun s => (Hinting.either (sim y) (dummy y) s).map _)
  simp only [Hinting.either, Law.bind_map, Law.map_map, Run.ideal, Run.inSlot, add_add_cancel_left]

/-! ## Sizes -/

variable [Module F2 T] [Module F2 U] [Fintype X] [AddCommGroup S] [AddCommGroup S'] {D : Decrypt T U X S V L} {w z : ℕ}

/-- Both parts of the hidden key have at most `w` bits. The ciphertext and the circuit that decrypts have size at most `z`. -/
structure Sized (D : Decrypt T U X S V L) (w z : ℕ) : Prop where
  twoSided : dim U ≤ w
  oneSided : card X ≤ w
  length : dim T ≤ z
  gates : Ands D z

omit [Module F2 L]

theorem Sized.mono {w' z' : ℕ} (h : Sized D w z) (hw : w ≤ w') (hz : z ≤ z') : Sized D w' z' :=
  ⟨h.twoSided.trans hw, h.oneSided.trans hw, h.length.trans hz, h.gates.mono hz⟩

theorem Sized.either [Finite T] [Finite U] (h : Sized D w z) : Sized (eitherDecrypt D) (w + 1) (3 * z) := by
  obtain ⟨hU, hX, hT, gates⟩ := h
  have slot := ands_select (fun b (t : F2 → T) => t b) (fun p : (F2 → T) × (F2 × U) × (X → F2) × S => p.2.1.1) fun p => p.1
  exact ⟨by simp; omega, by omega, by simp; omega,
    (gates.comp (slot.pair (.affine fun p : _ × (F2 × U) × _ => (p.2.1.2, p.2.2)))).mono (by simp; omega)⟩

/-- Each factor `c` absorbs a small constant. -/
theorem room {c : ℕ} (large : 8 ≤ c) (x : ℕ) :
    8 * x ≤ c * x ∧ 8 * (c * x) ≤ c * (c * x) ∧ 8 * (c * (c * x)) ≤ c ^ 3 * x :=
  ⟨Nat.mul_le_mul_right _ large, Nat.mul_le_mul_right _ large, (Nat.mul_le_mul_right _ large).trans_eq (by ring)⟩

end OneHardCode.Hinting
