import OneHardCode.Garbling.Cover
import OneHardCode.Garbling.Sealed
import OneHardCode.Garbling.Hint

/-!
# Covering the input wires, even for someone who knows the input

Make the cover from sealed pads, with one key for each bit `i` of the input and each value `β`. At the true input only the pads
with `β = xᵢ` count. Their keys are encrypted under the input itself, so programs can cancel them. The keys of the other pads
appear nowhere, and those pads make the cover uniform up to its value at the true input.

These are the "labelled pairs" in the proof of Lemma 15.10. The keys of sealed pads serve as the labels, so that no pseudorandom
function is needed.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P H L K K' J V : Type} [AddCommGroup V] [Module F2 V] {noise : Set V} {t k a c : ℕ} {ε : ℝ}

/-! ## The programs that cancel the active pads -/

/-- What the program for the pad `((i, β), B)` reads: the bit `[xᵢ = β]`, the variables of `B`, and the whole input. -/
def guardedView (j : (K × F2) × Monomial K t) (x : K → F2) : Unit ⊕ Fin t ⊕ K → F2 :=
  Sum.elim (fun _ => x j.1.1 + j.1.2 + 1) (Sum.elim (factors j.2 x) x)

theorem guardedView_affine (j : (K × F2) × Monomial K t) : Affine (guardedView j) := by
  have := factors_affine j.2
  unfold guardedView
  affine

/-- If its pad counts, the program decrypts a label with the input, and uses the label as the key that reopens the pad. -/
def cancelPad (reopen : P → Str k → V) (stream : H → (K → F2) → Str k) (p : P × H × Str k) (y : Unit ⊕ Fin t ⊕ K → F2) : V :=
  (y (.inl ()) * ∏ j, y (.inr (.inl j))) • reopen p.1 (stream p.2.1 (fun i => y (.inr (.inr i))) + p.2.2)

theorem Computes.cancelPad [AddCommGroup P] [AddCommGroup H] {reopen : P → Str k → V} {stream : H → (K → F2) → Str k}
    (computes : Computes reopen (2 * a) (2 * c)) (bits : ∀ l, Bit (fun x : H × (K → F2) => stream x.1 x.2 l) (2 ^ c) (2 ^ c))
    (ht : t ≤ 2 ^ c) (large : 100 ≤ c) (le : c ≤ a) :
    Computes (cancelPad (t := t) reopen stream) (4 * (2 * a)) (4 * (2 * c)) := by
  have counts : Bit (fun x : (P × H × Str k) × (Unit ⊕ Fin t ⊕ K → F2) => x.2 (.inl ()) * ∏ j, x.2 (.inr (.inl j))) _ _ :=
    (Bit.read (.key _)).mul (.prod _)
  have streams (l) : Bit (fun x : (P × H × Str k) × (Unit ⊕ Fin t ⊕ K → F2) => stream x.1.2.1 (fun i => x.2 (.inr (.inr i))) l)
      (2 ^ c * (2 * 1 + 3)) (2 ^ c * (2 * 1 + 3)) :=
    Program.subst (bits l) (K' := Unit ⊕ Fin t ⊕ K) (data := fun p : P × H × Str k => p.2.1)
      (key := fun x i => x.2 (.inr (.inr i))) (by affine) fun _ => .read (.key _)
  have label (l) := (streams l).add (.read (.data (a := fun p : P × H × Str k => p.2.2 l) (by affine)))
  exact computes.guarded (data := fun p : P × H × Str k => p.1) (K' := Unit ⊕ Fin t ⊕ K)
    (key := fun x => stream x.1.2.1 (fun i => x.2 (.inr (.inr i))) + x.1.2.2) (by affine)
    (counts.mono (by count_bits) (by count_bits)) (fun l => (label l).mono (by count_bits) (by count_bits)) (by omega) (by omega)

/-! ## What is published -/

/-- Keep the samples that count at the input `x`, and take fresh ones for the rest. -/
def refreshIdle {A : Type} (x : K → F2) (θ fresh : K × F2 → A) (q : K × F2) : A := if q.2 ≠ x q.1 then fresh q else θ q

@[simp] theorem refreshIdle_active {A : Type} (x : K → F2) (θ fresh : K × F2 → A) (i : K) :
    refreshIdle x θ fresh (i, x i) = θ (i, x i) := ite_eq_right (not_not.2 rfl)

variable [Fintype K]

/-- Each program gets the text of its pad and the encrypted label of its bit. The pads themselves make the cover. -/
def publish (θ : K × F2 → PadTable (Monomial K t) P V) (labels : K → L) :
    ((K × F2) × Monomial K t → P × L) × (Monomial K (t + 1) → V) :=
  (fun j => ((θ j.1).1 j.2, labels j.1.1), cover fun q => (θ q).2)

section
variable (reopen : P → Str k → V) (stream : H → (K → F2) → Str k) (key : PadTable (Monomial K t) P V → Str k)

/-- The keys of the active pads, encrypted under the input `x` with the coins `h`. -/
def activeKeys (x : K → F2) (h : K → H) (θ : K × F2 → PadTable (Monomial K t) P V) (i : K) : H × Str k :=
  (h i, stream (h i) x + key (θ (i, x i)))

/-- The noise that is left when the active pads are cancelled. -/
def leftOver (x : K → F2) (θ : K × F2 → PadTable (Monomial K t) P V) : V :=
  ∑ j : (K × F2) × Monomial K t,
    ((x j.1.1 + j.1.2 + 1) * monomials x j.2) • ((θ j.1).2 j.2 + reopen ((θ j.1).1 j.2) (key (θ j.1)))

/-- The programs cancel the value of the cover, up to noise that does not depend on the idle pads. -/
theorem cover_add_cancelPad (x : K → F2) (h : K → H) (θ fresh : K × F2 → PadTable (Monomial K t) P V) :
    letI z := publish (refreshIdle x θ fresh) (activeKeys stream key x h θ)
    codeword z.2 (monomials x) + ∑ j, cancelPad reopen stream (z.1 j) (guardedView j x) = leftOver reopen key x θ := by
  simp only [publish, cover_value, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨⟨i, β⟩, B⟩ _ => ?_
  simp only [cancelPad, activeKeys, guardedView, Sum.elim_inl, Sum.elim_inr, prod_factors, add_add_cancel_left, ← F2.ite_eq]
  by_cases e : x i = β
  · subst e
    simp
  · simp [e]

end

variable [AddCommGroup P] [AddCommGroup L] [Finite V] {μ : Law (PadTable (Monomial K t) P V)}

/-- If the labels say nothing, then the cover looks uniform. -/
theorem looksLike_publish [Nonempty K] (hidden : LooksLike ε μ (unif _)) (labels : K → L) :
    LooksLike (card (K × F2) * ε) ((μ.iid (K × F2)).map fun θ => publish θ labels) (unif _) := by
  have all := LooksLike.pi (μ := μ) (σ := fun _ θ => θ.1) (X := fun _ θ => θ.2) fun _ : K × F2 => hidden
  rw [← unif_fun] at all
  have linear : Affine (cover : (K × F2 → Monomial K t → V) → _) := (AffineIn.refl _).additive cover cover_add
  exact (all.map (fun texts (j : (K × F2) × Monomial K t) => (texts j.1 j.2, labels j.1.1)) cover (by affine) linear).congr rfl
    (law_onto cover_onto linear)

/-- With the active pads fixed, the idle pads and a uniform constant make the cover look uniform. -/
theorem looksLike_publish_idle (hidden : LooksLike ε μ (unif _)) (labels : K → L) (x : K → F2)
    (θ : K × F2 → PadTable (Monomial K t) P V) :
    LooksLike (2 * (card (K × F2) * ε)) (((μ.iid (K × F2)).map fun fresh => publish (refreshIdle x θ fresh) labels).bind
      fun z => law fun w : V => (z.1, z.2 + constant w)) (unif _) := by
  have all := LooksLike.pi (μ := μ) (σ := fun _ θ => θ.1) (X := fun _ θ => θ.2) fun _ : K × F2 => hidden
  rw [← unif_fun] at all
  have constants := constant_affine (K := K) (V := V) (t := t + 1)
  let complete (z : (K × F2 → Monomial K t → V) × V) := cover (refreshIdle x (fun q => (θ q).2) z.1) + constant z.2
  have linear : Affine complete := by unfold complete refreshIdle; affine [cover_add]
  have onto : Function.Surjective complete := fun C => by
    obtain ⟨U, w, idle, e⟩ := cover_onto_up_to_constant x (C + cover fun q => (θ q).2)
    have same : refreshIdle x (fun q => (θ q).2) (fun q => U q + (θ q).2) = U + fun q => (θ q).2 :=
      funext fun ⟨i, β⟩ => by by_cases e : β = x i <;> simp [refreshIdle, e, idle]
    exact ⟨(fun q => U q + (θ q).2, w), by simp only [complete, same]; rw [cover_add, add_right_comm, e, add_add_cancel_right]⟩
  refine ((LooksLike.with_coin (X := fun (fresh : K × F2 → PadTable _ P V) _ q => (fresh q).2) (fun _ => all) (unif V)).map
    (fun texts (j : (K × F2) × Monomial K t) => (refreshIdle x (fun q => (θ q).1) texts j.1 j.2, labels j.1.1))
    complete (by unfold refreshIdle; affine) linear).congr ?_ (by rw [unif_prod_unif]; exact law_onto onto linear)
  nest
  unfold complete publish refreshIdle
  simp only [apply_ite Prod.fst, apply_ite Prod.snd]

/-! ## The random input -/

/-- A random input, with public data for the programs and a cover that they cancel. It is drawn in two stages. The first, `known`,
determines the input and the noise, and is what the final relation may give away. -/
structure Inputs [Fintype J] (noise : Set V) (f : P → (K' → F2) → V) (view : J → (K → F2) → K' → F2) (t : ℕ) (δ : ℝ) :
    Type 1 where
  Known : Type
  known : Law Known
  key : Known → K → F2
  error : Known → V
  data : Known → Law ((J → P) × (Monomial K t → V))
  small : ∀ b ∈ known.support, SumOf noise (card J) (error b)
  cancels : ∀ b, ∀ z ∈ (data b).support, codeword z.2 (monomials (key b)) + ∑ j, f (z.1 j) (view j (key b)) = error b
  /-- To someone who does not know the input, the cover looks uniform. -/
  without_key : LooksLike δ (known.bind data) (unif _)
  /-- To someone who does, it looks uniform once a uniform constant is added. -/
  with_key : ∀ b, LooksLike δ ((data b).bind fun z => law fun w : V => (z.1, z.2 + constant w)) (unif _)

/-- Sealed pads and a cipher for selected labels give such an input. -/
theorem exists_inputs [Nonempty K] (pads : Sealed noise (Monomial K t) k (2 * a) (2 * c) ε) (hint : HidesSelectedLabels K k c ε)
    (hK : card K ≤ 2 ^ c) (ht : t ≤ 2 ^ c) (large : 100 ≤ c) (le : c ≤ a) :
    ∃ (P : Type) (_ : AddCommGroup P) (f : P → (Unit ⊕ Fin t ⊕ K → F2) → V), Computes f (4 * (2 * a)) (4 * (2 * c)) ∧
      Nonempty (Inputs noise f guardedView (t + 1) (2 ^ (3 * a) * ε)) := by
  obtain ⟨P, _, reopen, μ, key, computes, hidden, correct⟩ := pads
  obtain ⟨H, _, stream, keys, coins, dummy, bits, hides⟩ := hint
  have nonneg := hidden.nonneg
  have tables : card (K × F2) ≤ 2 ^ (2 * a) := by rw [card_prod, ZMod.card]; count_bits
  refine ⟨P × H × Str k, inferInstance, _, computes.cancelPad bits ht large le, ⟨{
    Known := (K → F2) × (K → H) × (K × F2 → PadTable (Monomial K t) P V)
    known := keys.prod (coins.prod (μ.iid _))
    key := fun b => b.1
    error := fun b => leftOver reopen key b.1 b.2.2
    data := fun b => (μ.iid _).map fun fresh => publish (refreshIdle b.1 b.2.2 fresh) (activeKeys stream key b.1 b.2.1 b.2.2)
    small := fun b drawn => ?small
    cancels := fun b z drawn => ?cancels
    without_key := ?without_key
    with_key := fun b => (looksLike_publish_idle hidden _ b.1 b.2.2).mono (by count_bits) }⟩⟩
  case small =>
    have tables := Law.mem_support_pi.1 (Law.mem_support_prod.1 (Law.mem_support_prod.1 drawn).2).2
    exact (SumOf.sum_univ fun j : (K × F2) × Monomial K t => (SumOf.of_mem (correct _ (tables j.1) j.2)).smul _).mono (by omega)
  case cancels =>
    obtain ⟨fresh, -, rfl⟩ := Law.mem_support_map.1 drawn
    exact cover_add_cancelPad reopen stream key b.1 b.2.1 b.2.2 fresh
  case without_key =>
    -- First the encrypted keys are replaced by a dummy, and then all pads by uniform ones.
    have labels := Near.bind (μ.iid (K × F2)) fun θ _ => (hides fun q => key (θ q)).map (publish θ) (by unfold publish; affine)
    refine ((LooksLike.bind dummy (looksLike_publish hidden)).of_near (labels.congr ?_ (by reorder))).mono (by count_bits)
    refine Eq.trans (b := keys.bind fun x => coins.bind fun h => (μ.iid _).map fun θ => publish θ (activeKeys stream key x h θ))
      (by reorder) ?_
    nest
    refine keys.bind_congr fun x => coins.bind_congr fun h => ?_
    conv_lhs => rw [Law.iid, ← Law.pi_resample (fun _ => μ) fun q : K × F2 => q.2 ≠ x q.1]
    nest
    refine Law.bind_congr _ fun θ => Law.map_congr _ fun fresh => congrArg _ (funext fun i => ?_)
    simp [activeKeys]

end OneHardCode.Planting
