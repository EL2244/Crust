import OneHardCode.Hinting.Seal
import OneHardCode.Hinting.Splitting

/-!
# Encrypting under a claim about a polynomial (Section 13.5)

The claim is `φ (Φ y) = e`, for a polynomial `Φ` that may be hard to evaluate and a linear map `φ` to bits. The encryptor is
affine in `y`. The decryptor needs the values of `Φ` at a few points, which are affine functions of `y` and of its hidden key.

The recursion halves the degree. A copy picks a summand `b` of `y` and a half `s`, and encrypts under a claim about this half as
a polynomial in the other summand `y + b`. It shows `v = b + s y`, which hides `s`. If the whole claim is true, then `s` can be
read from whether the copy opens. If it is false, then half of the copies are dummies whatever `s` is. So `s` serves as the key
bit, and the copies can be sealed.

Unlike the paper, we put the points `v` into the hidden key at once, and compute the queries from them.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 𝔽 Var In T U X Q V L Z : Type} [Fintype 𝒦] [Field 𝔽] [Fintype 𝔽] [Module F2 𝔽] [Fintype Var]
  [AddCommGroup L] [Module F2 L] {φ : 𝔽 →+ F2} {a c w z : ℕ} {ε δ : ℝ}

/-- The tools, where the overhead `c` also bounds the size of the field and the length of a point. -/
structure Setting (𝒦 𝔽 Var : Type) [Fintype 𝒦] [Field 𝔽] [Fintype 𝔽] [Module F2 𝔽] [Fintype Var] (c : ℕ) (ε : ℝ) : Prop
    extends Tools 𝒦 c ε where
  field : card 𝔽 ≤ c
  bits : dim 𝔽 ≤ c
  point : dim (Var → 𝔽) ≤ c

section
variable [AddCommGroup In] [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]

/-- Conditional encryption that stays secure if the two-sided part of the hidden key is shown. That part has the law `seen`,
whatever the input is. -/
structure EncryptsOpenlyIf (ε : ℝ) (β : In → F2) (sim : In → Law (Run T U X V L)) (seen : Law U) (dummy : Law T) : Prop where
  shown : ∀ y, (sim y).map Run.u = seen
  hides : ∀ e f Y, Affine f →
    Oblivious ε fun y => if β y = e then (sim y).map fun r => (r.u, r.ideal f Y) else seen.prod dummy

theorem EncryptsOpenlyIf.mono {β : In → F2} {sim : In → Law (Run T U X V L)} {seen : Law U} {dummy : Law T}
    (h : EncryptsOpenlyIf ε β sim seen dummy) (le : ε ≤ δ) : EncryptsOpenlyIf δ β sim seen dummy :=
  ⟨h.shown, fun e f Y hf => (h.hides e f Y hf).mono le⟩

end

/-- A *lock* is a conditional encryption for all polynomials of degree `d`, with one decryptor that asks for at most `w` of their
values. -/
inductive PublicLock (φ : 𝔽 →+ F2) (Var V L : Type) [AddCommGroup V] [AddCommGroup L] [Module F2 L] (d w z : ℕ) (ε : ℝ) : Prop
  | intro (T U X Q : Type) [AddCommGroup T] [Module F2 T] [Finite T] [AddCommGroup U] [Module F2 U] [Finite U]
    [Fintype X] [Fintype Q] (D : Decrypt T U X (Q → 𝔽) V L) (point : (Var → 𝔽) × U → Q → Var → 𝔽) (seen : Law U) (dummy : Law T)
    (sized : Sized D w z) (few : card Q ≤ w) (linear : Affine point)
    (secure : ∀ Φ : (Var → 𝔽) → 𝔽, Poly d Φ → ∃ sim : (Var → 𝔽) → Law (Run T U X V L),
      (∀ y, ∀ r ∈ (sim y).support, r.Valid D fun q => Φ (point (y, r.u) q)) ∧
      EncryptsOpenlyIf ε (fun y => φ (Φ y)) sim seen dummy)

omit [Fintype 𝔽] [Module F2 𝔽] [Fintype Var] in
theorem affineIn_mix {Ω A : Type} [AddCommGroup A] {σ : Ω → A} {b b' : Ω → Var → 𝔽} (s : F2) (θ : 𝔽) (h : AffineIn σ b)
    (h' : AffineIn σ b') : AffineIn σ fun x => mix s θ (b x) (b' x) :=
  .ite _ (fun _ => h.add (h'.additive (θ • ·) (smul_add θ))) fun _ => h'.add (h.additive (θ • ·) (smul_add θ))

namespace PublicLock
variable (ω : F2 → 𝔽 → 𝔽) {point : (Var → 𝔽) × U → Q → Var → 𝔽}

/-! ## Decrypting a copy -/

/-- A copy asks for the first half, and for the queries of both halves. Its hidden key is `(v, δ, u)`. -/
def queries (point : (Var → 𝔽) × U → Q → Var → 𝔽) (y : Var → 𝔽) (u : (Var → 𝔽) × F2 × U) (q : 𝔽 × Option (F2 × Q)) : Var → 𝔽 :=
  q.2.elim (mix 0 q.1 u.1 (y + u.1)) fun p => mix p.1 q.1 (u.1 + p.1 • y) (point (y + (u.1 + p.1 • y), u.2.2) p.2)

omit [Fintype 𝔽] [Fintype Var] in
theorem affine_queries [AddCommGroup U] (linear : Affine point) (q : 𝔽 × Option (F2 × Q)) :
    Affine fun p : (Var → 𝔽) × (Var → 𝔽) × F2 × U => queries point p.1 p.2 q := by
  rcases q with ⟨θ, _ | q⟩ <;> dsimp only [queries, Option.elim] <;> apply affineIn_mix <;> affine

variable (φ) in
/-- The half `s`, computed from the error in `δ` and from whether the copy opens. -/
def keyBit (p : ((Var → 𝔽) × F2 × U) × (Option X → F2) × (𝔽 × Option (F2 × Q) → 𝔽)) : F2 :=
  p.1.2.1 + φ (∑ θ, ω 0 θ * p.2.2 (θ, none)) + p.2.1 none + 1

variable (φ) in
/-- The message of the inner ciphertext is one more entry of the table. -/
def decrypt (D : Decrypt T U X (Q → 𝔽) L L) :
    Decrypt (T × V) ((Var → 𝔽) × F2 × U) (Option X) (𝔽 × Option (F2 × Q) → 𝔽) V L := fun p =>
  let s := keyBit φ ω p.2
  let inner := D (p.1.1, p.2.1.2.2, fun a => p.2.2.1 (some a), fun q => ∑ θ, ω s θ * p.2.2.2 (θ, some (s, q)))
  (p.1.2, fun a => a.elim inner.1 inner.2)

/-- A simulated copy holds a simulated inner ciphertext if `c = s`, and a dummy otherwise. -/
def run (v : Var → 𝔽) (δ c s : F2) (r : Run T U X L L) (dummy : T) : Run (T × V) ((Var → 𝔽) × F2 × U) (Option X) V L :=
  ⟨(v, δ, r.u), fun a => if c = s then a.elim 1 r.x else 0,
    fun m => (if c = s then r.put (m.2 none, fun a => m.2 (some a)) else dummy, m.1)⟩

theorem sized_decrypt [AddCommGroup T] [Module F2 T] [Finite T] [AddCommGroup U] [Module F2 U] [Finite U] [Fintype X] [Fintype Q]
    [AddCommGroup V] [Module F2 V] [Finite V] (h : Setting 𝒦 𝔽 Var c ε) {D : Decrypt T U X (Q → 𝔽) L L} (sized : Sized D w z)
    (few : card Q ≤ w) (pos : 0 < w) (le : w ≤ z) (hV : dim V ≤ z) :
    Sized (decrypt (Var := Var) (V := V) φ ω D) (c ^ 3 * w) (c ^ 3 * z) ∧ card (𝔽 × Option (F2 × Q)) ≤ c ^ 3 * w := by
  obtain ⟨hU, hX, hT, gates⟩ := sized
  have hw := room h.large w
  have hz := room h.large z
  have := h.point.trans (Nat.le_mul_of_pos_right c pos)
  have count : card (𝔽 × Option (F2 × Q)) ≤ 3 * (c * w) := by
    rw [card_prod, mul_left_comm]
    exact Nat.mul_le_mul h.field (by simp; omega)
  refine ⟨⟨by simp only [dim_prod, dim_F2]; omega, by simp only [card_option]; omega, by simp only [dim_prod]; omega, ?_⟩,
    by omega⟩
  let Input := (T × V) × ((Var → 𝔽) × F2 × U) × (Option X → F2) × (𝔽 × Option (F2 × Q) → 𝔽)
  have answers := ands_select (fun s (σ : 𝔽 × Option (F2 × Q) → 𝔽) q => ∑ θ, ω s θ * σ (θ, some (s, q)))
    (fun p : Input => keyBit φ ω p.2) (fun p => p.2.2.2) (hs := by unfold keyBit; affine)
  have inner := answers.share (gates.pre fun p : Input × (Q → 𝔽) => (p.1.1.1, p.1.2.1.2.2, fun a => p.1.2.2.1 (some a), p.2))
  have table (a : Option X) : Affine fun p : Input × L × (X → L) => a.elim p.2.1 p.2.2 := by
    cases a <;> dsimp only [Option.elim] <;> affine
  have all := inner.share (.affine fun p : Input × L × (X → L) => (p.1.1.2, fun a : Option X => a.elim p.2.1 p.2.2))
  refine all.mono ?_
  have := Nat.mul_le_mul (count.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left c le))) h.bits
  rw [dim_fun]
  linarith [hz.1, hz.2.1, hz.2.2, Nat.zero_le z]

/-- The encryptor draws `(b, δ)`, and the simulator draws `(v, c)`. -/
theorem change_coins (y : Var → 𝔽) (g : (Var → 𝔽) → F2) (H : F2 → (Var → 𝔽) → F2 → Law Z) :
    ((unif F2).bind fun s => (unif _).bind fun b => (unif F2).bind fun δ => H s b δ) =
      (unif F2).bind fun c => (unif _).bind fun v => (unif F2).bind fun s => H s (v + s • y) (c + g v) :=
  (Law.bind_congr _ fun s => (bind_shift (s • y) _).symm.trans (Law.bind_congr _ fun v => (bind_shift (g v) _).symm)).trans
    (Draws.third fun _ => Law.bind_comm _ _ _)

/-! ## One copy

For each half `s` and summand `b`, the simulator `sim s b` belongs to the inner lock on the polynomial `half ω Φ s b`. -/

section
variable (φ) (Φ : (Var → 𝔽) → 𝔽) (sim : F2 → (Var → 𝔽) → (Var → 𝔽) → Law (Run T U X L L)) (seen : Law U) (dummy : Law T)

/-- The true value of the first half. The bit `δ` is a blind guess at it, with the error `c`. -/
def firstHalf (y v : Var → 𝔽) : F2 := φ (half ω Φ 0 v (y + v))

/-- The simulator for one copy. -/
def copySim (y : Var → 𝔽) : Law (Run (T × V) ((Var → 𝔽) × F2 × U) (Option X) V L) :=
  (unif F2).bind fun c => (unif _).bind fun v => (unif F2).bind fun s =>
    (sim s (v + s • y) (y + (v + s • y))).bind fun r => dummy.map (run v (c + firstHalf φ ω Φ y v) c s r)

/-- The law of the part of the hidden key that a copy shows. It does not depend on the point. -/
def copySeen : Law ((Var → 𝔽) × F2 × U) := (unif _).bind fun v => (unif F2).bind fun δ => seen.map fun u => (v, δ, u)

theorem copySeen_eq (g : (Var → 𝔽) → F2) : copySeen seen =
    (unif F2).bind fun c => (unif _).bind fun v => (unif F2).bind fun _ => seen.map fun u => (v, c + g v, u) := by
  simp only [Law.bind_const]
  exact (Draws.second fun v => bind_shift (g v) fun δ => seen.map fun u => (v, δ, u)).symm

/-- The decryptor finds the half that the simulator has chosen. -/
theorem keyBit_run (y v : Var → 𝔽) (c s : F2) (r : Run T U X L L) (t : T) :
    letI copy := run (V := V) v (c + firstHalf φ ω Φ y v) c s r t
    keyBit φ ω (copy.u, copy.x, fun q => Φ (queries point y copy.u q)) = s :=
  (by decide : ∀ g c s : F2, c + g + g + (if c = s then 1 else 0) + 1 = s) (firstHalf φ ω Φ y v) c s

variable {φ ω Φ sim seen dummy}

theorem copySim_map_u (shown : ∀ s b y, (sim s b y).map Run.u = seen) (y : Var → 𝔽) :
    (copySim (V := V) φ ω Φ sim dummy y).map Run.u = copySeen seen := by
  simp only [copySim, copySeen_eq seen (firstHalf φ ω Φ y), Law.bind_map]
  refine (unif F2).bind_congr fun c => (unif _).bind_congr fun v => (unif F2).bind_congr fun s => ?_
  rw [← shown s (v + s • y) (y + (v + s • y))]
  simp only [Law.map_map, run]
  rearrange

theorem copySim_valid [AddCommGroup T] [AddCommGroup V] {D : Decrypt T U X (Q → 𝔽) L L}
    (valid : ∀ s b y, ∀ r ∈ (sim s b y).support, r.Valid D fun q => half ω Φ s b (point (y, r.u) q)) (y : Var → 𝔽) :
    ∀ r ∈ (copySim (V := V) φ ω Φ sim dummy y).support, r.Valid (decrypt φ ω D) fun q => Φ (queries point y r.u q) := by
  refine always_bind fun c _ => always_bind fun v _ => always_bind fun s _ => always_bind fun r mem => always_map fun t _ => ?_
  obtain ⟨put, message, entries⟩ := valid _ _ _ r mem
  refine ⟨by dsimp only [run]; affine, fun _ => rfl, fun m a active => ?_⟩
  obtain rfl : c = s := by by_contra ne; simp [run, ne] at active
  simp only [decrypt, keyBit_run]
  simp only [run, ite_true] at active ⊢
  cases a
  exacts [message _, entries _ _ active]

/-- **One copy is weakly sound.** Its inner claim is true if `c = s` under a true claim, and if `c = 0` under a false one. In the
second case, a copy with `c = 1` is a dummy and does not depend on the key bit `s`. -/
theorem copy_weaklySound [AddCommGroup T] [AddCommGroup U] [AddCommGroup V] (splits : Splits Var a ω)
    (inner : ∀ s b, EncryptsOpenlyIf ε (fun y => φ (half ω Φ s b y)) (sim s b) seen dummy)
    (e : F2) (f : (Var → 𝔽) × F2 × U → V) (Y : Option X → L) (hf : Affine f) :
    ∃ μ, WeaklySound ε (fun y => φ (Φ y) = e) (fun y => (copySim φ ω Φ sim dummy y).map fun r =>
      ((r.u, r.ideal f Y), keyBit φ ω (r.u, r.x, fun q => Φ (queries point y r.u q)))) (copySeen seen) μ := by
  let write (y v c s) (p : U × T) := (((v, c + firstHalf φ ω Φ y v, p.1), p.2, f (v, c + firstHalf φ ω Φ y v, p.1)), (s : F2))
  refine ⟨fun y => (unif F2).bind fun c => (unif _).bind fun v => (unif F2).bind fun s =>
    (if c = if φ (Φ y) = e then s else 0 then
      (sim s (v + s • y) (y + (v + s • y))).map fun r => (r.u, r.ideal (fun _ => Y none) fun a => Y (some a))
    else seen.prod dummy).map (write y v c s), ?oblivious, fun y holds => ?complete, fun y fails => ⟨_, rfl, fun d => ?sound⟩,
    fun y => ?visible⟩
  case oblivious =>
    refine (Oblivious.bind (unif F2) fun s _ => .bind (unif _) fun b _ => .bind (unif F2) fun δ _ =>
      (((inner s b).hides (δ + s * (e + 1)) (fun _ => Y none) (fun a => Y (some a)) (.const _)).comap fun y => y + b).map
        fun y p => (((b + s • y, δ, p.1), p.2, f (b + s • y, δ, p.1)), s)).congr
      fun y => (change_coins y (firstHalf φ ω Φ y) _).trans ?_
    simp only [write, firstHalf, splits.claim_iff, add_add_cancel_right]
  case complete =>
    simp only [copySim, Law.bind_map, Law.map_map, keyBit_run, ite_eq_left holds]
    refine Law.bind_congr _ fun c => Law.bind_congr _ fun v => Law.bind_congr _ fun s => ?_
    by_cases same : c = s <;> simp only [run, Run.ideal, same, ite_true, ite_false]
    · simp only [Option.elim, one_smul, Law.map_const]
      rfl
    · rw [← (inner s (v + s • y)).shown (y + (v + s • y))]
      rfl
  case sound =>
    simp only [ite_eq_right fails, one_ne_zero, ite_false, Law.bind_map]
    exact Law.bind_congr _ fun v => bind_shift d fun s => (seen.prod dummy).map (write y v 1 s)
  case visible =>
    simp only [copySeen_eq seen (firstHalf φ ω Φ y), Law.bind_map]
    refine Law.bind_congr _ fun c => Law.bind_congr _ fun v => Law.bind_congr _ fun s => ?_
    by_cases same : c = if φ (Φ y) = e then s else 0
    · rw [ite_eq_left same, ← (inner s (v + s • y)).shown (y + (v + s • y))]
      rfl
    · rw [ite_eq_right same]
      exact congrArg (·.map fun u => (v, c + firstHalf φ ω Φ y v, u)) (seen.prod_map_fst dummy)

end

/-! ## The recursion -/

variable [AddCommGroup V] [Module F2 V] [Finite V]

/-- A constant needs no encryption. -/
theorem constant (hV : dim V ≤ z) (hε : 0 ≤ ε) : PublicLock φ Var V L 0 1 z ε := by
  refine ⟨V, F2, Fin 0, Fin 0, fun p => (p.1, 0), fun _ _ => 0, .pure 0, .pure 0, ⟨by simp, by simp, hV, .of_affine (by affine)⟩,
    by simp, .const _, fun Φ poly => ⟨fun _ => .pure ⟨0, 0, fun m => m.1⟩, fun _ r mem => ?_, fun _ => rfl, fun e f Y _ => ?_⟩⟩
  · obtain rfl : r = _ := by simpa using mem
    exact ⟨(AffineIn.refl _).fst, fun _ => rfl, fun _ a => a.elim0⟩
  · refine ((Oblivious.pure fun _ : Var → 𝔽 => ((0 : F2), if φ (Φ 0) = e then f 0 else 0)).congr fun y => ?_).mono hε
    rw [poly.eq_const rfl y 0]
    split_ifs <;> rfl

/-- **Doubling the degree:** seal many copies, each of which uses the inner lock on one half of the polynomial. -/
theorem double (h : Setting 𝒦 𝔽 Var c ε) (large : 2 * a + 1 < card 𝔽) (pos : 0 < w) (le : w ≤ z) (hV : dim V ≤ z)
    (inner : PublicLock φ Var L L a w z (z * ε)) :
    PublicLock φ Var V L (2 * a + 1) (c ^ 3 * (c ^ 3 * w)) (c ^ 3 * (c ^ 3 * z)) ((c ^ 3 * (c ^ 3 * z) : ℕ) * ε) := by
  obtain ⟨ω, splits⟩ := exists_splits Var large
  obtain ⟨T, U, X, Q, D, point, seen, dummy, sized, few, linear, secure⟩ := inner
  obtain ⟨sized, few⟩ := sized_decrypt (φ := φ) ω h sized few pos le hV
  have grows : z ≤ c ^ 3 * z := by have := room h.large z; omega
  obtain ⟨T', _, _, C, sized, error⟩ := h.seal (keyBit φ ω) sized (by unfold keyBit; affine) (by omega) (by omega)
  refine ⟨T', _, _, _, sealedDecrypt C (decrypt φ ω D) (keyBit φ ω), fun p q => queries point p.1 (p.2 q.1) q.2,
    (copySeen seen).iid _, C.dummy, sized, h.card_copies few, affine_copies (query := queries point) (affine_queries linear),
    fun Φ poly => ?_⟩
  choose sim valid inner using fun s b => secure _ (splits.degree Φ poly s b)
  replace inner (s b) := (inner s b).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 grows) h.nonneg)
  let side (y u q) := Φ (queries point y u q)
  refine ⟨fun y => sealedSim C (keyBit φ ω) (copySim φ ω Φ sim dummy y) (side y),
    fun y => sealedSim_valid C (keyBit φ ω) (side := side y) (copySim_valid valid y), fun y => ?_, fun e f Y hf => ?_⟩
  · rw [sealedSim_map_u, copySim_map_u fun s b => (inner s b).shown]
  · exact (amplify C (keyBit φ ω) (sim := copySim φ ω Φ sim dummy) (side := side) (fun u => u)
      (copy_weaklySound splits inner e) f Y hf).mono error

end PublicLock

/-- **Lemma 13.8.** After `i` doublings the degree is `2 ^ i - 1`, and the cost is `c ^ O(i)`. -/
theorem Setting.publicLock [Finite L] {m : ℕ} (h : Setting 𝒦 𝔽 Var c ε) (φ : 𝔽 →+ F2) (pos : 0 < m) (hL : dim L ≤ m) (i : ℕ)
    (large : 2 ^ i ≤ card 𝔽) (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] (hV : dim V ≤ m) :
    PublicLock φ Var V L (2 ^ i - 1) (c ^ (6 * i)) (c ^ (6 * i) * m) ((c ^ (6 * i) * m : ℕ) * ε) := by
  induction i generalizing V with
  | zero => exact .constant (by simpa using hV) (mul_nonneg (by positivity) h.nonneg)
  | succ i ih =>
    have one := i.two_pow_pos
    have hc : 0 < c := by have := h.large; omega
    have next := (ih (by omega) L hL).double h (by omega) (by positivity) (Nat.le_mul_of_pos_right _ pos)
      (hV.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rwa [show 2 * (2 ^ i - 1) + 1 = 2 ^ (i + 1) - 1 by omega, show c ^ 3 * (c ^ 3 * c ^ (6 * i)) = c ^ (6 * (i + 1)) by ring,
      show c ^ 3 * (c ^ 3 * (c ^ (6 * i) * m)) = c ^ (6 * (i + 1)) * m by ring] at next

end OneHardCode.Hinting
