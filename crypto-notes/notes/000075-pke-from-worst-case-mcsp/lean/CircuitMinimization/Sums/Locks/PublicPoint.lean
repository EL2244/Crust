import CircuitMinimization.Sums.Locks.Envelope
import CircuitMinimization.Sums.Locks.Splitting

/-! # Encrypting under a claim about a point that the encryptor does not know

A conditional ciphertext for the claim that a bit of Φ at the point z is e can be opened if the claim is true, and looks like a dummy if
it is false. The encryptor does not know z. It can still choose a side s and the vector bₛ, and thereby one of the two summands of Φ,
which has half the degree. It encrypts recursively under the claim for that summand, in many copies. A bit of the witness says whether
the claim of a copy is true. From this bit and a few values of Φ the decoder recovers the copy's bit of the key, so it opens the envelope.

The values of Φ are taken at points that reveal z, whence the name. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Locks
open Pke Finset
open Pke.Kdm (Str)

variable (C : Cipher) {h : ℕ} {K : BinField h} (σ : Type) [Fintype σ] (φ : K →+ F2)

/-- Conditional ciphertexts for polynomials of degree below d. The nodes of the recursion are indexed by X. Each has a bit of the witness
with its label, a side s and a vector b = w + s z. The encryptor uses only b, and the questions of the decoder, which are indexed by I,
depend only on z and w. -/
structure PublicPoint (A : Str) (d cost queries : ℕ) : Type 1 where
  Ct : Str
  (X I : Type)
  [finX : Fintype X] [finI : Fintype I]
  Ω : Coins
  side : Ω → X → F2
  query : I → (K × (σ → K)) × (X → σ → K) → K × (σ → K)
  enc : (Φ : (σ → K) → K) → (e : F2) → (Y : X → C.Key) → (b : X → σ → K) → Ω → A × (K × (σ → K)) → Ct
  dummy : Ω → Ct
  dec : Ct × (X → F2) × (I → F2) → A × (X → C.Key)
  query_affine : ∀ i, IsAffine (query i)
  affine : ∀ Φ e Y b ω, IsAffine (enc Φ e Y b ω)
  secure : ∀ Φ, DegLT Φ d → ∀ (z : K × (σ → K)) (w : X → σ → K), ∃ (x : Ω → X → F2) (write : Ω → A × (X → C.Key) → Ct),
    (∀ ω a (Y : X → C.Key), dec (write ω (a, fun n => when (x ω n) (Y n)), x ω, fun i => oracle φ Φ (query i (z, w))) =
      (a, fun n => when (x ω n) (Y n))) ∧
    ∀ e a Y, C.Near cost (law fun ω => enc Φ e Y (fun n => w n + when (side ω n) z.2) ω (a, z))
      (law fun ω => if e = oracle φ Φ z then write ω (a, fun n => when (x ω n) (Y n)) else dummy ω)
  short : len Ct ≤ cost
  few_bits : Fintype.card X ≤ cost
  few_queries : Fintype.card I ≤ queries
  circuit : HasCirc dec cost

attribute [instance] PublicPoint.finX PublicPoint.finI

/-- If Φ is constant, then the error in the claim is affine in z, and a uniform multiple of it masks the message. -/
theorem PublicPoint.constant (A : Str) {n : ℕ} (short : len A ≤ n) : Nonempty (PublicPoint C σ φ A 1 n 1) := by
  refine ⟨{
    Ct := A, X := Fin 0, I := Fin 0, Ω := .of A
    side := fun _ _ => 0
    query := fun _ p => p.1
    enc := fun Φ e _ _ (ω : A) p => p.1 + when (e + φ (p.2.1 * Φ 0)) ω
    dummy := fun ω => ω
    dec := fun p => (p.1, 0)
    query_affine := fun _ => IsAffine.id.fst
    affine := fun Φ e _ _ (ω : A) => ?_
    secure := fun Φ low z _ => ⟨fun _ _ => 0, fun _ m => m.1, fun _ _ _ => Prod.ext rfl (funext fun n => n.elim0), fun e a _ => ?_⟩
    short := short
    few_bits := by simp
    few_queries := by simp
    circuit := (IsProj.id.fst.prodMk (.const _)).hasCirc }⟩
  · have value : IsAffine fun γ : K => φ (γ * Φ 0) := .of_additive fun _ _ => by rw [add_mul, map_add]
    exact IsAffine.id.fst.add ((IsAffine.of_F2 fun v => when (e + v) ω).comp (value.comp IsAffine.id.snd.fst))
  · have value : φ (z.1 * Φ 0) = oracle φ Φ z := by rw [oracle, low.eq_of_one 0 z.2]
    refine .of_eq ?_
    simp only [value]
    by_cases claim : e = oracle φ Φ z
    · simp [claim, LinearBits.add_self]
    · simp only [ite_eq_right claim, F2.add_eq_one_iff.2 claim, when_one]
      exact (law_add_left a).trans law_id.symm

namespace PublicPoint
variable {C σ φ} {A : Str} {d n q e : ℕ} (S : PublicPoint C σ φ (.of C.Key) d n q) (sp : Splitting K σ d)
  (E : Envelope C (F2 × S.Ct) A S.Ω e)

/-- For each copy the decoder asks for summand 0, and for all that the copy needs to know about either summand. -/
abbrev Question : Type := Copy C × Option (F2 × S.I) × K

def question (i : S.Question) (p : (K × (σ → K)) × (Copy C × Option S.X → σ → K)) : K × (σ → K) :=
  i.2.1.elim (sp.query 0 i.2.2 (p.2 (i.1, none)) p.1) fun k =>
    sp.query k.1 i.2.2 (p.2 (i.1, none) + when k.1 p.1.2) (S.query k.2 (p.1, fun n => p.2 (i.1, some n)))

theorem isAffine_question (i : S.Question) : IsAffine (S.question sp i) := by
  obtain ⟨t, _ | ⟨s, i⟩, θ⟩ := i
  · exact sp.isAffine_query 0 θ (by fun_prop) IsAffine.id.fst
  · refine sp.isAffine_query s θ (.add (by fun_prop) ?_) ((S.query_affine i).comp (by fun_prop))
    rcases F2.eq_zero_or_one s with rfl | rfl <;> simp only [when_zero, when_one] <;> fun_prop

/-- Opening one copy, given its payload, its part of the witness, its bit of the key, and the answers for both sides. -/
def openCopy (p : F2 × S.Ct) (x : Option S.X → F2) (κ : F2) (answer : F2 → S.I → F2) : Option S.X → C.Key :=
  let m := S.dec (p.2, fun n => x (some n), answer (κ + p.1))
  when (x none) fun o => o.elim m.1 m.2

def keyBits (x : Copy C × Option S.X → F2) (answer : Copy C → Option (F2 × S.I) → F2) (t : Copy C) : F2 :=
  x (t, none) + answer t none + 1

def decode (c : E.Ct) (x : Copy C × Option S.X → F2) (answer : Copy C → Option (F2 × S.I) → F2) :
    A × (Copy C × Option S.X → C.Key) :=
  let m := E.dec (S.keyBits x answer, c)
  (m.2, fun n => S.openCopy (m.1 n.1) (fun o => x (n.1, o)) (S.keyBits x answer n.1) (fun s i => answer n.1 (some (s, i))) n.2)

theorem hasCirc_openCopy {α : Type} [Bits α] {p : α → F2 × S.Ct} {x : α → Option S.X → F2} {κ : α → F2} {answer : α → F2 → S.I → F2}
    (hp : IsProj p) (hx : IsProj x) (hκ : IsProj κ) (ha : IsProj answer) :
    HasCirc (fun a => S.openCopy (p a) (x a) (κ a) (answer a)) (n + 4 * q + 3 + 3 * ((n + 1) * C.lam)) := by
  have chosen := HasCirc.lookup (ha.hasCirc (s := 0)) (hκ.op (· + ·) hp.fst)
  have inner := S.circuit.comp ((hp.snd.hasCirc (s := 0)).prodMk
    ((IsProj.hasCirc (s := 0) (f := fun a n => x a (some n)) (by fun_prop)).prodMk chosen))
  have labels : IsProj fun (m : C.Key × (S.X → C.Key)) (o : Option S.X) => o.elim m.1 m.2 := by fun_prop
  refine (HasCirc.ite (IsProj.hasCirc (s := 0) (f := fun a => x a none) (by fun_prop)) (labels.comp_circ inner)
    ((IsProj.const 0).hasCirc (s := 0))).mono ?_
  have := Nat.mul_le_mul_right C.lam (Nat.add_le_add_right S.few_bits 1)
  have := S.few_queries
  simp only [len_fun, len_F2, ZMod.card, Fintype.card_option, Fintype.card_fin, mul_one]
  omega

theorem hasCirc_decode {M : ℕ} (large : C.t ≤ M) (pos : 0 < n) (few : q ≤ n) (cheap : e ≤ M ^ 5 * n) :
    HasCirc (fun p : E.Ct × _ × _ => S.decode E p.1 p.2.1 p.2.2) (M ^ 6 * n) := by
  have lam := C.lam_le.trans large
  let In := E.Ct × (Copy C × Option S.X → F2) × (Copy C → Option (F2 × S.I) → F2)
  have key : HasCirc (fun p : In => S.keyBits p.2.1 p.2.2) _ := .pi_const fun t =>
    IsProj.op (· + · + 1) (f := fun p : In => p.2.1 (t, none)) (g := fun p : In => p.2.2 t none) (by fun_prop) (by fun_prop)
  have contents := key.prodMk (E.circuit.comp (key.prodMk (IsProj.id.fst.hasCirc (s := 0))))
  have copies : HasCirc (fun (p : In × (Copy C → F2) × (Copy C → F2 × S.Ct) × A) (t : Copy C) =>
      S.openCopy (p.2.2.1 t) (fun o => p.1.2.1 (t, o)) (p.2.1 t) fun s i => p.1.2.2 t (some (s, i))) _ :=
    .pi_const fun t => S.hasCirc_openCopy (by fun_prop) (by unfold In; fun_prop) (by fun_prop) (by unfold In; fun_prop)
  have flatten : IsProj fun (Λ : Copy C → Option S.X → C.Key) (n : Copy C × Option S.X) => Λ n.1 n.2 := by fun_prop
  refine (contents.share ((IsProj.id.snd.snd.snd.hasCirc (s := 0)).prodMk (flatten.comp_circ copies))).mono ?_
  have : M ^ 5 * n + 2 * (C.lam * C.lam) + C.lam * C.lam * (n + 4 * q + 3 + 3 * ((n + 1) * C.lam)) ≤ M ^ 6 * n := by
    monomial_bound (C.long_keys.trans lam)
  simp only [Fintype.card_prod, Fintype.card_fin]
  omega

end PublicPoint

variable {C σ φ} in
/-- **Doubling the degree** multiplies the cost and the number of questions by small factors. -/
theorem PublicPoint.double {A : Str} {d n q : ℕ} (S : PublicPoint C σ φ (.of C.Key) d n q) (sp : Splitting K σ d)
    (pos : 0 < q) (few : q ≤ n) (short : len A ≤ n) :
    Nonempty (PublicPoint C σ φ A (2 * d) ((C.t * 2 ^ h) ^ 7 * n) ((C.lam * 2 ^ h) ^ 4 * q)) := by
  have keys := C.long_keys
  have large : C.t ≤ C.t * 2 ^ h := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)
  have field : Fintype.card K ≤ C.t * 2 ^ h := K.card.trans_le (Nat.le_mul_of_pos_left _ (by have := C.lam_le; omega))
  generalize C.t * 2 ^ h = M at large field ⊢
  have lam := C.lam_le.trans large
  have n_pos : 0 < n := pos.trans_le few
  obtain ⟨E⟩ : Nonempty (Envelope C (F2 × S.Ct) A S.Ω _) := envelope C (.of (F2 × S.Ct)) A S.Ω (n := 2 * n) large (by omega)
    (by have := S.short; rw [len_prod, len_F2]; omega) (by omega)
  have cheap : M ^ 4 * (2 * n) ≤ M ^ 5 * n := by monomial_bound (keys.trans lam)
  refine ⟨{
    Ct := E.Ct, X := Copy C × Option S.X, I := S.Question, Ω := E.Ξ
    -- The side of a copy is the sum of its bit of the key and its coin r.
    side := fun ξ n => n.2.elim (E.keyBit ξ n.1 + (E.coins ξ n.1).1) (S.side (E.coins ξ n.1).2)
    query := S.question sp
    enc := fun Φ e Y b ξ p => E.enc ξ (fun t => ((E.coins ξ t).1,
      S.enc (summand sp.weight (E.keyBit ξ t + (E.coins ξ t).1) Φ (b (t, none)))
        ((E.coins ξ t).1 + (E.keyBit ξ t + (E.coins ξ t).1) * (e + 1)) (fun n => Y (t, some n)) (fun n => b (t, some n))
        (E.coins ξ t).2 (Y (t, none), p.2)), p.1)
    dummy := fun ξ => E.enc ξ 0
    dec := fun p => S.decode E p.1 p.2.1 fun t o => ∑ θ, p.2.2 (t, o, θ)
    query_affine := S.isAffine_question sp
    affine := fun Φ e Y b ξ => (E.affine ξ).comp (.prodMk (.pi fun t => (IsAffine.const _).prodMk
      ((S.affine _ _ _ _ _).comp ((IsAffine.const _).prodMk IsAffine.id.snd))) IsAffine.id.fst)
    secure := fun Φ low z w => ?_
    short := E.short.trans (by monomial_bound (keys.trans lam))
    few_bits := ?_, few_queries := ?_, circuit := ?_ }⟩
  · choose x write opens near using fun (t : Copy C) (s : F2) =>
      S.secure _ (sp.low low s (w (t, none) + when s z.2)) z fun n => w (t, some n)
    -- If the whole claim is true, then the claim of a copy is true just when its bit of the key is v.
    obtain ⟨v, hv⟩ : ∃ v : Copy C → F2, ∀ t, oracle φ (summand sp.weight 0 Φ (w (t, none))) z = v t := ⟨_, fun _ => rfl⟩
    refine ⟨fun ξ n => if E.keyBit ξ n.1 = v n.1 then n.2.elim 1 (x n.1 (E.keyBit ξ n.1 + (E.coins ξ n.1).1) (E.coins ξ n.1).2) else 0,
      fun ξ m => E.enc ξ (fun t => ((E.coins ξ t).1, if E.keyBit ξ t = v t then
        write t (E.keyBit ξ t + (E.coins ξ t).1) (E.coins ξ t).2 (m.2 (t, none), fun n => m.2 (t, some n))
        else S.dummy (E.coins ξ t).2), m.1), fun ξ a Y => ?_, fun e a Y => ?_⟩
    · have recover (κ v : F2) : (if κ = v then 1 else 0) + v + 1 = κ := by decide +revert
      unfold decode keyBits
      simp only [question, Option.elim_none, Option.elim_some, sp.sum_query, hv, recover, E.correct]
      refine Prod.ext rfl (funext fun ⟨t, o⟩ => ?_)
      by_cases consistent : E.keyBit ξ t = v t
      · simp only [openCopy, ite_eq_left consistent, Option.elim_none, Option.elim_some, when_one, opens]
        cases o <;> simp
      · simp [openCopy, consistent]
    · -- Replace every copy by its simulation or its dummy.
      have first := E.replace (n := n) _ _ a fun t κ => Indist.law_prod (Ξ := F2) (Ω := S.Ω) (Ω' := S.Ω)
        (X := fun c => (c.1, S.enc (summand sp.weight (κ + c.1) Φ (w (t, none) + when (κ + c.1) z.2)) (c.1 + (κ + c.1) * (e + 1))
          (fun n => Y (t, some n)) (fun n => w (t, some n) + when (S.side c.2 n) z.2) c.2 (Y (t, none), z)))
        (Y := fun c => (c.1, if c.1 + v t = if e = oracle φ Φ z then κ + c.1 else 0 then
          write t (κ + c.1) c.2 (Y (t, none), fun n => when (x t (κ + c.1) c.2 n) (Y (t, some n))) else S.dummy c.2)) fun r => by
        have := Indist.map_shift (near t (κ + r) (r + (κ + r) * (e + 1)) (Y (t, none)) fun n => Y (t, some n))
          ((IsShift.const r).prodMk .id)
        simpa only [law_map, sp.claim_iff φ low, hv] using this
      refine (first.trans (m := M ^ 4 * (2 * n)) ?_).mono (by monomial_bound (keys.trans lam))
      by_cases claim : e = oracle φ Φ z
      · have consistent (r v κ : F2) : r + v = κ + r ↔ κ = v := by decide +revert
        simp only [ite_eq_left claim, consistent]
        refine .of_eq (law_congr fun ξ => congrArg (fun p => E.enc ξ (p, a)) (funext fun t => ?_))
        by_cases same : E.keyBit ξ t = v t <;> simp [same]
      · simp only [ite_eq_right claim]
        refine E.hides (fun t κ c => (c.1, if c.1 + v t = 0 then
          write t (κ + c.1) c.2 (Y (t, none), fun n => when (x t (κ + c.1) c.2 n) (Y (t, some n))) else S.dummy c.2)) a
          fun t ω => ⟨1 + v t, (1 + v t, S.dummy ω), fun κ => ?_⟩
        simp only [LinearBits.add_add_cancel_right, one_ne_zero, ite_false]
  · have := S.few_bits
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    monomial_bound (keys.trans lam)
  · have := S.few_queries
    have lam' : C.lam ≤ C.lam * 2 ^ h := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)
    have field' : Fintype.card K ≤ C.lam * 2 ^ h := K.card.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    generalize C.lam * 2 ^ h = N at lam' field' ⊢
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, ZMod.card]
    monomial_bound (keys.trans lam')
  · have sums : HasCirc (fun (a : S.Question → F2) t o => ∑ θ, a (t, o, θ)) _ :=
      .pi_const fun t => .pi_const fun o => HasCirc.sum (s := 0) univ fun θ _ => (IsProj.apply (t, o, θ)).hasCirc
    refine ((S.hasCirc_decode E large n_pos few cheap).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk (sums.comp_proj IsProj.id.snd.snd)))).mono ?_
    have := S.few_queries.trans few
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, ZMod.card, card_univ, len_F2]
    monomial_bound (keys.trans lam)

/-- **Conditional ciphertexts for a public point**, for every degree up to the size of the field. -/
theorem publicPoint {y : ℕ} (keys : C.lam ≤ y) : ∀ i ≤ h, ∀ A : Str, len A ≤ y →
    Nonempty (PublicPoint C σ φ A (2 ^ i) (((C.t * 2 ^ h) ^ 7) ^ i * y) (((C.lam * 2 ^ h) ^ 4) ^ i))
  | 0, _, A, short => by simpa using PublicPoint.constant C σ φ A short
  | i + 1, room, A, short => by
    have lam_pos : 0 < C.lam := lt_of_lt_of_le (by norm_num) C.long_keys
    have t_pos := lam_pos.trans_le C.lam_le
    obtain ⟨S⟩ := publicPoint keys i (by omega) (.of C.Key) (by simpa using keys)
    obtain ⟨sp⟩ := splitting K σ (i := i) room
    rw [pow_succ' 2, pow_succ' (_ ^ 7), pow_succ' (_ ^ 4), mul_assoc]
    refine S.double sp (by positivity) (le_trans (Nat.pow_le_pow_left ?_ i) (Nat.le_mul_of_pos_right _ (by omega)))
      (short.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ C.lam_le) 4).trans (Nat.pow_le_pow_right (by positivity) (by omega))

end CircuitMinimization.Sums.Locks
