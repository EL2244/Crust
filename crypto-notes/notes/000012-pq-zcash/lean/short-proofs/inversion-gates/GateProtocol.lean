import HalvingStep
import CharTwoInversion
set_option linter.unusedSectionVars false
open Finset
namespace GateProtocolRounds
open Classical

/-! ## Section B as one protocol -/

variable {F K Cell Bit R P J W A E T ι : Type} [Field F] [Field K] [Algebra F K]
  [Fintype Cell] [Fintype Bit] [Fintype R] [Fintype P] [Fintype J] [Fintype W] [Fintype A] [Fintype E] [Fintype T] [Fintype ι]

/-- A form with coefficients in S: a constant, at none, and a coefficient for each bit of each cell. -/
abbrev Form (Cell Bit S : Type) := Option (Cell × Bit) → S

/-- The constant 1 and the bits of the cells, in the basis bs of K. -/
noncomputable def bitv (bs : Module.Basis Bit F K) (w : Cell → K) : Option (Cell × Bit) → K
  | none => 1
  | some (x, c) => algebraMap F K (bs.repr (w x) c)

/-- The value of a form on the witness w. -/
noncomputable def ev (bs : Module.Basis Bit F K) (w : Cell → K) (φ : Form Cell Bit K) : K := ip φ (bitv bs w)

/-- The value of a form whose coefficients are polynomials in α. -/
noncomputable def evP (bs : Module.Basis Bit F K) (w : Cell → K) (φ : Form Cell Bit (MvPolynomial A K)) : MvPolynomial A K :=
  ∑ o, φ o * MvPolynomial.C (bitv bs w o)

/-- The relation: gates of width 2 at (layer, position) in each copy, and glue equations E with products T. -/
structure Rel (K Cell Bit R P J A E T : Type) [Field K] where
  (x q1 q2 l1 l2 : R × P → J → Form Cell Bit K)
  owner : T → E
  (ga gb : T → Form Cell Bit (MvPolynomial A K))
  gl : E → Form Cell Bit (MvPolynomial A K)

noncomputable def Rel.glue (ρ : Rel K Cell Bit R P J A E T) (bs : Module.Basis Bit F K) (w : Cell → K) (e : E) : MvPolynomial A K :=
  ∑ t ∈ univ.filter (ρ.owner · = e), evP bs w (ρ.ga t) * evP bs w (ρ.gb t) + evP bs w (ρ.gl e)

/-- All gate errors vanish and all glue equations hold. -/
def Rel.Valid (ρ : Rel K Cell Bit R P J A E T) (bs : Module.Basis Bit F K) (w : Cell → K) : Prop :=
  (∀ j g, ev bs w (ρ.x g j) * ev bs w (ρ.q1 g j) + ev bs w (ρ.l1 g j) = 0 ∧
    ev bs w (ρ.x g j) * ev bs w (ρ.q2 g j) + ev bs w (ρ.l2 g j) = 0) ∧ ∀ e, ρ.glue bs w e = 0

/-- The top challenges: a in R, then b, β and the others in W, then α in A. -/
abbrev Top (K R W A : Type) := R ⊕ W ⊕ A → K
/-- The challenges through step 1 (top, ζ), step 2 (τ), step 3 (η, then ρ), step 4 (τ) and step 5 (λ, then θ). -/
abbrev Ch1 (K R W A : Type) := Top K R W A × K
abbrev Ch2 (K R W A : Type) (n : ℕ) := Ch1 K R W A × (Fin n → K)
abbrev Ch3 (K R W A ι : Type) (n : ℕ) := (Ch2 K R W A n × K) × (ι → K)
abbrev Ch4 (K R W A ι : Type) (n m : ℕ) := Ch3 K R W A ι n × (Fin m → K)
abbrev Ch5 (K Bit R W A ι : Type) (n m : ℕ) := (Ch4 K R W A ι n m × K) × (Bit → K)

/-- The nodes H and H', the names of b and β, the weights of the glue, and the places of the pairs in step 2. -/
structure Layout (K R P J W E T ι : Type) (n : ℕ) where
  (h h' : J → K)
  b : P → W
  be : W
  μ : E → W →₀ ℕ
  place : (R × P) ⊕ T → Tm n × ι

variable {n m : ℕ} (ρ : Rel K Cell Bit R P J A E T) (Λ : Layout K R P J W E T ι n)

noncomputable def gateWt (c : Top K R W A) (g : R × P) : K := c (.inl g.1) * c (.inr (.inl (Λ.b g.2)))
noncomputable def glueWt (c : Top K R W A) (e : E) : K := (Λ.μ e).prod fun w k => c (.inr (.inl w)) ^ k
noncomputable def atAl (c : Top K R W A) (φ : Form Cell Bit (MvPolynomial A K)) : Form Cell Bit K :=
  fun o => MvPolynomial.eval (fun a => c (.inr (.inr a))) (φ o)
/-- Two families combined by β and collapsed over the copies at ζ. -/
noncomputable def collapse (z : Ch1 K R W A) (f f' : J → Form Cell Bit K) : Form Cell Bit K :=
  fun o => foldL Λ.h z.2 fun j => f j o + z.1 (.inr (.inl Λ.be)) * f' j o

/-- The pairs of factors and the linear part of the first claim. -/
noncomputable def pairA (z : Ch1 K R W A) : (R × P) ⊕ T → Form Cell Bit K
  | .inl g => fun o => foldL Λ.h z.2 fun j => ρ.x g j o
  | .inr t => atAl z.1 (ρ.ga t)
noncomputable def pairB (z : Ch1 K R W A) : (R × P) ⊕ T → Form Cell Bit K
  | .inl g => gateWt Λ z.1 g • collapse Λ z (ρ.q1 g) (ρ.q2 g)
  | .inr t => glueWt Λ z.1 (ρ.owner t) • atAl z.1 (ρ.gb t)
noncomputable def lin (z : Ch1 K R W A) : Form Cell Bit K :=
  ∑ g, gateWt Λ z.1 g • collapse Λ z (ρ.l1 g) (ρ.l2 g) + ∑ e, glueWt Λ z.1 e • atAl z.1 (ρ.gl e)
/-- The list of step 2, filled with zeros. -/
noncomputable def tab (f : (R × P) ⊕ T → Form Cell Bit K) (t : Tm n) (i : ι × Option (Cell × Bit)) : K :=
  Function.extend Λ.place f 0 (t, i.1) i.2

/-- The form in w that is left after step 3, when A' was sent. -/
noncomputable def form3 (c : Ch3 K R W A ι n) (A' : ι → K) : Form Cell Bit K := fun o =>
  ∑ i, A' i * foldBN c.1.1.2 (tab Λ (pairB ρ Λ c.1.1.1)) (i, o)
    - ∑ i, c.2 i * foldAN c.1.1.2 (tab Λ (pairA ρ Λ c.1.1.1)) (i, o) + (∏ k, c.1.1.2 k) * lin ρ Λ c.1.1.1 o

/-- The public rule of step 4, which writes the coefficients of form3 as a sum of 2^m terms. -/
structure Rule (m : ℕ) where
  om : Ch3 K R W A ι n → (ι → K) → Tm m → Cell → K
  g : Ch3 K R W A ι n → (ι → K) → Tm m → Bit → K
  spec : ∀ c A' x b, form3 ρ Λ c A' (some (x, b)) = ∑ t, om c A' t x * g c A' t b

/-- The conditions on the layout, with d0 = 5. -/
structure Layout.Good (bs : Module.Basis Bit F K) : Prop where
  nodes : Function.Injective (Sum.elim Λ.h Λ.h')
  b : Function.Injective Λ.b
  be : ∀ p, Λ.b p ≠ Λ.be
  distinct : Function.Injective Λ.μ
  nonconst : ∀ e, Λ.μ e ≠ 0
  degree : ∀ w e, ((Λ.μ e).sum fun _ k => k) + (ρ.glue bs w e).totalDegree ≤ 5
  place : Function.Injective Λ.place

/-- The pad cells of the box. -/
structure Pads (K Bit J ι : Type) (n m : ℕ) where
  star : K
  skip : J → K
  half : Fin n → K × K
  mask : ι → K
  p3 : K
  half' : Fin m → K × K
  mu : Bit → K
  p5 : K

/-- A prover after its box: each message is any function of the challenges before it. -/
structure Prover (K Bit R J W A ι : Type) (n m : ℕ) where
  star : K
  skip : Top K R W A → J → K
  half : Ch1 K R W A → Strat K n
  c3 : Ch2 K R W A n → K
  A' : Ch2 K R W A n × K → ι → K
  half' : Ch3 K R W A ι n → Strat K m
  c5 : Ch4 K R W A ι n m → K
  s : Ch4 K R W A ι n m × K → Bit → K

/-- Two pads for each halving. -/
def padStrat : {n : ℕ} → (Fin n → K × K) → Strat K n
  | 0, _ => .done
  | _ + 1, p => .step (p 0).1 (p 0).2 fun _ => padStrat (Fin.tail p)

variable {ρ Λ}

/-- The claimed value after step 4, from the messages and the challenges. -/
noncomputable def value4 (M : Prover K Bit R J W A ι n m) (c : Ch4 K R W A ι n m) : K :=
  let z := c.1.1.1.1
  let v2 := claimN (M.half z) c.1.1.1.2 (M.star + (Csent Λ.h Λ.h' (M.skip z.1)).eval z.2)
  claimN (M.half' c.1) c.2
    (v2 + c.1.1.2 * M.c3 c.1.1.1 - (ip (M.A' c.1.1) c.1.2 + form3 ρ Λ c.1 (M.A' c.1.1) none))

/-- The part of the claim after step 4 that is linear in the pads. -/
noncomputable def pads4 (π : Pads K Bit J ι n m) (c : Ch4 K R W A ι n m) : K :=
  let z := c.1.1.1.1
  let l2 := claimN (padStrat π.half) c.1.1.1.2 (π.star + (Csent Λ.h Λ.h' π.skip).eval z.2)
  claimN (padStrat π.half') c.2 (l2 + c.1.1.2 * π.p3 - c.1.1.2 * ip π.mask c.1.2)

/-- The verifier's one question. The left side reads messages and challenges only. The right side is a K-linear
combination of the pads and of the cells of w, with weights that read neither. -/
def Accept (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (w : Cell → K) (π : Pads K Bit J ι n m)
    (M : Prover K Bit R J W A ι n m) (c : Ch5 K Bit R W A ι n m) : Prop :=
  let c4 := c.1.1; let la := c.1.2; let th := c.2
  let om := foldAN c4.2 (U.om c4.1 (M.A' c4.1.1))
  let g := foldBN c4.2 (U.g c4.1 (M.A' c4.1.1))
  la * value4 (ρ := ρ) (Λ := Λ) M c4 + M.c5 c4 - ip (tr bs (M.s c.1)) g + ip (M.s c.1) th
    = la * pads4 (Λ := Λ) π c4 + π.p5 + ip th π.mu + ∑ x, (∑ i, th i * algebraMap F K (bs.repr (la * om x) i)) * w x

/-! ### Evaluation commutes with the steps -/
section Eval
variable (bs : Module.Basis Bit F K) (w : Cell → K)

theorem ev_smul (a : K) (φ : Form Cell Bit K) : ev bs w (a • φ) = a * ev bs w φ := by
  simp only [ev, ip, mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
theorem ev_add (φ ψ : Form Cell Bit K) : ev bs w (φ + ψ) = ev bs w φ + ev bs w ψ := by
  simp [ev, ip, add_mul, sum_add_distrib]
theorem ev_sum {I : Type} (s : Finset I) (φ : I → Form Cell Bit K) : ev bs w (∑ i ∈ s, φ i) = ∑ i ∈ s, ev bs w (φ i) := by
  simp only [ev, ip, Finset.sum_apply, sum_mul]; rw [sum_comm]
theorem ev_foldL (h : J → K) (r : K) (f : J → Form Cell Bit K) :
    ev bs w (fun o => foldL h r fun j => f j o) = foldL h r fun j => ev bs w (f j) := by
  simp only [ev, ip, foldL, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun o _ => by ring
theorem ev_collapse (z : Ch1 K R W A) (f f' : J → Form Cell Bit K) :
    ev bs w (collapse Λ z f f') = foldL Λ.h z.2 fun j => ev bs w (f j) + z.1 (.inr (.inl Λ.be)) * ev bs w (f' j) := by
  refine (ev_foldL bs w Λ.h z.2 fun j => f j + z.1 (.inr (.inl Λ.be)) • f' j).trans ?_
  simp only [ev_add, ev_smul]
theorem ev_atAl (c : Top K R W A) (φ : Form Cell Bit (MvPolynomial A K)) :
    ev bs w (atAl c φ) = MvPolynomial.eval (fun a => c (.inr (.inr a))) (evP bs w φ) := by
  simp [ev, ip, atAl, evP]
theorem ev_split (φ : Form Cell Bit K) :
    ev bs w φ = φ none + ∑ x, ∑ b, φ (some (x, b)) * algebraMap F K (bs.repr (w x) b) := by
  simp [ev, ip, Fintype.sum_option, Fintype.sum_prod_type, bitv]

/-- Every F-linear function of the cells is a form, so squares and square roots of bytes are. -/
theorem linear_is_form (f : (Cell → K) →ₗ[F] K) : ∃ φ : Form Cell Bit K, ∀ w, ev bs w φ = f w := by
  refine ⟨fun o => o.elim 0 fun x => f (Pi.single x.1 (bs x.2)), fun w => ?_⟩
  have e : w = ∑ x, ∑ b, bs.repr (w x) b • (Pi.single x (bs b) : Cell → K) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    rw [sum_comm]; simp [bs.sum_repr]
  rw [ev_split]
  conv_rhs => rw [e]
  simp only [map_sum, map_smul, Option.elim, zero_add]
  simp only [Algebra.smul_def, mul_comm]

/-- A table of forms, evaluated. -/
noncomputable def evT (X : Tm n → ι × Option (Cell × Bit) → K) (t : Tm n) (i : ι) : K := ev bs w fun o => X t (i, o)

theorem ev_foldAN (r : Fin n → K) (X : Tm n → ι × Option (Cell × Bit) → K) (i : ι) :
    foldAN r (evT bs w X) i = ev bs w fun o => foldAN r X (i, o) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [foldAN]; rw [← ih]; congr 1; funext t i
    exact ((ev_add bs w (fun o => X (Fin.cons false t) (i, o)) (r 0 • fun o => X (Fin.cons true t) (i, o))).trans
      (by rw [ev_smul]; rfl)).symm
theorem ev_foldBN (r : Fin n → K) (X : Tm n → ι × Option (Cell × Bit) → K) (i : ι) :
    foldBN r (evT bs w X) i = ev bs w fun o => foldBN r X (i, o) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [foldBN]; rw [← ih]; congr 1; funext t i
    exact ((ev_add bs w (r 0 • fun o => X (Fin.cons false t) (i, o)) (fun o => X (Fin.cons true t) (i, o))).trans
      (by rw [ev_smul]; rfl)).symm

theorem ipT_tab (hp : Function.Injective Λ.place) (f g : (R × P) ⊕ T → Form Cell Bit K) :
    ipT (evT bs w (tab Λ f)) (evT bs w (tab Λ g)) = ∑ s, ev bs w (f s) * ev bs w (g s) := by
  rw [ipT_eq, ip]
  symm
  refine Fintype.sum_of_injective Λ.place hp _ _ (fun y hy => ?_) fun s => ?_
  · have : evT bs w (tab Λ f) y.1 y.2 = 0 := by
      simp only [evT, tab]
      rw [Function.extend_apply' _ _ _ (by simpa using hy)]
      simp [ev, ip]
    rw [this, zero_mul]
  · simp only [evT, tab, Prod.mk.eta, hp.extend_apply]

theorem claimN_shift (S : Strat K n) (r : Fin n → K) (a v : K) : claimN S r (a + v) = (∏ k, r k) * a + claimN S r v := by
  induction S generalizing a v with
  | done => simp [claimN]
  | step c0 c2 nx ih =>
    simp only [claimN]
    rw [show c0 + r 0 * (a + v) + r 0 ^ 2 * c2 = r 0 * a + (c0 + r 0 * v + r 0 ^ 2 * c2) by ring, ih, Fin.prod_univ_succ]
    simp only [Fin.tail]; ring

/-- The first claim, as an inner product and a linear part. -/
theorem first_claim (hp : Function.Injective Λ.place) (z : Ch1 K R W A) :
    ipT (evT bs w (tab Λ (pairA ρ Λ z))) (evT bs w (tab Λ (pairB ρ Λ z))) + ev bs w (lin ρ Λ z)
      = ∑ g : R × P, gateWt Λ z.1 g *
          (foldL Λ.h z.2 (fun j => ev bs w (ρ.x g j)) *
              foldL Λ.h z.2 (fun j => ev bs w (ρ.q1 g j) + z.1 (.inr (.inl Λ.be)) * ev bs w (ρ.q2 g j))
            + foldL Λ.h z.2 (fun j => ev bs w (ρ.l1 g j) + z.1 (.inr (.inl Λ.be)) * ev bs w (ρ.l2 g j)))
        + MvPolynomial.eval (z.1 ∘ Sum.inr) (GamP Λ.μ (ρ.glue bs w)) := by
  have e : MvPolynomial.eval (z.1 ∘ Sum.inr) (GamP Λ.μ (ρ.glue bs w))
      = ∑ e, glueWt Λ z.1 e * MvPolynomial.eval (fun a => z.1 (.inr (.inr a))) (ρ.glue bs w e) := by
    simp only [GamP, map_sum, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_monomial, one_mul, glueWt]
    rfl
  rw [e, ipT_tab bs w hp, Fintype.sum_sum_type]
  simp only [pairA, pairB, lin, ev_add, ev_sum, ev_smul, ev_foldL, ev_collapse, ev_atAl, Rel.glue, map_add, map_sum, map_mul,
    mul_add, sum_add_distrib, mul_sum]
  rw [← sum_fiberwise univ ρ.owner]
  have e1 : ∀ e, ∑ t ∈ univ.filter (ρ.owner · = e), MvPolynomial.eval (fun a => z.1 (.inr (.inr a))) (evP bs w (ρ.ga t)) *
        (glueWt Λ z.1 (ρ.owner t) * MvPolynomial.eval (fun a => z.1 (.inr (.inr a))) (evP bs w (ρ.gb t)))
      = ∑ t ∈ univ.filter (ρ.owner · = e), glueWt Λ z.1 e * (MvPolynomial.eval (fun a => z.1 (.inr (.inr a))) (evP bs w (ρ.ga t)) *
        MvPolynomial.eval (fun a => z.1 (.inr (.inr a))) (evP bs w (ρ.gb t))) :=
    fun e => sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]; ring
  simp only [e1, mul_left_comm (gateWt Λ z.1 _)]
  ring

/-- The claim after step 3 is a public constant, the terms of the rule and a function of the pads. -/
theorem third_claim (U : Rule ρ Λ m) (Pd : Strat K n) (l : K) (mask : ι → K) (p3 : K) (c : Ch3 K R W A ι n) (A' : ι → K) :
    ip A' (foldBN c.1.1.2 (evT bs w (tab Λ (pairB ρ Λ c.1.1.1))))
      + ip (A' - fun i => foldAN c.1.1.2 (evT bs w (tab Λ (pairA ρ Λ c.1.1.1))) i + c.1.2 * mask i) c.2
      + (claimN Pd c.1.1.2 (ev bs w (lin ρ Λ c.1.1.1) + l) + c.1.2 * p3)
    = (ip A' c.2 + form3 ρ Λ c A' none)
      + (∑ x, ∑ b, (∑ t, U.om c A' t x * U.g c A' t b) * algebraMap F K (bs.repr (w x) b)
        + (claimN Pd c.1.1.2 l + c.1.2 * p3 - c.1.2 * ip mask c.2)) := by
  have e : form3 ρ Λ c A' = ∑ i, A' i • (fun o => foldBN c.1.1.2 (tab Λ (pairB ρ Λ c.1.1.1)) (i, o))
      + ∑ i, (-c.2 i) • (fun o => foldAN c.1.1.2 (tab Λ (pairA ρ Λ c.1.1.1)) (i, o)) + (∏ k, c.1.1.2 k) • lin ρ Λ c.1.1.1 := by
    funext o; simp [form3, sub_eq_add_neg]
  have e2 := ev_split bs w (form3 ρ Λ c A')
  simp only [U.spec] at e2
  nth_rewrite 1 [e] at e2
  simp only [ev_add, ev_sum, ev_smul, ← ev_foldAN, ← ev_foldBN] at e2
  rw [claimN_shift]
  simp only [ip, Pi.sub_apply, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, neg_mul, sum_neg_distrib, mul_sum, mul_assoc,
    mul_comm (c.2 _)] at e2 ⊢
  linear_combination e2
end Eval

variable [Fintype K] [Nonempty J]

/-- **Theorem 6, soundness of the whole protocol.** If the box holds an invalid witness, then for any pads and any prover the
verifier accepts for at most a fraction (5 + (2k - 1) + 2n + 2 + 2m + 2)/|K| of the challenges, the sum of the round errors. -/
theorem gate_sound (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (G : Λ.Good ρ bs) (w : Cell → K) (hw : ¬ ρ.Valid bs w)
    (π : Pads K Bit J ι n m) (M : Prover K Bit R J W A ι n m) :
    (univ.filter (Accept U bs w π M)).card * Fintype.card K
      ≤ (5 + (2 * Fintype.card J - 1) + 2 * n + 1 + 1 + 2 * m + 1 + 1) * Fintype.card (Ch5 K Bit R W A ι n m) := by
  have t := top_skip Λ.h Λ.h' G.nodes (fun p => (.inl (Λ.b p) : W ⊕ A)) (.inl Λ.be) (Sum.inl_injective.comp G.b)
    (fun p e => G.be p (Sum.inl.inj e))
    (fun g j => ev bs w (ρ.x g j)) (fun g j => ev bs w (ρ.q1 g j)) (fun g j => ev bs w (ρ.q2 g j))
    (fun g j => ev bs w (ρ.l1 g j)) (fun g j => ev bs w (ρ.l2 g j)) (GamP Λ.μ (ρ.glue bs w))
    (GamP_const _ G.nonconst _) (GamP_deg _ _ 5 (G.degree w)) (π.star - M.star)
    (by
      by_contra hn
      rw [not_or] at hn
      refine hw ⟨fun j g => ?_, fun e => ?_⟩
      · by_contra h; exact hn.1 ⟨j, g, not_and_or.1 h⟩
      · by_contra h; exact hn.2 (GamP_ne _ G.distinct _ e h))
    (fun c => M.skip c - π.skip)
  have s4 := later_rounds_chain (X := Ch1 K R W A) (5 + (2 * Fintype.card J - 1))
    (fun z => M.star + (Csent Λ.h Λ.h' (M.skip z.1)).eval z.2)
    (fun z => ev bs w (lin ρ Λ z) + (π.star + (Csent Λ.h Λ.h' π.skip).eval z.2))
    (fun z => evT bs w (tab Λ (pairA ρ Λ z))) (fun z => evT bs w (tab Λ (pairB ρ Λ z)))
    (by
      refine le_trans (le_of_eq ?_) (count_shape _ _ t)
      congr 2; ext z
      have e := Csent_pad Λ.h Λ.h' (M.skip z.1 - π.skip) π.skip
      rw [sub_add_cancel] at e
      simp only [mem_filter, mem_univ, true_and]
      rw [← add_assoc, first_claim bs w G.place, e, Polynomial.eval_add]
      simp only [gateWt]
      constructor <;> intro h <;> linear_combination h)
    M.half (padStrat π.half) π.mask π.p3 M.c3 M.A' (fun x c => algebraMap F K (bs.repr (w x) c))
    (fun c => ip (M.A' c.1) c.2 + form3 ρ Λ c (M.A' c.1) none)
    (fun c => claimN (padStrat π.half) c.1.1.2 (π.star + (Csent Λ.h Λ.h' π.skip).eval c.1.1.1.2) + c.1.2 * π.p3 - c.1.2 * ip π.mask c.2)
    (fun c => U.om c (M.A' c.1)) (fun c => U.g c (M.A' c.1))
    (fun z r e p => third_claim bs w U _ _ _ _ (((z, r), e), p) _) M.half' (padStrat π.half')
  have s5 := chain (Fintype.card K) _ 1 _
    (fun c : Ch4 K R W A ι n m × K => c.2 * value4 (ρ := ρ) (Λ := Λ) M c.1 + M.c5 c.1
      = ip (tr bs (sStar bs π.mu (Zv (fun x b => algebraMap F K (bs.repr (w x) b)) (foldAN c.1.2 (U.om c.1.1 (M.A' c.1.1.1)))) c.2))
          (foldBN c.1.2 (U.g c.1.1 (M.A' c.1.1.1))) + (c.2 * pads4 (Λ := Λ) π c.1 + π.p5)) s4
    (fun c hc => Nat.mul_le_mul_right _ (by
      have := lambda_round bs π.mu _ _ (value4 (ρ := ρ) (Λ := Λ) M c) (pads4 (Λ := Λ) π c) (M.c5 c) π.p5 hc
      convert this))
  have s6 := chain (Fintype.card K) _ 1 _ (Accept U bs w π M) s5 (fun c hc => by
    have := theta_round bs _ (M.s c) _ _ _ hc
    rw [one_mul, Fintype.card_fun]
    refine le_trans (le_of_eq ?_) this
    congr 2; ext th
    simp only [mem_filter, mem_univ, true_and, Accept]
    have e := transpose_linear bs w (foldAN c.1.2 (U.om c.1.1 (M.A' c.1.1.1))) π.mu th c.2
    have e' : ∀ u v : Bit → K, ip u v = ip v u := fun u v => sum_congr rfl fun _ _ => mul_comm _ _
    rw [e' (sStar _ _ _ _), e]
    constructor <;> intro h <;> linear_combination h)
  convert s6

def Strat.add : {n : ℕ} → Strat K n → Strat K n → Strat K n
  | _, .done, .done => .done
  | _, .step a b nx, .step c d ny => .step (a + c) (b + d) fun r => (nx r).add (ny r)

theorem claimN_add (S Q : Strat K n) (r : Fin n → K) (v l : K) : claimN (S.add Q) r (v + l) = claimN S r v + claimN Q r l := by
  induction S generalizing v l with
  | done => cases Q; rfl
  | step a b nx ih =>
    cases Q with
    | step c d ny => simp only [Strat.add, claimN]; rw [← ih]; congr 1; ring

/-- The cross terms of each halving, without pads. -/
def cross {α : Type} [Fintype α] : {n : ℕ} → (X Y : Tm n → α → K) → Strat K n
  | 0, _, _ => .done
  | _ + 1, X, Y => .step (ipT (fun t => X (Fin.cons false t)) fun t => Y (Fin.cons true t))
      (ipT (fun t => X (Fin.cons true t)) fun t => Y (Fin.cons false t)) fun r => cross (foldA r X) (foldB r Y)

theorem cross_spec {α : Type} [Fintype α] (X Y : Tm n → α → K) (r : Fin n → K) :
    claimN (cross X Y) r (ipT X Y) = ip (foldAN r X) (foldBN r Y) := by
  induction n with
  | zero => exact ipT_zero X Y
  | succ n ih =>
    simp only [cross, claimN, foldAN, foldBN]
    rw [← ih]; congr 1
    rw [← sub_eq_zero, ipT_split X Y]
    simp only [ipT_eq, foldA, foldB]
    rw [halve_err]; ring

/-- The vector A + η p of step 3. -/
noncomputable def masked (bs : Module.Basis Bit F K) (w : Cell → K) (mask : ι → K) (c : Ch2 K R W A n × K) (i : ι) : K :=
  foldAN c.1.2 (evT bs w (tab Λ (pairA ρ Λ c.1.1))) i + c.2 * mask i

/-- The prover of section B. -/
noncomputable def honest (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (w : Cell → K) (π : Pads K Bit J ι n m) :
    Prover K Bit R J W A ι n m :=
  let A' := masked (ρ := ρ) (Λ := Λ) bs w π.mask
  let Z := Zv fun x b => algebraMap F K (bs.repr (w x) b)
  { star := π.star
    skip := fun c => (fun j => (Ctrue Λ.h (gateWt Λ c) (fun g j => ev bs w (ρ.x g j))
      (fun g j => ev bs w (ρ.q1 g j) + c (.inr (.inl Λ.be)) * ev bs w (ρ.q2 g j))
      (fun g j => ev bs w (ρ.l1 g j) + c (.inr (.inl Λ.be)) * ev bs w (ρ.l2 g j))).eval (Λ.h' j)) + π.skip
    half := fun z => (cross (evT bs w (tab Λ (pairA ρ Λ z))) (evT bs w (tab Λ (pairB ρ Λ z)))).add (padStrat π.half)
    c3 := fun c => ip π.mask (foldBN c.2 (evT bs w (tab Λ (pairB ρ Λ c.1)))) + π.p3
    A' := A'
    half' := fun c => (cross (fun t => Z (U.om c (A' c.1) t)) (U.g c (A' c.1))).add (padStrat π.half')
    c5 := fun c => ip (tr bs π.mu) (foldBN c.2 (U.g c.1 (A' c.1.1))) + π.p5
    s := fun c => sStar bs π.mu (Z (foldAN c.1.2 (U.om c.1.1 (A' c.1.1.1)))) c.2 }

/-- **Theorem 6, completeness.** For a valid witness and any pads, the prover is accepted under all challenges. -/
theorem gate_complete (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (G : Λ.Good ρ bs) (w : Cell → K) (hw : ρ.Valid bs w)
    (π : Pads K Bit J ι n m) (c : Ch5 K Bit R W A ι n m) : Accept U bs w π (honest U bs w π) c := by
  set M := honest U bs w π with hM
  set A' := masked (ρ := ρ) (Λ := Λ) bs w π.mask with hA
  have h1 : ∀ z : Ch1 K R W A, M.star + (Csent Λ.h Λ.h' (M.skip z.1)).eval z.2
      = ipT (evT bs w (tab Λ (pairA ρ Λ z))) (evT bs w (tab Λ (pairB ρ Λ z)))
        + (ev bs w (lin ρ Λ z) + (π.star + (Csent Λ.h Λ.h' π.skip).eval z.2)) := by
    intro z
    have e0 : GamP Λ.μ (ρ.glue bs w) = 0 := by simp [GamP, hw.2]
    rw [← add_assoc, first_claim bs w G.place, e0, map_zero, add_zero, ← Ctrue_eval]
    simp only [hM, honest, Csent_pad, Polynomial.eval_add]
    rw [skip_complete _ _ G.nodes _ _ _ _ fun j => sum_eq_zero fun g _ => by
      linear_combination gateWt Λ z.1 g * (hw.1 j g).1 + gateWt Λ z.1 g * z.1 (.inr (.inl Λ.be)) * (hw.1 j g).2]
    ring
  have h4 : ∀ c : Ch4 K R W A ι n m, value4 (ρ := ρ) (Λ := Λ) M c
      = ip (Zv (fun x b => algebraMap F K (bs.repr (w x) b)) (foldAN c.2 (U.om c.1 (A' c.1.1)))) (foldBN c.2 (U.g c.1 (A' c.1.1)))
        + pads4 (Λ := Λ) π c := by
    intro c
    simp only [value4, pads4]
    rw [h1, ← bitsum_foldN, ← cross_spec, ← claimN_add]
    congr 1
    have e := third_claim bs w U (padStrat π.half) (π.star + (Csent Λ.h Λ.h' π.skip).eval c.1.1.1.1.2) π.mask π.p3 c.1 (A' c.1.1)
    rw [bitsum_claim] at e
    have e1 : ip (A' c.1.1 - fun i => foldAN c.1.1.1.2 (evT bs w (tab Λ (pairA ρ Λ c.1.1.1.1))) i + c.1.1.2 * π.mask i) c.1.2 = 0 := by
      simp [ip, hA, masked]
    have e2 : ip (A' c.1.1) (foldBN c.1.1.1.2 (evT bs w (tab Λ (pairB ρ Λ c.1.1.1.1))))
        = ip (foldAN c.1.1.1.2 (evT bs w (tab Λ (pairA ρ Λ c.1.1.1.1)))) (foldBN c.1.1.1.2 (evT bs w (tab Λ (pairB ρ Λ c.1.1.1.1))))
          + c.1.1.2 * ip π.mask (foldBN c.1.1.1.2 (evT bs w (tab Λ (pairB ρ Λ c.1.1.1.1)))) := by
      simp only [ip, hA, masked, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    simp only [hM, honest, claimN_add, cross_spec, ← hA]
    simp only [ipT]
    linear_combination e - e1 - e2
  have e := transpose_linear bs w (foldAN c.1.1.2 (U.om c.1.1.1 (A' c.1.1.1.1))) π.mu c.2 c.1.2
  have e' : ∀ u v : Bit → K, ip u v = ip v u := fun u v => sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Accept, h4]
  simp only [hM, honest, ← hA]
  rw [e' (sStar _ _ _ _), e, sStar, tr_tr]
  simp only [ip, Pi.add_apply, add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc]
  ring

/-- The two cells sent in each halving, under the challenges r. -/
def Strat.sent : {n : ℕ} → Strat K n → (Fin n → K) → Fin n → K × K
  | _, .done, _ => Fin.elim0
  | _, .step a b nx, r => Fin.cons (a, b) ((nx (r 0)).sent (Fin.tail r))

theorem sent_add (S : Strat K n) (p : Fin n → K × K) (r : Fin n → K) : (S.add (padStrat p)).sent r = S.sent r + p := by
  induction S with
  | done => funext i; exact i.elim0
  | step a b nx ih =>
    simp only [padStrat, Strat.add, Strat.sent, ih]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail, Prod.ext_iff]

/-- All the cells that a prover sends under the challenges c. There is one for each pad. -/
def Prover.view (M : Prover K Bit R J W A ι n m) (c : Ch5 K Bit R W A ι n m) : Pads K Bit J ι n m where
  star := M.star
  skip := M.skip c.1.1.1.1.1.1.1
  half := (M.half c.1.1.1.1.1.1).sent c.1.1.1.1.1.2
  mask := M.A' c.1.1.1.1
  p3 := M.c3 c.1.1.1.1.1
  half' := (M.half' c.1.1.1).sent c.1.1.2
  mu := M.s c.1
  p5 := M.c5 c.1.1

instance : Finite (Pads K Bit J ι n m) :=
  Finite.of_injective (fun π => (π.star, π.skip, π.half, π.mask, π.p3, π.half', π.mu, π.p5))
    fun ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h => by simpa using h

/-- **Theorem 6, hiding.** For any witness and any challenges with η ≠ 0, the map from pads to messages is a bijection. -/
theorem gate_hiding (U : Rule ρ Λ m) (bs : Module.Basis Bit F K) (w : Cell → K) (c : Ch5 K Bit R W A ι n m)
    (hη : c.1.1.1.1.2 ≠ 0) : Function.Bijective fun π : Pads K Bit J ι n m => (honest U bs w π).view c := by
  refine Finite.injective_iff_bijective.1 fun π π' h => ?_
  simp only [Prover.view, honest, Pads.mk.injEq, sent_add] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hm : π.mask = π'.mask := funext fun i => mul_left_cancel₀ hη (add_left_cancel (congrFun h4 i))
  rw [hm] at h5 h6 h7 h8
  have hu : π.mu = π'.mu := by
    have := congrArg (tr bs) h7
    rw [sStar, sStar, tr_tr, tr_tr] at this
    rw [← tr_tr bs π.mu, add_right_cancel this, tr_tr]
  rw [hu] at h8
  cases π; cases π'
  simp only [Pads.mk.injEq]
  exact ⟨h1, add_left_cancel h2, add_left_cancel h3, hm, add_left_cancel h5, add_left_cancel h6, hu, add_left_cancel h8⟩

/-- Lemma 5(a) in the protocol: a rule with one term for each bit position always exists. -/
noncomputable def fullRule {ρ : Rel K Cell (Tm m) R P J A E T} : Rule ρ Λ m where
  om c A' t x := form3 ρ Λ c A' (some (x, t))
  g _ _ t b := if t = b then 1 else 0
  spec := by intro c A' x b; simp

noncomputable instance : Fintype (GaloisField 2 128) := Fintype.ofFinite _

theorem card_K : Fintype.card (GaloisField 2 128) = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)

/-- Inversion gates are gates of the relation: for any input X w + c and output Y w that are linear in the bits, five forms
have both gate errors zero exactly if the output is the inverse of the input. -/
theorem inversion_forms [CharP K 2] [Algebra (ZMod 2) K] (bs : Module.Basis Bit (ZMod 2) K)
    (X Y : (Cell → K) →ₗ[ZMod 2] K) (c : K) : ∃ x q1 q2 l1 l2 : Form Cell Bit K, ∀ w,
      (ev bs w x * ev bs w q1 + ev bs w l1 = 0 ∧ ev bs w x * ev bs w q2 + ev bs w l2 = 0) ↔ Y w = (X w + c)⁻¹ := by
  let s : K ≃+* K := frobeniusEquiv K 2
  let sq : K →ₗ[ZMod 2] K := s.toAddMonoidHom.toZModLinearMap 2
  let rt : K →ₗ[ZMod 2] K := s.symm.toAddMonoidHom.toZModLinearMap 2
  obtain ⟨x, hx⟩ := linear_is_form bs X
  obtain ⟨y, hy⟩ := linear_is_form bs Y
  obtain ⟨q1, h1⟩ := linear_is_form bs (rt ∘ₗ Y)
  obtain ⟨q2, h2⟩ := linear_is_form bs (sq ∘ₗ Y)
  obtain ⟨l1, h3⟩ := linear_is_form bs (rt ∘ₗ X)
  have k : ∀ (w : Cell → K) (a : K), ev bs w (Pi.single none a) = a := fun w a => by simp [ev_split]
  refine ⟨x + Pi.single none c, q1, q2, l1 + Pi.single none (s.symm c), y, fun w => ?_⟩
  rw [InversionGateFacts.inversion_width_two s.symm (fun z => s.apply_symm_apply z), ev_add, ev_add, k, k, hx, hy, h1, h2, h3,
    CharTwo.add_eq_zero, CharTwo.add_eq_zero, map_add]
  rfl

/-- The benchmark's shape: 32 copies of 10 layers of 64 gates and up to 384 glue products, halved from 1,024 pairs to 8, over the
field with 2^128 elements. A basis of 128 bits exists, and every such relation with glue of degree at most 4 in α has a good layout. -/
theorem benchmark_layout (hT : Fintype.card T ≤ 384) : ∃ bs : Module.Basis (Tm 7) (ZMod 2) (GaloisField 2 128),
    ∀ ρ : Rel (GaloisField 2 128) Cell (Tm 7) (Fin 10) (Fin 64) (Fin 32) A E T, (∀ w e, (ρ.glue bs w e).totalDegree ≤ 4) →
      ∃ Λ : Layout (GaloisField 2 128) (Fin 10) (Fin 64) (Fin 32) (Option (Fin 64) ⊕ E) E T (Fin 8) 7, Λ.Good ρ bs := by
  refine ⟨(Module.finBasisOfFinrankEq (ZMod 2) _ (GaloisField.finrank 2 (n := 128) (by norm_num))).reindex
      (Fintype.equivFinOfCardEq (by simp)).symm, fun ρ hd => ?_⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 32 ⊕ Fin 32) (β := GaloisField 2 128) (by rw [card_K]; simp)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := (Fin 10 × Fin 64) ⊕ T) (β := Tm 7 × Fin 8) (by simp; omega)
  refine ⟨⟨f ∘ .inl, f ∘ .inr, fun p => .inl (some p), .inl none, fun e => Finsupp.single (.inr e) 1, g⟩,
    by rw [Sum.elim_comp_inl_inr]; exact f.injective, fun a b h => by simpa using h, by simp, fun a b h => ?_, by simp,
    fun w e => ?_, g.injective⟩
  · exact Sum.inr.inj (Finsupp.single_left_injective one_ne_zero h)
  · have := hd w e
    rw [Finsupp.sum_single_index rfl]
    omega

/-- At that shape, with M = 2^m terms, an invalid witness passes with probability at most (86 + 2m)/2^128. -/
theorem benchmark_sound (hK : Fintype.card K = 2 ^ 128) {ρ : Rel K Cell Bit (Fin 10) (Fin 64) (Fin 32) A E T}
    {Λ : Layout K (Fin 10) (Fin 64) (Fin 32) W E T (Fin 8) 7} (U : Rule ρ Λ m)
    (bs : Module.Basis Bit F K) (G : Λ.Good ρ bs) (w : Cell → K) (hw : ¬ ρ.Valid bs w)
    (π : Pads K Bit (Fin 32) (Fin 8) 7 m) (M : Prover K Bit (Fin 10) (Fin 32) W A (Fin 8) 7 m) :
    (univ.filter (Accept U bs w π M)).card * 2 ^ 128 ≤ (86 + 2 * m) * Fintype.card (Ch5 K Bit (Fin 10) W A (Fin 8) 7 m) := by
  have := gate_sound U bs G w hw π M
  rw [Fintype.card_fin, show 5 + (2 * 32 - 1) + 2 * 7 + 1 + 1 + 2 * m + 1 + 1 = 86 + 2 * m by omega] at this
  rw [← hK]
  convert this

end GateProtocolRounds
#print axioms GateProtocolRounds.gate_sound
#print axioms GateProtocolRounds.gate_complete
#print axioms GateProtocolRounds.gate_hiding
#print axioms GateProtocolRounds.linear_is_form
#print axioms GateProtocolRounds.fullRule
#print axioms GateProtocolRounds.inversion_forms
#print axioms GateProtocolRounds.benchmark_layout
#print axioms GateProtocolRounds.benchmark_sound
