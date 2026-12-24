import Mathlib
open Finset
set_option linter.unusedSectionVars false
namespace CosetLeafInstance
open Classical

/-- g of a uniform input is uniform. -/
def Unif {R M : Type*} [Fintype R] [Fintype M] (g : R → M) : Prop :=
  ∀ m, #{r | g r = m} * Fintype.card M = Fintype.card R

theorem unif_of_shift {R M : Type*} [Fintype R] [Fintype M] [AddCommGroup R] [AddCommGroup M]
    (g : R → M) (h : ∀ m, ∃ r0, ∀ r, g (r + r0) = g r + m) : Unif g := by
  intro v
  have h1 : ∀ u, #{a | g a = u} = #{a | g a = v} := by
    intro u
    obtain ⟨r0, hr0⟩ := h (v - u)
    apply card_bij (fun r _ => r + r0)
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      rw [hr0, hr]; abel
    · intro a _ b _ e; exact add_right_cancel e
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      refine ⟨b - r0, ?_, by simp⟩
      have := hr0 (b - r0)
      simp only [sub_add_cancel, hb] at this
      simp only [mem_filter, mem_univ, true_and]
      have h2 : g (b - r0) = v - (v - u) := by rw [eq_sub_iff_add_eq]; exact this.symm
      rw [h2]; abel
  have := card_eq_sum_card_fiberwise (s := (univ : Finset R)) (t := (univ : Finset M)) (f := g)
    (fun _ _ => mem_coe.mpr (mem_univ _))
  simp_rw [h1] at this
  rw [sum_const, smul_eq_mul, card_univ, card_univ] at this
  rw [this, mul_comm]

theorem Unif.step {R1 R2 M1 M2 : Type*} [Fintype R1] [Fintype R2] [Fintype M1] [Fintype M2]
    {g1 : R1 → M1} (h1 : Unif g1) (g2 : R1 × R2 → M2) (h2 : ∀ r1, Unif (fun r => g2 (r1, r))) :
    Unif (fun p : R1 × R2 => (g1 p.1, g2 p)) := by
  rintro ⟨m1, m2⟩
  rw [Fintype.card_prod, Fintype.card_prod, ← h1 m1, mul_comm (Fintype.card M1), ← mul_assoc,
    mul_right_comm _ (Fintype.card M1)]
  congr 1
  rw [card_filter, Fintype.sum_prod_type, card_filter, sum_mul, sum_mul]
  refine sum_congr rfl fun r1 _ => ?_
  by_cases h : g1 r1 = m1
  · simp only [h, Prod.mk.injEq, true_and, if_true, one_mul]
    rw [← h2 r1 m2, card_filter]
  · simp [h]

/-- Two uniform maps, post-processed by the same function, have the same law. -/
theorem Unif.post {R M V : Type*} [Fintype R] [Fintype M] {g0 g1 : R → M} (h0 : Unif g0)
    (h1 : Unif g1) (Ψ : M → V) (v : V) : #{r | Ψ (g0 r) = v} = #{r | Ψ (g1 r) = v} := by
  have key : ∀ g : R → M, #{r | Ψ (g r) = v} = ∑ m with Ψ m = v, #{r | g r = m} := by
    intro g
    rw [card_eq_sum_card_fiberwise (f := g) (t := {m | Ψ m = v}) (by intro r hr; simpa using hr)]
    refine sum_congr rfl fun m hm => ?_
    congr 1; ext r
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
  rw [key, key]
  refine sum_congr rfl fun m _ => ?_
  have : Nonempty M := ⟨m⟩
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos ((h0 m).trans (h1 m).symm)

section Model
variable (K F Row Main Qp Mk Pa Pm Pu I J : Type)

/-- positions off P: main, Q, mask, p*. -/
abbrev Off := Main ⊕ Qp ⊕ Mk ⊕ Unit
/-- positions in P: pads al/be, pads of padded messages, unused. -/
abbrev PP := Pa ⊕ Pm ⊕ Pu
abbrev Pos := Off Main Qp Mk ⊕ PP Pa Pm Pu
/-- The prover's coins: mask columns, column p*, G on the three parts of P, columns P,
columns Q, G off P. Together: the whole zone of W and the whole of G. -/
abbrev Coins := (((((((Mk → Row → K) × (Row → K)) × (Pa → F)) × (Pm → F)) × (Pu → F))
  × (PP Pa Pm Pu → Row → K)) × (Qp → Row → K)) × (Off Main Qp Mk → F)

/-- Everything fixed by the statement and the challenges. -/
structure Chal where
  (l1 l2 l3 : F)
  wt : Mk → Row → F
  e : Row → F
  A' : Pos Main Qp Mk Pa Pm Pu → F
  B : Pos Main Qp Mk Pa Pm Pu → F
  ten : J → Pos Main Qp Mk Pa Pm Pu → K
  T : (I → F) → (Pa → F) → (Pm → F) → F

/-- True (unpadded) values under fixed challenges, for one witness. -/
structure Wit where
  w : Main → Row → K
  s : I → F
  tv : Pa → F
  tm : (Mk → Row → K) → (Row → K) → (Pa → F) → Pm → F

variable {K F Row Main Qp Mk Pa Pm Pu I J}
variable [Field K] [Field F] [Algebra K F] [Module (ZMod 2) F] [Fintype K] [Fintype F]
  [Fintype Row] [Fintype Main] [Fintype Qp] [Fintype Mk] [Fintype Pa] [Fintype Pm] [Fintype Pu]
  [Fintype I] [Fintype J]

def Wm (w : Main → Row → K) (c : Coins K F Row Main Qp Mk Pa Pm Pu) :
    Pos Main Qp Mk Pa Pm Pu → Row → K :=
  Sum.elim (Sum.elim w (Sum.elim c.1.2 (Sum.elim c.1.1.1.1.1.1.1 fun _ => c.1.1.1.1.1.1.2))) c.1.1.2

def Gm (c : Coins K F Row Main Qp Mk Pa Pm Pu) : Pos Main Qp Mk Pa Pm Pu → F :=
  Sum.elim c.2 (Sum.elim c.1.1.1.1.1.2 (Sum.elim c.1.1.1.1.2 c.1.1.1.2))

def comb (e : Row → F) (col : Row → K) : F := ∑ r, col r • e r

theorem comb_add (e : Row → F) (a b : Row → K) : comb e (a + b) = comb e a + comb e b := by
  simp [comb, add_smul, sum_add_distrib]

/-- Level-0 symbol at a point with tensor vector t. -/
def sym (t : Pos Main Qp Mk Pa Pm Pu → K) (w : Main → Row → K)
    (c : Coins K F Row Main Qp Mk Pa Pm Pu) : (Row → K) × F :=
  (fun r => ∑ p, t p * Wm w c p r, ∑ p, t p • Gm c p)

variable (bit : K ≃+ (I → ZMod 2)) (ch : Chal K F Row Main Qp Mk Pa Pm Pu I J)
  (W : Wit K F Row Main Mk Pa Pm I) (c : Coins K F Row Main Qp Mk Pa Pm Pu)

def sP (mk : Mk → Row → K) : I → F :=
  fun i => W.s i + ch.l2 * ∑ p, ∑ r, bit (mk p r) i • ch.wt p r
def hat (ga : Pa → F) : Pa → F := fun a => W.tv a + ch.l1 * ga a
def msg : Pm → F :=
  fun m => W.tm c.1.1.1.1.1.1.1 c.1.1.1.1.1.1.2 c.1.1.1.1.1.2 m + Gm c (.inr (.inr (.inl m)))
def fW : Pos Main Qp Mk Pa Pm Pu → F := fun p => comb ch.e (Wm W.w c p)
def f1 : Pos Main Qp Mk Pa Pm Pu → F := fun p => fW ch W c p + ch.l3 * Gm c p

/-- The view: s', (ah, bh), padded messages, e0, e2, f_1, opened symbols. -/
def view := (sP bit ch W c.1.1.1.1.1.1.1, hat ch W c.1.1.1.1.1.2, msg W c,
  ∑ p, fW ch W c p * ch.B p, ∑ p, Gm c p * ch.A' p, f1 ch W c, fun j => sym (ch.ten j) W.w c)

/-- The abort rule and the structural facts about A' and Q. -/
structure Good : Prop where
  l1 : ch.l1 ≠ 0
  l2 : ch.l2 ≠ 0
  l3 : ch.l3 ≠ 0
  star : ch.A' (.inl (.inr (.inr (.inr ())))) ≠ 0
  spanMask : ∀ y, ∃ b : Mk → Row → ZMod 2, ∑ p, ∑ r, b p r • ch.wt p r = y
  spanRow : ∀ y, ∃ col : Row → K, comb ch.e col = y
  zeroQ : ∀ q, ch.A' (.inl (.inr (.inl q))) = 0
  zeroP : ∀ p, ch.A' (.inr p) = 0
  vand : ∀ y : J → K, ∃ z : Qp → K, ∀ j, ∑ q, ch.ten j (.inl (.inr (.inl q))) * z q = y j

/-- Completeness of the running claim: <f_W,A'> = T + <G,B>. -/
def Complete : Prop := ∀ c, ∑ p, fW ch W c p * ch.A' p
  = ch.T (sP bit ch W c.1.1.1.1.1.1.1) (hat ch W c.1.1.1.1.1.2) (msg W c) + ∑ p, Gm c p * ch.B p

def phi (x : (Mk → Row → K) × (Row → K)) : F :=
  ∑ p, comb ch.e (W.w p) * ch.A' (.inl (.inl p))
    + (∑ p, comb ch.e (x.1 p) * ch.A' (.inl (.inr (.inr (.inl p))))
      + comb ch.e x.2 * ch.A' (.inl (.inr (.inr (.inr ())))))

theorem phi_eq (hg : Good ch) : ∑ p, fW ch W c p * ch.A' p = phi ch W c.1.1.1.1.1.1 := by
  simp [fW, Wm, phi, Fintype.sum_sum_type, hg.zeroQ, hg.zeroP]

/-- (s', <f_W,A'>, hats, messages, f_1 on P, row entries, f_1 off P). -/
def core := (((((((sP bit ch W c.1.1.1.1.1.1.1, phi ch W c.1.1.1.1.1.1), hat ch W c.1.1.1.1.1.2),
  msg W c), ()), fun p => f1 ch W c (.inr p)), fun j => (sym (ch.ten j) W.w c).1),
  fun p => f1 ch W c (.inl p))

theorem core_unif (hg : Good ch) : Unif (core bit ch W) := by
  have h1 : Unif (sP bit ch W) := by
    apply unif_of_shift
    intro m
    choose b hb using fun i => hg.spanMask (ch.l2⁻¹ * m i)
    refine ⟨fun p r => bit.symm fun i => b i p r, fun r => ?_⟩
    funext i
    simp only [sP, Pi.add_apply, map_add, AddEquiv.apply_symm_apply, add_smul, sum_add_distrib, hb,
      mul_add, mul_inv_cancel_left₀ hg.l2, add_assoc]
  have h2 := h1.step (phi ch W) (fun r1 => by
    apply unif_of_shift
    intro m
    obtain ⟨col, hc⟩ := hg.spanRow (m * (ch.A' (.inl (.inr (.inr (.inr ())))))⁻¹)
    refine ⟨col, fun r => ?_⟩
    simp only [phi, comb_add, hc, add_mul, inv_mul_cancel_right₀ hg.star, add_assoc])
  have h3 := h2.step (fun x : _ × (Pa → F) => hat ch W x.2) (fun r1 => by
    apply unif_of_shift
    intro m
    refine ⟨fun a => ch.l1⁻¹ * m a, fun r => ?_⟩
    funext a
    simp only [hat, Pi.add_apply, mul_add, mul_inv_cancel_left₀ hg.l1, add_assoc])
  have h4 := h3.step (fun x : _ × (Pm → F) => msg (Qp := Qp) (Pu := Pu) W ((((x, 0), 0), 0), 0))
    (fun r1 => by
    apply unif_of_shift
    intro m
    refine ⟨m, fun r => ?_⟩
    funext a
    simp [msg, Gm, add_assoc])
  have h5 := h4.step (fun _ : _ × (Pu → F) => ()) (fun r1 => by
    apply unif_of_shift
    intro m
    exact ⟨0, fun r => rfl⟩)
  have h6 := h5.step (fun x : _ × (PP Pa Pm Pu → Row → K) =>
      fun p => f1 ch W ((x, 0), 0) (.inr p)) (fun r1 => by
    apply unif_of_shift
    intro m
    choose col hc using fun p => hg.spanRow (m p)
    refine ⟨col, fun r => ?_⟩
    funext p
    simp only [f1, fW, Wm, Gm, Sum.elim_inr, Pi.add_apply, comb_add, hc]
    ring)
  have h7 := h6.step (fun x : _ × (Qp → Row → K) =>
      fun j => (sym (ch.ten j) W.w (x, 0)).1) (fun r1 => by
    apply unif_of_shift
    intro m
    choose z hz using fun r => hg.vand (fun j => m j r)
    refine ⟨fun q r => z r q, fun r => ?_⟩
    funext j row
    simp only [sym, Wm, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add,
      sum_add_distrib, hz]
    ring)
  exact h7.step (fun x : _ × (Off Main Qp Mk → F) => fun p => f1 ch W x (.inl p)) (fun r1 => by
    apply unif_of_shift
    intro m
    refine ⟨fun p => ch.l3⁻¹ * m p, fun r => ?_⟩
    funext p
    simp only [f1, fW, Wm, Gm, Sum.elim_inl, Pi.add_apply, mul_add, mul_inv_cancel_left₀ hg.l3,
      add_assoc])

/-- The simulator: rebuilds the view from a uniform core; it does not mention the witness. -/
def simV (k : (((((((I → F) × F) × (Pa → F)) × (Pm → F)) × Unit) × (PP Pa Pm Pu → F))
    × (J → Row → K)) × (Off Main Qp Mk → F)) :=
  let f : Pos Main Qp Mk Pa Pm Pu → F := Sum.elim k.2 k.1.1.2
  (k.1.1.1.1.1.1.1, k.1.1.1.1.1.2, k.1.1.1.1.2,
    ∑ p, f p * ch.B p
      - ch.l3 * (k.1.1.1.1.1.1.2 - ch.T k.1.1.1.1.1.1.1 k.1.1.1.1.1.2 k.1.1.1.1.2),
    ch.l3⁻¹ * (∑ p, f p * ch.A' p - k.1.1.1.1.1.1.2), f,
    fun j => (k.1.2 j, ch.l3⁻¹ * (∑ p, ch.ten j p • f p - comb ch.e (k.1.2 j))))

theorem view_eq (hg : Good ch) (hc : Complete bit ch W) :
    view bit ch W c = simV ch (core bit ch W c) := by
  have hf : Sum.elim (fun p => f1 ch W c (.inl p)) (fun p => f1 ch W c (.inr p)) = f1 ch W c := by
    funext p; cases p <;> rfl
  have ex : ∀ a : Pos Main Qp Mk Pa Pm Pu → F, ∑ p, f1 ch W c p * a p
      = ∑ p, fW ch W c p * a p + ch.l3 * ∑ p, Gm c p * a p := by
    intro a
    simp only [f1, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [view, simV, core, hf, Prod.mk.injEq, true_and, ← phi_eq ch W c hg, ex]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc c]; ring
  · rw [add_sub_cancel_left, inv_mul_cancel_left₀ hg.l3]
  · funext j
    refine Prod.ext rfl ?_
    have : comb ch.e (sym (ch.ten j) W.w c).1 = ∑ p, ch.ten j p • fW ch W c p := by
      simp only [comb, sym, fW, sum_smul, smul_sum, mul_smul]
      exact sum_comm
    simp only [this, f1, smul_add, sum_add_distrib, add_sub_cancel_left]
    simp only [sym, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_smul_comm, inv_mul_cancel_left₀ hg.l3]

/-- For good challenges, any function of the view has a witness-independent law. -/
theorem instance_view_law (W0 W1 : Wit K F Row Main Mk Pa Pm I) (hg : Good ch) (h0 : Complete bit ch W0)
    (h1 : Complete bit ch W1) {V : Type*} (enc : _ → V) (v : V) :
    #{c | enc (view bit ch W0 c) = v} = #{c | enc (view bit ch W1 c) = v} := by
  simp_rw [view_eq bit ch W0 _ hg h0, view_eq bit ch W1 _ hg h1]
  exact (core_unif bit ch W0 hg).post (core_unif bit ch W1 hg) (fun k => enc (simV ch k)) v

/-- Each single level-0 symbol is uniform when its tensor entry at some position q0 of Q is 1. -/
theorem sym_unif (t : Pos Main Qp Mk Pa Pm Pu → K) (q0 : Qp) (ht : t (.inl (.inr (.inl q0))) = 1)
    (w : Main → Row → K) : Unif (sym (F := F) t w) := by
  apply unif_of_shift
  intro m
  refine ⟨((0, Pi.single q0 m.1), Pi.single (.inr (.inl q0)) m.2), fun c => Prod.ext ?_ ?_⟩
  · funext r
    have : ∑ q, t (.inl (.inr (.inl q))) * (Pi.single q0 m.1 : Qp → Row → K) q r = m.1 r := by
      rw [sum_eq_single q0] <;> simp +contextual [ht]
    simp only [sym, Wm, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib, this, add_zero]
    ring
  · have : ∑ p, t (.inl p) • (Pi.single (.inr (.inl q0)) m.2 : Off Main Qp Mk → F) p = m.2 := by
      rw [sum_eq_single (.inr (.inl q0))] <;> simp +contextual [ht]
    simp only [sym, Prod.snd_add]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun p => t p • Gm c p)]
    simp only [Gm, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      sum_add_distrib, this, add_zero]
    ring
end Model

open Polynomial in
/-- The Vandermonde hypothesis: monic basis polynomials of degree exactly q, t <= n distinct points. -/
theorem vand_surj {K : Type*} [Field K] {t n : ℕ} (htn : t ≤ n) (b : Fin n → K[X])
    (hd : ∀ q, (b q).natDegree = q) (hm : ∀ q, (b q).Monic) (x : Fin t → K)
    (hx : Function.Injective x) (y : Fin t → K) :
    ∃ z : Fin n → K, ∀ j, ∑ q, (b q).eval (x j) * z q = y j := by
  have hdet := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun q => b (Fin.castLE htn q)) (fun q => by simp [hd]) (fun q => hm _)
  have hne := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [hdet] at hne
  obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)) y
  refine ⟨Function.extend (Fin.castLE htn) z 0, fun j => ?_⟩
  rw [← hz]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  symm
  apply Finset.sum_of_injOn (Fin.castLE htn) ((Fin.castLE_injective htn).injOn) (by simp)
  · intro i _ hi
    rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hi ⟨a, by simp, ha⟩)]; simp
  · intro i _
    rw [(Fin.castLE_injective htn).extend_apply]

#print axioms core_unif
#print axioms instance_view_law
#print axioms sym_unif
#print axioms vand_surj
end CosetLeafInstance
