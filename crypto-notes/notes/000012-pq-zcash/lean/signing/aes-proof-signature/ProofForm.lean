import ProofStages
/-! The proof form as one abstract protocol over a committed table of columns: round-by-round knowledge
soundness for the gate relation, and perfect completeness (so the verifier is not void). -/
open Finset Polynomial
namespace AesProofSig

/-- Public affine twisted forms in the symbols: coefficients c(u, i) and a constant. -/
abbrev Form (L U : Type) := (U → ℕ → L) × L
/-- Value of a form: sum c(u, i) psi^i(v_u) over i < 2^n, plus the constant. -/
def evF {L U : Type} [Field L] [Fintype L] [Fintype U] (v : U → L) (ψ : L ≃+* L) (n : ℕ) : Form L U →ₗ[L] L :=
  (linL v ψ n).coprod LinearMap.id

/-- All public data of an instance. Rows Fin n include the rows of M0; symbol (w, j) is the
linear functional cf j of the coefficients of row w (coefficient l + j in the monomial or in any other
basis); Y indexes public rows with known symbols pubv. Gates are indexed by (t, b, h). B, C, the pads zeta and Pi are forms in
phi^i, i < 2^(n2 + 1 + n1); A, the pads a and the extra linear claims Lin are forms in
(phi^(2^(n1+1)))^i, i < 2^n2. -/
structure Pub (S L P ι X Y : Type) [Field S] [Field L] (n κ a m q : ℕ) where
  x : P → S
  hp : ι → L
  φ : L ≃+* L
  n1 : ℕ
  n2 : ℕ
  d : ℕ
  cf : Cube κ → ℕ → L
  pubv : Y → Cube κ → L
  A : Cube a → Cube m → ι → Form L ((Fin n ⊕ Y) × Cube κ)
  B : Cube a → Cube m → ι → Form L ((Fin n ⊕ Y) × Cube κ)
  C : Cube a → Cube m → ι → Form L ((Fin n ⊕ Y) × Cube κ)
  Lin : X → Form L ((Fin n ⊕ Y) × Cube κ)
  ζq : Fin q → Form L ((Fin n ⊕ Y) × Cube κ)
  ζ : Fin m → Form L ((Fin n ⊕ Y) × Cube κ) × Form L ((Fin n ⊕ Y) × Cube κ)
  pa : Cube a → Form L ((Fin n ⊕ Y) × Cube κ)
  Pi : Form L ((Fin n ⊕ Y) × Cube κ)

variable {S L P ι X Y Cj : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L]
  [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Cj]
  {n κ a m q η : ℕ} (pb : Pub S L P ι X Y n κ a m q)

namespace Pub
def rd (V : L[X]) (j : Cube κ) : L := ∑ i ∈ range (pb.d + 1), pb.cf j i * V.coeff i
noncomputable def sym (F : Fin n → S[X]) (u : (Fin n ⊕ Y) × Cube κ) : L :=
  Sum.elim (fun w => pb.rd ((F w).map (algebraMap S L))) pb.pubv u.1 u.2
noncomputable def ev (F : Fin n → S[X]) := evF (pb.sym F) pb.φ (pb.n2 + 1 + pb.n1)
noncomputable def ew (F : Fin n → S[X]) := evF (pb.sym F) ((pb.φ ^ 2 ^ pb.n1) ^ 2) pb.n2
/-- The relation: every gate A B = C and every extra linear claim holds on the symbols of F. -/
def Rel (F : Fin n → S[X]) : Prop :=
  (∀ t b h, pb.ew F (pb.A t b h) * pb.ev F (pb.B t b h) = pb.ev F (pb.C t b h)) ∧ ∀ x, pb.ew F (pb.Lin x) = 0

variable (J : Cj → Finset P) (good : Cj → Prop)
/-- The message V and the last coin: the last coin c names the positions J c and must be good; V has degree at most d and obeys the claim; every queried column passes and
matches V. -/
def fin (col : P → Fin n → S) (Ps : Finset P) (E : Prop) (a' : Fin n ⊕ Y → L) (ρ : Fin κ → L) (y : L) : Proto :=
  .round {V : L[X] // V.natDegree ≤ pb.d ∧
      ∑ j, eqv ρ j * pb.rd V j = y - ∑ r, a' (.inr r) * ∑ j, eqv ρ j * pb.pubv r j} Cj
    fun V c => .done (good c ∧ (∀ p ∈ J c, p ∈ Ps ∧
      V.1.eval (algebraMap S L (pb.x p)) = ∑ w, a' (.inl w) * algebraMap S L (col p w)) ∧ E)

/-- From the Galois descent to the end. -/
def back (col : P → Fin n → S) (Ps : Finset P) (E : Prop) (F : Form L ((Fin n ⊕ Y) × Cube κ)) (y : L)
    (G : Cube a → Form L ((Fin n ⊕ Y) × Cube κ)) (ε : Cube a → L) : Proto :=
  desc (joint (desc (fun c y => cs κ (pb.fin J good col Ps E) (fun w j => c (w, j) 0) y) pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2))
      (pb.φ ^ 2 ^ pb.n1) (Sum.elim (fun t => (G t).1) fun x => (pb.Lin x).1)
      (Sum.elim (fun t => ε t - (G t).2) fun x => - (pb.Lin x).2))
    pb.n1 pb.φ F.1 (y - F.2)

/-- The whole protocol after the commitment to (D, col, mask). The prover wins if the verifier
accepts and E holds; E = True is the plain verifier, E = "extraction fails" the knowledge game. -/
noncomputable def proto (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)
    (E : (Fin (η + n - 1) → S) → (Fin η → S[X]) → Prop) : Proto :=
  .round Unit (Fin (η + n - 1) → S) fun _ g =>
  .round {R : Fin η → S[X] // ∀ i, (R i).natDegree ≤ pb.d} ((Fin m → L) × (Fin a → L)) fun R τ =>
  qt pb.hp pb.A pb.B pb.C pb.ζq fun A B C s pw =>
  zc (os (eqv τ.2) pb.pa pb.Pi (pb.back J good col (pass pb.x D col mask g R.1) (E g R.1))) m τ.1 A B C pb.ζ s pw

def backErrs (eJ : ℚ) : List ℚ :=
  List.replicate pb.n1 ((1:ℚ) / Fintype.card L) ++ ((1:ℚ) / Fintype.card L ::
    (List.replicate pb.n2 ((1:ℚ) / Fintype.card L) ++ (List.replicate κ ((2:ℚ) / Fintype.card L) ++
      [eJ])))
/-- The bad-coin fractions, in order: Gamma, tau, r, zerocheck rounds, chi, (eps: no coin), descent,
descent with theta, descent, column rounds, J. -/
def errs (η : ℕ) (eJ : ℚ) : List ℚ :=
  (Fintype.card P).choose (pb.d + 2) / (Fintype.card S : ℚ) ^ η :: ((a + m : ℕ):ℚ) / Fintype.card L ::
  ((2 * q : ℕ):ℚ) / Fintype.card L :: (List.replicate m ((2:ℚ) / Fintype.card L) ++
    ((1:ℚ) / Fintype.card L :: 0 :: pb.backErrs eJ))

noncomputable def trueV (F : Fin n → S[X]) (a' : Fin n → L) : L[X] :=
  ∑ w, Polynomial.C (a' w) * (F w).map (algebraMap S L)
lemma trueV_deg (F : Fin n → S[X]) (hF : ∀ w, (F w).natDegree ≤ pb.d) (a' : Fin n → L) :
    (trueV F a').natDegree ≤ pb.d :=
  natDegree_sum_le_of_forall_le _ _ fun w _ => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hF w))
lemma trueV_claim (F : Fin n → S[X]) (a' : Fin n ⊕ Y → L) (ρ : Fin κ → L) :
    ∑ j, eqv ρ j * pb.rd (trueV F fun w => a' (.inl w)) j = ∑ w, a' w * ∑ j, eqv ρ j * pb.sym F (w, j)
      - ∑ r, a' (.inr r) * ∑ j, eqv ρ j * pb.pubv r j := by
  simp only [Fintype.sum_sum_type, sym, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_right]
  simp only [trueV, rd, finsetSum_coeff, coeff_C_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma trueV_eval (F : Fin n → S[X]) (a' : Fin n → L) (z : S) :
    (trueV F a').eval (algebraMap S L z) = ∑ w, a' w * algebraMap S L ((F w).eval z) := by
  simp [trueV, eval_finsetSum, eval_map_algebraMap, aeval_algebraMap_apply]

variable {J good} {eJ : ℚ}
theorem fin_sound (hJ : ∀ A : Finset P, A.card ≤ pb.d → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ) (hx : Function.Injective pb.x) (col Ps E) (F : Fin n → S[X])
    (hF : ∀ w, (F w).natDegree ≤ pb.d) (hc : ∀ p ∈ Ps, ∀ w, (F w).eval (pb.x p) = col p w) (a' ρ y)
    (h : ∑ w, a' w * ∑ j, eqv ρ j * pb.sym F (w, j) ≠ y) :
    Doomed (pb.fin J good col Ps E a' ρ y) [eJ] := by
  classical
  refine Doomed.round (fun V c => good c ∧ J c ⊆ univ.filter fun p => (V.1 - trueV F fun w => a' (.inl w)).eval (algebraMap S L (pb.x p)) = 0)
    (fun V => hJ _ ?_) fun V c hc' w => hc' ⟨w.1, fun p hp => ?_⟩
  · rw [← card_image_of_injective _ ((algebraMap S L).injective.comp hx)]
    refine few_roots (V.1 - trueV F fun w => a' (.inl w)) (fun z => h ?_) _
      ((natDegree_sub_le _ _).trans (max_le V.2.1 (pb.trueV_deg F hF _))) _ fun r hr => ?_
    · have := V.2.2
      rw [sub_eq_zero.1 z, trueV_claim] at this; linear_combination this
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hr; exact (mem_filter.1 hp).2
  · obtain ⟨h1, h2⟩ := w.2.1 p hp
    simp only [mem_filter, mem_univ, true_and, eval_sub, h2, trueV_eval, hc p h1, sub_self]

lemma lin_zero (F : Fin n → S[X]) (ψ) (c : (Fin n ⊕ Y) × Cube κ → ℕ → L) :
    lin (pb.sym F) ψ 0 c = ip (fun w j => c (w, j) 0) (fun w j => pb.sym F (w, j)) := by
  simp [lin, ip, Fintype.sum_prod_type]
lemma ev_iff (F : Fin n → S[X]) (f y) : pb.ev F f = y ↔ lin (pb.sym F) pb.φ (pb.n2 + 1 + pb.n1) f.1 = y - f.2 :=
  eq_sub_iff_add_eq.symm
lemma ew_iff (F : Fin n → S[X]) (f y) :
    pb.ew F f = y ↔ lin (pb.sym F) ((pb.φ ^ 2 ^ pb.n1) ^ 2) pb.n2 f.1 = y - f.2 := eq_sub_iff_add_eq.symm

theorem back_sound (hJ : ∀ A : Finset P, A.card ≤ pb.d → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ) (hx : Function.Injective pb.x) (col Ps E) (F : Fin n → S[X])
    (hF : ∀ w, (F w).natDegree ≤ pb.d) (hc : ∀ p ∈ Ps, ∀ w, (F w).eval (pb.x p) = col p w) (f y G ε)
    (h : ¬ ((pb.ev F f = y ∧ ∀ t, pb.ew F (G t) = ε t) ∧ ∀ x, pb.ew F (pb.Lin x) = 0)) :
    Doomed (pb.back J good col Ps E f y G ε) (pb.backErrs eJ) := by
  refine desc_sound (pb.sym F) _ _ _ (pb.n2 + 1) _ _ _ _ (joint_sound (pb.sym F) _ _ pb.n2 _ _ _ fun c y h => ?_) ?_
  · refine desc_sound (pb.sym F) True _ _ 0 _ _ _ _ (fun c y h => ?_) (by simpa using h)
    exact cs_sound _ κ _ _ (fun w j => pb.sym F (w, j)) _ (pb.fin_sound hJ hx col Ps E F hF hc)
      (by simpa [lin_zero] using h)
  · rintro ⟨h1, h2⟩
    exact h ⟨⟨(pb.ev_iff _ _ _).2 h1, fun t => (pb.ew_iff _ _ _).2 (h2 (.inl t))⟩,
      fun x => (pb.ew_iff _ _ _).2 (by simpa using h2 (.inr x))⟩
end Pub

/-- If every final state below p is lost, p is doomed for any nonnegative errors of its shape; used
when the extractor has already succeeded, or a linear claim is false from the start. -/
lemma Doomed.keep {M C : Type} [Fintype C] {next : M → C → Proto} {e es} (he : 0 ≤ e)
    (h : ∀ m c, Doomed (next m c) es) : Doomed (.round M C next) (e :: es) :=
  Doomed.round (fun _ _ => False) (fun _ => (pr_false fun _ => id).le.trans he) fun m c _ => h m c

section keep
variable {Φ Ψ : Type} [AddCommGroup Φ] [Module L Φ] [AddCommGroup Ψ] [Module L Ψ] {T U W : Type} [Fintype T]
  [DecidableEq T] [Fintype U] [Fintype W]
lemma zc_keep (k : (T → Ψ) → (T → Φ) → (T → Φ) → L → Φ → Proto) (es) (e) (he : 0 ≤ e)
    (hk : ∀ A B C s pw, Doomed (k A B C s pw) es) : ∀ (m : ℕ) τ A B C ζ s pw,
      Doomed (zc k m τ A B C ζ s pw) (List.replicate m e ++ es)
  | 0, _, _, _, _, _, _, _ => hk _ _ _ _ _
  | m + 1, _, _, _, _, _, _, _ => Doomed.keep he fun _ _ => zc_keep k es e he hk m _ _ _ _ _ _ _
lemma cs_keep (es) (e) (he : 0 ≤ e) : ∀ (κ : ℕ) k (a : W → Cube κ → L) y, (∀ a ρ y, Doomed (k a ρ y) es) →
      Doomed (cs κ k a y) (List.replicate κ e ++ es)
  | 0, _, _, _, hk => hk _ _ _
  | κ + 1, _, _, _, hk => Doomed.keep he fun _ _ => cs_keep es e he κ _ _ _ fun _ _ _ => hk _ _ _
end keep

namespace Pub
variable {J : Cj → Finset P} {good : Cj → Prop} {eJ : ℚ}
lemma back_keep (h0 : 0 ≤ eJ) (col Ps) {E : Prop} (hE : ¬ E) (f y G ε) : Doomed (pb.back J good col Ps E f y G ε) (pb.backErrs eJ) :=
  desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => Doomed.keep (by positivity) fun _ _ =>
    desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => cs_keep _ _ (by positivity) _ _ _ _ fun _ _ _ =>
      Doomed.keep h0 fun _ _ w => hE w.2.2) (by simp)) (by simp)

/-- Round-by-round knowledge soundness. For every committed table, with any columns erased,
the start state of the game "the verifier accepts and the interpolation of the passing columns
violates the relation" is doomed, with the listed bad-coin fractions. -/
theorem rbr (hJ : ∀ A : Finset P, A.card ≤ pb.d → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ) (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)
    (E) (hE : ∀ g R, E g R → ¬ pb.Rel (extr pb.x D col mask g R)) :
    Doomed (pb.proto J good D col mask E) (pb.errs η eJ) := by
  refine Doomed.round (fun _ g => _) (fun _ => test_count pb.x D col mask hx pb.d) fun _ g hg => ?_
  have keep : ∀ (R : Fin η → S[X]) (τ : (Fin m → L) × (Fin a → L)) (k : Form L ((Fin n ⊕ Y) × Cube κ) → L → _ → _ → Proto),
      (∀ f y G ε, Doomed (k f y G ε) (pb.backErrs eJ)) →
      Doomed (qt pb.hp pb.A pb.B pb.C pb.ζq fun A B C s pw => zc (os (eqv τ.2) pb.pa pb.Pi k) m τ.1 A B C pb.ζ s pw)
        (((2 * q : ℕ):ℚ) / Fintype.card L :: (List.replicate m ((2:ℚ) / Fintype.card L) ++
          ((1:ℚ) / Fintype.card L :: 0 :: pb.backErrs eJ))) := fun R τ k hk =>
    Doomed.keep (by positivity) fun _ _ => zc_keep _ _ _ (by positivity) (fun _ _ _ _ _ =>
      Doomed.keep (by positivity) fun _ _ => Doomed.keep le_rfl fun _ _ => hk _ _ _ _) _ _ _ _ _ _ _ _
  intro R
  set F := extr pb.x D col mask g R.1 with hFd
  have hF : ∀ w, (F w).natDegree ≤ pb.d := fun w => by_contra fun h => hg ⟨R.1, R.2, w, h⟩
  have hc : ∀ p ∈ pass pb.x D col mask g R.1, ∀ w, (F w).eval (pb.x p) = col p w :=
    fun p hp w => extr_eval _ _ _ _ hx _ _ _ hp
  by_cases rel : pb.Rel F
  · rw [pr_false fun τ h => h (keep R.1 τ _ (pb.back_keep ((pr_nonneg _).trans (hJ ∅ (by simp))) _ _ (fun e => hE _ _ e rel)))]; positivity
  by_cases hl : ∀ x, pb.ew F (pb.Lin x) = 0
  swap
  · rw [pr_false fun τ h => h (keep R.1 τ _ fun f y G ε =>
      pb.back_sound hJ hx _ _ _ F hF hc f y G ε fun z => hl z.2)]; positivity
  obtain ⟨t, b, h, hb⟩ : ∃ t b h, pb.ew F (pb.A t b h) * pb.ev F (pb.B t b h) ≠ pb.ev F (pb.C t b h) := by
    by_contra z; push Not at z; exact rel ⟨z, hl⟩
  refine (pr_mono fun τ hτ => ?_).trans (pr_tau a m
    (fun t b => pb.ew F (pb.A t b h) * pb.ev F (pb.B t b h) - pb.ev F (pb.C t b h))
    fun z => hb (sub_eq_zero.1 (congrFun (congrFun z t) b)))
  by_contra z
  refine hτ (qt_sound (pb.ev F) (pb.ew F) pb.hp hh hq (eqv τ.2) τ.1 _ _ _ _ _ _ h z fun A B C s pw h1 => ?_)
  refine zc_sound (pb.ev F) (pb.ew F) (eqv τ.2) _ _ (os_sound (pb.ev F) (pb.ew F) _ _ _ _ _ fun f y G ε h2 => ?_)
    m _ _ _ _ _ _ _ h1
  exact pb.back_sound hJ hx _ _ _ F hF hc f y G ε fun z => h2 z.1

/-- Round-by-round knowledge soundness with J a uniform l-set, error C(d,l)/C(N,l). -/
theorem rbr_set (l : ℕ) (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S) :
    Doomed (pb.proto (fun c : Qry P l => c.1) (fun _ => True) D col mask
      fun g R => ¬ pb.Rel (extr pb.x D col mask g R))
      (pb.errs η ((pb.d.choose l : ℚ) / (Fintype.card P).choose l)) :=
  pb.rbr (fun A hA => (pr_mono fun _ h => h.2).trans (pr_query l _ A hA)) hx hh hq D col mask _ fun _ _ => id

/-- The byte format: l indices from a set I that contains the positions (I = hb-bit strings), good only
if distinct and all positions (extra is any further test); error d!/(d-l)!/|I|^l. -/
theorem rbr_tuple {I : Type} [Fintype I] [DecidableEq I] (e : P ↪ I) (l : ℕ) (extra : (Fin l → I) → Prop)
    (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S)
    (E) (hE : ∀ g R, E g R → ¬ pb.Rel (extr pb.x D col mask g R)) :
    Doomed (pb.proto (fun c : Fin l → I => univ.filter fun p => ∃ i, e p = c i)
      (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ extra c) D col mask E)
      (pb.errs η ((pb.d.descFactorial l : ℚ) / (Fintype.card I : ℚ) ^ l)) :=
  pb.rbr (fun A hA => (pr_mono fun c h => ⟨h.1.1, fun i => by
    obtain ⟨p, hp⟩ := h.1.2.1 i
    exact mem_map.2 ⟨p, h.2 (mem_filter.2 ⟨mem_univ _, i, hp⟩), hp⟩⟩).trans
    (pr_tuple l _ (A.map e) (by simpa using hA))) hx hh hq D col mask E hE

/-- Perfect completeness of the same verifier: rows and masks of degree at most d whose symbols obey
the relation (pads arbitrary) are accepted on all coins. -/
theorem complete (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (F : Fin n → S[X]) (M : Fin η → S[X]) (hF : ∀ w, (F w).natDegree ≤ pb.d) (hM : ∀ i, (M i).natDegree ≤ pb.d)
    (rel : pb.Rel F) :
    Complete (pb.proto J (fun _ => True) univ (fun p w => (F w).eval (pb.x p)) (fun p i => (M i).eval (pb.x p)) fun _ _ => True) := by
  refine ⟨(), fun g => ⟨⟨fun i => M i + ∑ j : Fin n, Polynomial.C (g ⟨i + j, by omega⟩) * F j, fun i => ?_⟩, fun τ => ?_⟩⟩
  · exact (natDegree_add_le _ _).trans (max_le (hM i) (natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (hF j)))
  refine qt_complete (pb.ev F) (pb.ew F) pb.hp hh hq (eqv τ.2) τ.1 _ _ _ _ _ (fun h => by simp [val, rel.1])
    fun A B C s pw h1 => zc_complete (pb.ev F) (pb.ew F) (eqv τ.2) _
      (os_complete (pb.ev F) (pb.ew F) _ _ _ _ fun f y G ε h2 => ?_) m _ _ _ _ _ _ _ h1
  refine desc_complete (pb.sym F) _ (pb.n2 + 1) _ _ _ _ (fun c y h => joint_complete (pb.sym F) _ pb.n2 _ _ _
    (fun c y h => ?_) c y h ?_) ((pb.ev_iff _ _ _).1 h2.1)
  · refine desc_complete (pb.sym F) _ 0 _ _ _ _ (fun c y h => ?_) (by simpa using h)
    refine cs_complete κ _ _ (fun w j => pb.sym F (w, j)) _ (fun a' ρ y h => ?_) (by simpa [lin_zero] using h)
    refine ⟨⟨trueV F fun w => a' (.inl w), pb.trueV_deg F hF _, by rw [trueV_claim, h]⟩,
      fun J => ⟨trivial, fun p _ => ⟨?_, trueV_eval _ _ _⟩, trivial⟩⟩
    simp [pass, hank, eval_finsetSum]
  · rintro (t | x)
    · exact (pb.ew_iff _ _ _).1 (h2.2 t)
    · simpa using (pb.ew_iff _ _ _).1 (rel.2 x)
end Pub

/-- Grind g_i bits on round i. -/
def Proto.gr : Proto → List ℕ → Proto
  | .done w, _ => .done w
  | @Proto.round M C _ next, [] => .round M C next
  | @Proto.round M C _ next, g :: gs =>
      .round M (Fin (2 ^ g) × C) fun m c => if c.1 = 0 then (next m c.2).gr gs else .done False
theorem Doomed.gr : ∀ (p : Proto) (es : List ℚ) (gs : List ℕ), es.length = gs.length → Doomed p es →
    Doomed (p.gr gs) (List.zipWith (fun e g => e / 2 ^ g) es gs)
  | .done _, _, _, _, h => by simpa [Proto.gr, Doomed] using h
  | @Proto.round _ _ _ _, [], _, _, h => h.elim
  | @Proto.round _ _ _ _, _ :: _, [], hl, _ => by simp at hl
  | @Proto.round M C _ next, e :: es, g :: gs, hl, h => by
    intro m0
    refine (?_ : Doomed ((Proto.round M C next).gr (g :: gs)) (List.zipWith (fun e g => e / 2 ^ g) (e :: es) (g :: gs))) m0
    have := Doomed.grind (0 : Fin (2 ^ g)) (next := fun m c => (next m c).gr gs) (e := e)
      (es := List.zipWith (fun e g => e / 2 ^ g) es gs) ((pr_nonneg _).trans (h m0)) fun m => (pr_mono fun c hc hd =>
        hc (Doomed.gr _ es gs (by simpa using hl) hd)).trans (h m)
    simpa [Proto.gr] using this
theorem Doomed.mono : ∀ (p : Proto) (es es' : List ℚ), List.Forall₂ (· ≤ ·) es es' → Doomed p es → Doomed p es'
  | .done _, _, _, _, h => by simpa [Doomed] using h
  | @Proto.round _ _ _ _, [], _, _, h => h.elim
  | @Proto.round _ _ _ _, _ :: _, [], hl, _ => by simp at hl
  | @Proto.round M C _ next, e :: es, e' :: es', hl, h => fun m =>
    ((pr_mono fun c hc hd => hc (Doomed.mono _ es es' (List.forall₂_cons.1 hl).2 hd)).trans (h m)).trans
      (List.forall₂_cons.1 hl).1
end AesProofSig
#print axioms AesProofSig.Pub.rbr_set
#print axioms AesProofSig.Pub.rbr_tuple
#print axioms AesProofSig.Pub.complete
