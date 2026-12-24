import DescentBackEnd
import LayeredCircuitFormat
import FlatWalletOracleProof

/-! The layered front end composed with the back end of `DescentBackEnd`: soundness, and a sample ξ uniform in K0.
Every shape (structure `TS`) gives back-end data (structure `TD`). In between come the ways of reading challenges, grinding, and the descent in both directions. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts PinRoundKnowledge Fold Pt
open UniformProbability (Pr Pr_mono Pr_false)

section Xi
variable {F K0 : Type} [Field F] [Fintype F] [Field K0] [Algebra F K0] [Fintype K0] {t : ℕ}
/-- the elements of degree t -/
noncomputable def Xi (F K0 : Type) [Field F] [Field K0] [Algebra F K0] [Fintype K0] (t : ℕ) : Finset K0 :=
  univ.filter fun ξ => t ≤ (minpoly F ξ).natDegree

def xiB (q t : ℕ) : ℕ := q ^ t - t / 2 * ∑ d ∈ range (t / 2 + 1), q ^ d

lemma xi_card (ht : finrank F K0 = t) : xiB (Fintype.card F) t ≤ (Xi F K0 t).card := by
  classical
  have : Module.Finite F K0 := Module.Finite.of_finite
  have c := card_filter_add_card_filter_not (s := (univ : Finset K0)) fun ξ => t ≤ (minpoly F ξ).natDegree
  rw [card_univ, Module.card_eq_pow_finrank (K := F), ht] at c
  set N := univ.filter fun ξ : K0 => ¬ t ≤ (minpoly F ξ).natDegree
  have hN : ∀ p ∈ N.image (minpoly F), p.Monic ∧ p.natDegree ≤ t / 2 := fun p hp => by
    obtain ⟨ξ, h, rfl⟩ := mem_image.1 hp
    have hi : IsIntegral F ξ := Algebra.IsIntegral.isIntegral ξ
    refine ⟨minpoly.monic hi, ?_⟩
    obtain ⟨e, he⟩ := minpoly.degree_dvd hi
    have h1 := (mem_filter.1 h).2
    rw [ht] at he
    have : 2 ≤ e := by
      rcases e with _ | _ | e <;> omega
    have := Nat.mul_le_mul_left (minpoly F ξ).natDegree this
    omega
  have k := card_le_mul_card_image (f := minpoly F) N (t / 2) fun p hp => by
    refine (card_le_card (t := (p.aroots K0).toFinset) fun ξ h => ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hN p hp).2)))
    have e := (mem_filter.1 h).2
    have := minpoly.aeval F ξ
    rw [e] at this
    simp [(hN p hp).1.ne_zero, this]
  have := k.trans (Nat.mul_le_mul_left _ (monic_card _ _ hN))
  unfold xiB Xi
  omega

variable {ι R J G Ω Ω' : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J] [AddCommGroup G] [Module F G]
  [Finite G] [Fintype Ω] [Fintype Ω']
lemma Pr_inj {f : Ω → Ω'} (hf : Function.Injective f) (p : Ω → Prop) : Pr (fun c' => ∃ c, f c = c' ∧ p c) ≤ Pr p := by
  classical
  rcases isEmpty_or_nonempty Ω with e | e
  · rw [Pr_false fun _ ⟨c, _⟩ => e.elim c]; exact UniformProbability.Pr_nonneg _
  unfold Pr
  refine div_le_div₀ (by positivity) ?_ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_le_of_injective f hf)
  exact_mod_cast le_trans (card_le_card fun c' h => by simpa [and_comm] using h) (card_image_le (f := f))
/-- pins drawn from a larger set, not refused: the share of the rest is added -/
theorem PinOK.widen {ξ : Ω' → J → K0} {φ : Ω' → J → R → K0} {x : ι → F} {v : ι → R → F} {κ a D' σ0 : ℕ}
    {e g δ : ℚ} {f : Ω → Ω'} (hf : Function.Injective f) (hδ : Pr (fun c' => ¬ ∃ c, f c = c') ≤ δ)
    (h : SampledLists.PinOK G (fun ω => ξ (f ω)) (fun ω => φ (f ω)) x v κ a D' σ0 e g) :
    SampledLists.PinOK G ξ φ x v κ a D' σ0 (e + δ) g := by
  obtain ⟨bad, a1, a2⟩ := h
  refine ⟨_, Pr_or ((Pr_inj hf bad).trans a1) hδ, fun ω n => ?_⟩
  obtain ⟨c, rfl⟩ := not_not.1 (not_or.1 n).2
  exact a2 c fun b => n (.inl ⟨c, rfl, b⟩)

/-- the pin of the back end of TS from raw coins (ξ, φ) ∈ K0 × K0^R -/
theorem CertT.raw [DecidableEq R] {n k a L η l0 l1 D' s0 : ℕ} (H : CertT n k a L t η l0 l1 D' s0)
    (hF : Fintype.card F = 2 ^ L) (hK : finrank F K0 = t) (hι : Fintype.card ι = n) {δ : ℚ}
    (h1 : 2 ^ (L * t - 1) ≤ xiB (2 ^ L) t) (h2 : 1 - (xiB (2 ^ L) t : ℚ) / ((2 ^ L) ^ t : ℕ) ≤ δ)
    (x : ι → F) (v : ι → R → F) :
    SampledLists.PinOK (Fin η → F) (fun (ω : K0 × (R → K0)) (_ : Unit) => ω.1) (fun ω _ => ω.2)
      x v (k - 1) a D' s0 (1 / 2 ^ l0 + δ) (1 / 2 ^ l1) := by
  classical
  have : Module.Finite F K0 := Module.Finite.of_finite
  have c := xi_card hK
  rw [hF] at c
  refine PinOK.widen (f := fun ω : Unit → Xi F K0 t × (R → K0) => ((ω ()).1.1, (ω ()).2))
    (fun a b e => funext fun _ => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e :))
    (le_trans ?_ h2) (H F ι R K0 _ hF hK hι (fun ξ h => (mem_filter.1 h).2) (h1.trans c) x v)
  refine (Pr_step (fun ξ : K0 => ξ ∉ Xi F K0 t) _ (c := 0) le_rfl fun ξ h =>
    le_of_eq (Pr_false fun φ n => n ⟨fun _ => (⟨ξ, not_not.1 h⟩, φ), rfl⟩)).trans ?_
  have k := card_filter_add_card_filter_not (s := (univ : Finset K0)) fun ξ => ξ ∈ Xi F K0 t
  rw [filter_univ_mem, card_univ] at k
  unfold Pr
  rw [add_zero, ← hF, ← hK, ← Module.card_eq_pow_finrank, hK, hF, le_sub_iff_add_le', ← add_div,
    div_le_one (by exact_mod_cast Fintype.card_pos)]
  norm_cast
  exact le_trans (add_le_add c (by convert le_rfl)) k.le
end Xi

namespace Pt
variable {α : Type}
/-- t' reads its coins from raw coins: d c' = none is a refusal, and d does not raise densities -/
inductive Wid (rej : α) : Pt α → Pt α → Prop
  | ret {a} : Wid rej (ret a) (ret a)
  | round {ε M C C' fin fin' k k'} (d : C' → Option C) :
      (∀ p, @Pr C' fin' (fun c' => ∃ c, d c' = some c ∧ p c) ≤ @Pr C fin p) →
      (∀ m c' c, d c' = some c → Wid rej (k m c) (k' m c')) → (∀ m c', d c' = none → k' m c' = ret rej) →
      Wid rej (round ε M C fin k) (round ε M C' fin' k')
theorem Wid.refl (rej : α) : ∀ t, Wid rej t t
  | .ret _ => .ret
  | .round _ _ _ _ k => .round some (fun p => by simp) (fun m c _ e => Option.some.inj e ▸ Wid.refl rej (k m c))
      fun _ _ e => nomatch e
open Classical in
/-- readers: refusal off a set; a balanced map -/
lemma rd_sub {C : Type} [Fintype C] (Z : Finset C) (p : Z → Prop) :
    Pr (fun c' => ∃ c, (if h : c' ∈ Z then some ⟨c', h⟩ else none) = some c ∧ p c) ≤ Pr p :=
  (Pr_mono fun c' ⟨c, a, b⟩ => ⟨c, by split_ifs at a; cases a; rfl, b⟩).trans (Pr_inj Subtype.val_injective p)
lemma rd_bal {C C' : Type} [Fintype C] [Fintype C'] {f : C' → C} (h : Bal f) (p : C → Prop) :
    Pr (fun c' => ∃ c, some (f c') = some c ∧ p c) ≤ Pr p := by simpa using (h.pr p).le
theorem Wid.ok {P : α → Prop} {rej : α} (hr : P rej) {S} {t t' : Pt α} (w : Wid rej t t')
    (h : Holds P t ∧ LabS S t) : Holds P t' ∧ LabS S t' := by
  refine h.imp ?_ ?_ <;> clear h
  · induction w with
    | ret => exact id
    | round d h1 _ h3 ih =>
      rintro (_ | ⟨bad, a, b⟩)
      refine .round _ (fun m => (h1 (bad m)).trans (a m)) fun m c' n => ?_
      rcases e : d c' with _ | c
      · rw [h3 m c' e]; exact .ret hr
      · exact ih m c' c e (b m c fun z => n ⟨c, e, z⟩)
  · induction w with
    | ret => exact id
    | round d h1 _ h3 ih =>
      rintro (_ | ⟨a, b⟩)
      refine .round a fun m c' => ?_
      rcases e : d c' with _ | c
      · rw [h3 m c' e]; exact .ret
      · exact ih m c' c e (b m c)
/-- fractional grinding: 64 more bits must lie below thr ε -/
def grindT (N : Type) (rej : α) (thr : ℚ → ℕ) : Pt α → Pt α
  | ret a => ret a
  | round ε M C fin k => round (ε * thr ε / 2 ^ 64) (M × N) (C × Fin (2 ^ 64))
      (@instFintypeProd _ _ fin _) fun m c => if (c.2 : ℕ) < thr ε then grindT N rej thr (k m.1 c.1) else ret rej
lemma Pr_thr {C : Type} [Fintype C] (p : C → Prop) (n t : ℕ) :
    Pr (fun c : C × Fin n => p c.1 ∧ (c.2 : ℕ) < t) ≤ Pr p * t / n := by
  classical
  rw [Pr_eq_Ex, Ex_prod, Pr_eq_Ex, mul_div_assoc, mul_comm, ← Ex_mul]
  refine Ex_mono fun a => (Pr_eq_Ex _).ge.trans ?_
  by_cases h : p a
  · simp only [h, true_and, ite_true, mul_one]
    unfold Pr
    rw [Fintype.card_fin]
    gcongr
    exact le_trans (by convert (Fin.card_filter_val_lt (n := n) (m := t)).le) (min_le_right _ _)
  · rw [Pr_false fun _ k => h k.1]; simp [h]
theorem sr_grindT {P : α → Prop} (N : Type) {rej : α} (hr : P rej) {thr S} {e : ℚ} (he : 0 ≤ e)
    (hg : ∀ ε ∈ S, ε * thr ε / 2 ^ 64 ≤ e) {t : Pt α} (h : Holds P t ∧ LabS S t) {n v}
    (hv : SRVal P [grindT N rej thr t] n v) : v ≤ n * e := by
  have a : ∀ {t : Pt α}, Holds P t → Holds P (grindT N rej thr t) := fun h => by
    induction h with
    | ret h => exact .ret h
    | @round ε M C fin k bad h1 _ ih =>
      refine .round (fun m c => bad m.1 c.1 ∧ (c.2 : ℕ) < thr ε) (fun m => (Pr_thr (bad m.1) _ _).trans ?_)
        fun m c hc => ?_
      · rw [Nat.cast_pow, Nat.cast_ofNat]; gcongr; exact h1 _
      · split_ifs with e
        exacts [ih _ _ fun b => hc ⟨b, e⟩, .ret hr]
  have b : ∀ {t : Pt α}, LabS S t → Lab e (grindT N rej thr t) := fun h => by
    induction h with
    | ret => exact .ret
    | round h _ ih =>
      refine .round (hg _ h) fun m c => ?_
      split_ifs
      exacts [ih _ _, .ret]
  exact sr_sound he hv fun _ ht => List.mem_singleton.1 ht ▸ ⟨a h.1, b h.2⟩
end Pt

section Desc
variable {K I : Type} [Field K] [Fintype K] [Fintype I] (fr : RingAut K)
/-- the descent with a rider, both directions -/
theorem desc_rd (Om : I → K) (ρ : K) : ∀ hs T (s : (ℕ → I → K) × K), Steps T hs → (∀ o, T ≤ o → s.1 o = 0) →
    (s.2 ≠ ∑ o ∈ range T, ∑ i, s.1 o i * (fr ^ o) (Om i) + ρ →
      Holds (fun s => s.2 ≠ ∑ i, s.1 0 i * Om i + ρ) (desc fr hs s)) ∧
    (s.2 = ∑ o ∈ range T, ∑ i, s.1 o i * (fr ^ o) (Om i) + ρ →
      Wins (fun s => s.2 = ∑ i, s.1 0 i * Om i + ρ) (desc fr hs s))
  | [], _, _, rfl, _ => ⟨fun h => .ret (by simpa using h), fun h => .ret (by simpa using h)⟩
  | h :: t, T, s, ⟨a, b⟩, z => by
    rw [sum_subset (range_subset_range.2 a) fun o _ c => by simp [z o (by simpa using c)], sum_range_add]
    set m0 := ∑ o ∈ range h, ∑ i, (fr⁻¹ ^ h) (s.1 (h + o) i) * (fr ^ o) (Om i) with hm
    have k : ∑ o ∈ range h, ∑ i, s.1 (h + o) i * (fr ^ (h + o)) (Om i) = (fr ^ h) m0 := by
      simp only [hm, map_sum, map_mul, pow_inv_pow, pow_add, RingAut.mul_apply']
    have k2 : ∀ x, ∑ o ∈ range h, ∑ i, (if o < h then s.1 o i + x * (fr⁻¹ ^ h) (s.1 (h + o) i) else 0) *
        (fr ^ o) (Om i) = ∑ o ∈ range h, ∑ i, s.1 o i * (fr ^ o) (Om i) + x * m0 := fun x => by
      rw [hm, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun o c => ?_
      simp only [mem_range.1 c, ite_true, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    have ih := fun m x => desc_rd Om ρ t h (fun o i => if o < h then s.1 o i + x * (fr⁻¹ ^ h) (s.1 (h + o) i)
      else 0, s.2 - (fr ^ h) m + x * m) b fun o c => funext fun i => ite_eq_right (by omega)
    simp only [k2] at ih
    rw [k]
    refine ⟨fun e => .round _ (fun m => Pr_one fun x y p q => ?_) fun m x n => (ih m x).1 n,
      fun e => .round m0 fun x => (ih m0 x).2 (by rw [e]; ring)⟩
    by_contra d
    obtain rfl : m = m0 := mul_left_cancel₀ (sub_ne_zero.2 d) (by linear_combination p - q)
    exact e (by linear_combination p)
lemma desc_triv' : ∀ hs (s : (ℕ → I → K) × K), Wins (fun _ => True) (desc fr hs s)
  | [], _ => .ret trivial
  | _ :: t, _ => .round 0 fun _ => desc_triv' t _
lemma lab_desc {S} (h : 1 / (Fintype.card K : ℚ) ∈ S) : ∀ hs (s : (ℕ → I → K) × K), LabS S (desc fr hs s)
  | [], _ => .ret
  | _ :: t, _ => .round h fun _ _ => lab_desc h t _
end Desc

namespace BuiltInstances
open MaskedFront
variable {F Kp J : Type} [Field F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Fintype J] [Algebra Z2 Kp]
lemma lift_ex {zt : J → Kp} {D : ℕ} (hK : finrank F Kp = D) (h : Sep F zt D) (B : J → Kp) :
    ∃ f : F[X], aeval zt f = B ∧ f.natDegree ≤ D * Fintype.card J - 1 := by
  have : Module.Finite F Kp := Module.Finite.of_finite
  obtain ⟨f, hf⟩ := sep_surj h hK B
  have m : ∀ i, (minpoly F (zt i)).Monic := fun i => minpoly.monic (.of_finite F _)
  have M := monic_prod_of_monic univ _ fun i _ => m i
  refine ⟨f %ₘ ∏ i, minpoly F (zt i), funext fun j => ?_, ?_⟩
  · rw [aeval_pi', aeval_modByMonic_eq_self_of_root, hf]
    rw [map_prod]; exact prod_eq_zero (mem_univ j) (minpoly.aeval _ _)
  · have a := degree_modByMonic_lt f M
    have b : (∏ i, minpoly F (zt i)).natDegree ≤ D * Fintype.card J := by
      rw [natDegree_prod_of_monic _ _ fun i _ => m i]
      exact (sum_le_card_nsmul _ _ D fun i _ => (minpoly.natDegree_le _).trans hK.le).trans (by simp [mul_comm])
    by_cases z : f %ₘ ∏ i, minpoly F (zt i) = 0
    · simp [z]
    · have := natDegree_lt_natDegree z a; omega
/-- steps of the descent: T → ceil(T/2) -/
def halves : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, T => (T + 1) / 2 :: halves n ((T + 1) / 2)
lemma halves_ok : ∀ n T, 1 ≤ T → T ≤ 2 ^ n → Steps T (halves n T)
  | 0, _, a, b => le_antisymm b a
  | n + 1, T, a, b => ⟨by omega, halves_ok n _ (by omega) (by rw [pow_succ] at b; omega)⟩

/-- shape of the back end of TS: k = b D |J|; any block polynomial, any non-conjugate nodes -/
structure TS (F Kp J U : Type) [Field F] [Field Kp] [Algebra F Kp] [Fintype J] [Algebra Z2 Kp] (b D : ℕ) where
  e : Basis U Z2 Kp
  h7 : finrank Z2 Kp ≤ 2 ^ 7
  hK : finrank F Kp = D
  T : F[X]
  hT : Blk T b
  Xc : Fin b → F[X]
  hX : ∀ c, (Xc c).degree = (c : ℕ)
  zt : J → Kp
  hz : ∀ j, D ≤ (minpoly F (zt j)).natDegree
  hi : Function.Injective fun j => minpoly F (zt j)

variable {K K0 W Wr Tm R Ω X Qs U ι : Type} [Field K] [Fintype K] [Algebra Z2 K] [AddCommGroup W] [Module K W]
  [Fintype U] [DecidableEq U] [DecidableEq J] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Field K0]
  [Algebra F K0] [Finite K0] [Fintype Ω] [Fintype Qs] {b D l : ℕ} (S : TS F Kp J U b D)
  (fr : X → Pt (St K W Wr Tm l)) (cst : X → Cube l → W) (emb : R × Fin b × J → U → Cube l → W)
  (pos : Qs → Finset F)
variable (Ω K0) in
noncomputable def TS.td : TD Z2 F R J K K0 Kp Ω X (St K W Wr Tm l) Qs U b :=
  have := ch2 Kp
  have : Module.Finite Z2 Kp := Module.Finite.of_finite
  have : Module.Finite F Kp := Module.Finite.of_finite
  { front := fun st _ _ => (fr st).bind fun s => ret { s with v := s.v - ∑ c, ten eqw s.τ c * s.U c (cst st c) }
    ck := fun _ s => s.ok
    val := (·.v)
    Wt := fun s p u => ∑ c, ten eqw s.τ c * s.U c (emb p u c)
    e := S.e
    es := (Algebra.traceForm Z2 Kp).dualBasis (traceForm_nondegenerate _ _) S.e
    dual := fun c c' => by
      rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]; simp [eq_comm]
    fr := frobeniusEquiv Kp 2
    hfr := fun o a => by
      induction o with
      | zero => simp
      | succ o ih => rw [pow_succ', RingAut.mul_apply', ih, pow_succ, pow_mul]; simp [frobenius_def]
    hs := halves 7 (finrank Z2 Kp)
    steps := halves_ok _ _ Module.finrank_pos S.h7
    T := S.T, hT := S.hT, Xc := S.Xc, hX := S.hX
    Xs := (dual_exists S.hT S.hX).choose
    hS := (dual_exists S.hT S.hX).choose_spec.2
    zt := S.zt
    lift := fun B => (lift_ex S.hK (sep_of S.hz S.hi) B).choose
    hl := fun B => (lift_ex S.hK (sep_of S.hz S.hi) B).choose_spec.1
    dB := D * Fintype.card J - 1
    hB := fun B => (lift_ex S.hK (sep_of S.hz S.hi) B).choose_spec.2
    dh := 2 * (D * Fintype.card J - 1)
    Zs := Xi F Kp D
    pos := pos }

variable (ι) in
/-- front fr, then the back end of TS; k = b k1, k1 = D |J|; the leaf: accepted ⟹ the extracted bits satisfy Rel -/
noncomputable def TS.tree (ξ : Ω → Unit → K0) (φ : Ω → Unit → R → K0) (Rel : X → (R × Fin b × J → U → Z2) → Prop)
    (η a σ0 : ℕ) (εp εg εQ : ℚ) : Pt Prop :=
  ((S.td K0 Ω fr cst emb pos).back η (b * (D * Fintype.card J) - 1)).tree ι ξ φ a εp
    (((2 * (D * Fintype.card J - 1) + σ0 : ℕ) : ℚ) / (Xi F Kp D).card) εg εQ fun st acc good => acc → good fun π =>
      Rel st fun p u => S.e.repr (Om S.T S.Xc S.zt π p.1 p.2.1 p.2.2) u

theorem TS.sound {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {Rel : X → (R × Fin b × J → U → Z2) → Prop}
    {η a σ0 : ℕ} {εp εg εQ : ℚ} (hσ : σ0 < D)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) ξ φ x v (b * (D * Fintype.card J) - 1) a D σ0 εp εg)
    (H : ∀ st B, Holds (fun s => ¬ Rel st B → s.ok → s.v ≠ ∑ c, ten eqw s.τ c *
      s.U c (cst st c + ∑ p, ∑ u, algebraMap Z2 K (B p u) • emb p u c)) (fr st))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (S.tree ι fr cst emb pos ξ φ Rel η a σ0 εp εg εQ) := by
  have := (S.td K0 Ω fr cst emb pos).back_end_terminal_sound η _ ξ φ Rel (fun j => gen_of_minpoly (S.hz j)) hσ hpin
    (fun ζ h => gen_of_minpoly (mem_filter.1 h).2) (fun st _ _ B => (H st B).bind fun s h =>
      .ret fun n c z => h n c ?_) hQ hQ0
  · rw [max_eq_left] at this
    · exact this
    show _ - 1 + _ ≤ 2 * (D * Fintype.card J - 1)
    have : (b * (D * Fintype.card J) - 1) / b ≤ D * Fintype.card J - 1 := by
      rcases Nat.eq_zero_or_pos (D * Fintype.card J) with e | e
      · simp [e]
      · have := S.hT.pos
        exact Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (Nat.sub_lt (by positivity) one_pos))
    show D * Fintype.card J - 1 + _ ≤ _
    omega
  · have z : s.v - ∑ c, ten eqw s.τ c * s.U c (cst st c) =
      ∑ p, ∑ u, B p u • ∑ c, ten eqw s.τ c * s.U c (emb p u c) := z
    rw [sub_eq_iff_eq_add'.1 z]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, Algebra.smul_def (R := Z2)]
    congr 1
    symm
    iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => by ring
theorem TS.lab {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {Rel η a σ0} {εp εg εQ : ℚ} {L}
    (H : ∀ st, LabS L (fr st)) (h : ∀ ε ∈ [εp, εg, εQ, 0, 1 / (Fintype.card Kp : ℚ),
      ((2 * (D * Fintype.card J - 1) + σ0 : ℕ) : ℚ) / (Xi F Kp D).card], ε ∈ L) :
    LabS L (S.tree ι fr cst emb pos ξ φ Rel η a σ0 εp εg εQ) := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨a, b, c, d, e, f, -⟩ := h
  exact .round a fun _ _ => .round d fun _ _ => LabS.bind (LabS.bind ((H _).bind fun _ => .ret) fun _ =>
    .round e fun _ _ => (lab_desc _ e _ _).bind fun _ => .ret) fun _ =>
    .round f fun _ _ => .round b fun _ _ => .round c fun _ _ => .ret

variable {G I P : Type} [Fintype G] [DecidableEq G] [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm]
  [Fintype I] [Fintype P] [DecidableEq P] {N : ℕ}
def rowT (c0 : Cube l → G → Z2) (cell : Cube l → G → Option (P × U)) (B : P → U → Z2) (c : Cube l) (g : G) : Z2 :=
  c0 c g + (cell c g).elim 0 fun a => B a.1 a.2
def embT (K : Type) [Field K] (cell : Cube l → G → Option (P × U)) (p : P) (u : U) (c : Cube l) (g : G) : K :=
  if cell c g = some (p, u) then 1 else 0
lemma rowT_eq (c0 : Cube l → G → Z2) (cell : Cube l → G → Option (P × U)) (B c) : upb K (rowT c0 cell B c) =
    upb K (c0 c) + ∑ p, ∑ u, algebraMap Z2 K (B p u) • embT K cell p u c := by
  funext g
  simp only [upb, rowT, embT, map_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases cell c g with _ | ⟨i, u⟩ <;> simp [ite_and]
theorem Circ.front_ok (C : Circ K G Wr Tm I l N) (b : Cube l → G → Z2) : Holds (fun s => ¬ C.Rel b → s.ok →
    s.v ≠ ∑ c, ten eqw s.τ c * s.U c (upb K (b c))) (front C.p C.top C.lay (N + 1)) := by
  by_cases r : C.Rel b
  · exact (Holds.round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity)
      fun _ _ _ => runs_triv _ _ _ _).mono fun _ _ n => absurd r n
  refine ((layered_front (x := fun i c => upb K (C.bw b i c)) (fun i _ => ⟨C.lay_true b i, by
    simp only [Circ.lay]; split_ifs <;> omega⟩) (by simp [Circ.lay]) (fun _ => C.sums b) (fun _ => C.vws b)
    C.sched).1 fun z => r ⟨z.1, fun c j => ?_⟩).mono fun s ⟨V, e, h⟩ _ => by rw [e]; exact h
  have : (∑ i, C.bX i • lft K (C.je j i)) (upb K _) = 0 := z.2 c j
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lft_up, smul_eq_mul] at this
  exact congrFun ((FlatSoundness.packed_zero C.ind _).1 this)

/-- **The front end with the back end of TS**, for any circuit and program -/
theorem layered_front_t [DecidableEq R] (C : X → Circ K G Wr Tm I l N) (cell : Cube l → G → Option ((R × Fin b × J) × U))
    {ξ : Ω → Unit → K0} {φ : Ω → Unit → R → K0} {η a σ0 : ℕ} {εp εg εQ : ℚ} (hσ : σ0 < D)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) ξ φ x v (b * (D * Fintype.card J) - 1) a D σ0 εp εg)
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (S.tree ι (fun st => front (C st).p (C st).top (C st).lay (N + 1)) (fun st c => upb K ((C st).c0 c))
      (embT K cell) pos ξ φ (fun st B => (C st).Rel (rowT (C st).c0 cell B)) η a σ0 εp εg εQ) :=
  S.sound _ _ _ _ hσ hpin (fun st B => by
    simpa only [rowT_eq] using (C st).front_ok (rowT (C st).c0 cell B)) hQ hQ0
end BuiltInstances
end SampledLists
#print axioms SampledLists.CertT.raw
#print axioms SampledLists.Pt.Wid.ok
#print axioms SampledLists.Pt.sr_grindT
#print axioms SampledLists.BuiltInstances.layered_front_t
