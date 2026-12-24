import PolynomialCommitment
import PolynomialIop
open Finset Classical Polynomial
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

/-- Base-field typing by interpolation. -/
theorem Code.Good.typed {P : Type} [Fintype P] {c : Code F P} (h : c.Good) (K : Subfield F)
    (hg : ∀ x p, c.gen x p ∈ K) (f : P → F) (hf : f ∈ c.msgs) (S : Finset c.I) (hS : c.A ≤ #S)
    (hu : ∀ x ∈ S, c.enc f x ∈ K) (p : P) : f p ∈ K := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K F).injective)
  have hπ' : ∀ a : K, π a = a := fun a => LinearMap.congr_fun hπ a
  have : f = fun p => (π (f p) : F) := h.eq hf (fun p hp => by simp [hf p hp])
      (lt_of_lt_of_le h.hA hS) fun x hx => by
    have e : c.enc f x = ∑ p, (⟨c.gen x p, hg x p⟩ : K) • f p :=
      sum_congr rfl fun p _ => mul_comm _ _
    have e1 : ((π (c.enc f x) : K) : F) = c.enc f x := congrArg Subtype.val (hπ' ⟨_, hu x hx⟩)
    rw [← e1, e, map_sum]
    simp only [map_smul, smul_eq_mul]
    push_cast
    exact sum_congr rfl fun p _ => mul_comm _ _
  rw [this]; exact (π (f p)).2

variable {m k0 : ℕ} (s : Sched F m) (ks : List ℕ) (R : Rel F (Idx m ks) k0)

/-- The whole verifier after the level-0 oracle (u, uG), ZK shape; pad holds the pads of the PIOP, pad8 those of the commitment opening. -/
noncomputable def iopZK (pad : ℕ → ℕ → Cl F (Idx m ks) k0 (F × (Idx m ks → F))) (pad8 : ℕ → Idx m ks → F)
    (u : Cube k0 → (s.code ks).I → F) (uG : (s.code ks).I → F) : Game :=
  R.piop (s.code ks).L (1, 0) pad (pcs s ks k0 pad8 u uG) true

/-- Non-ZK shape. -/
noncomputable def iop0 (u : Cube k0 → (s.code ks).I → F) : Game :=
  R.piop (s.code ks).L (1 : F) (fun _ _ => 0) (pcs0 s ks k0 u) false

theorem iopZK_sound (hs : s.Good ks) (hR : R.Good) (K : Subfield F)
    (hK : ∀ w ∈ K, ∑ i, R.bits w i * R.β i = w) (hg : ∀ x p, (s.code ks).gen x p ∈ K)
    (pad pad8 u uG) (hu : ∀ r x, u r x ∈ K) (h : ¬ Doomed (iopZK s ks R pad pad8 u uG)) :
    ∃ W G, (s.code ks).In (Sum.elim u fun _ : Unit => uG) (Sum.elim W fun _ => G) ∧ R.Valid W ∧
      (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 := by
  have ty : ∀ W G, (s.code ks).In (Sum.elim u fun _ : Unit => uG) (Sum.elim W fun _ => G) →
      (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 := by
    rintro W G ⟨S, hS, hW⟩
    have hW' : ∀ r, W r ∈ (s.code ks).msgs ∧ ∀ x ∈ S, (s.code ks).enc (W r) x = u r x := fun r => hW (.inl r)
    exact ⟨fun r => hs.head.typed K hg _ (hW' r).1 S hS fun x hx => (hW' r).2 x hx ▸ hu r x,
      fun r e => hs.head.eq (hW' r).1 (zero_mem _) (lt_of_lt_of_le hs.head.hA hS) fun x hx => by
        simp [(hW' r).2 x hx, e]⟩
  by_contra hn
  apply h
  have eta : ∀ ω : Cube k0 ⊕ Unit → Idx m ks → F,
      ω = Sum.elim (fun r => ω (.inl r)) fun _ => ω (.inr ()) := fun ω => by
    funext r; cases r <;> rfl
  apply R.piop_doomed _ _ _ _ (univ.filter ((s.code ks).In (Sum.elim u fun _ : Unit => uG)))
    (fun ω r => ω (.inl r)) (fun ω => evG (ω (.inr ()))) hR true
    (hs.head.list _ _ fun W hW => (mem_filter.mp hW).2) (fun ω => by simp [evG])
  · intro ω hω r p
    exact hK _ ((ty _ _ (eta ω ▸ (mem_filter.mp hω).2)).1 r p)
  · intro A c hc
    exact pcs_doomed s ks hs k0 _ _ _ _ _ fun W G hW => hc _ (mem_filter.mpr ⟨mem_univ _, hW⟩)
  · intro ω hω hv
    have := eta ω ▸ (mem_filter.mp hω).2
    exact hn ⟨_, _, this, hv, ty _ _ this⟩

theorem iop0_sound (hs : s.Good ks) (hR : R.Good) (K : Subfield F)
    (hK : ∀ w ∈ K, ∑ i, R.bits w i * R.β i = w) (hg : ∀ x p, (s.code ks).gen x p ∈ K)
    (u) (hu : ∀ r x, u r x ∈ K) (h : ¬ Doomed (iop0 s ks R u)) :
    ∃ W, (s.code ks).In u W ∧ R.Valid W ∧ (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 := by
  have ty : ∀ W, (s.code ks).In u W → (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 := by
    rintro W ⟨S, hS, hW'⟩
    exact ⟨fun r => hs.head.typed K hg _ (hW' r).1 S hS fun x hx => (hW' r).2 x hx ▸ hu r x,
      fun r e => hs.head.eq (hW' r).1 (zero_mem _) (lt_of_lt_of_le hs.head.hA hS) fun x hx => by
        simp [(hW' r).2 x hx, e]⟩
  by_contra hn
  apply h
  apply R.piop_doomed _ _ _ _ (univ.filter ((s.code ks).In u)) (fun ω => ω) (fun _ => LinearMap.id) hR false
    (hs.head.list _ _ fun W hW => (mem_filter.mp hW).2) (fun ω => rfl)
  · intro ω hω r p
    exact hK _ ((ty _ (mem_filter.mp hω).2).1 r p)
  · intro A c hc
    exact pcs0_doomed s ks hs k0 _ _ _ fun W hW => hc _ (mem_filter.mpr ⟨mem_univ _, hW⟩)
  · intro ω hω hv
    exact hn ⟨_, (mem_filter.mp hω).2, hv, ty _ (mem_filter.mp hω).2⟩

/-! ### Reed-Solomon in the novel basis -/

def tenC {P : Type} (t : F → P → F) : ∀ k, F → Cube k → P → F
  | 0, z, _, p => t z p
  | k + 1, z, c, p => (if c.1 then z else 1) * tenC t k (z ^ 2 + z) c.2 p

/-- ten(z)[p] = prod_b s_b(z)^(p_b), s_0 = z, s_(b+1) = s_b^2 + s_b, low bits first. -/
def ten (m : ℕ) : ∀ ks, F → Idx m ks → F
  | [], z, c => tenC (fun _ (_ : Unit) => 1) m z c ()
  | k :: ks, z, c => tenC (ten m ks) k z c.1 c.2

/-- The integer whose low k bits are c and whose higher part is n. -/
def valC : ∀ k, Cube k → ℕ → ℕ
  | 0, _, n => n
  | k + 1, c, n => (if c.1 then 1 else 0) + 2 * valC k c.2 n
/-- The position p of an index, as an integer. -/
def pos (m : ℕ) : ∀ ks, Idx m ks → ℕ
  | [], c => valC m c 0
  | k :: ks, c => valC k c.1 (pos m ks c.2)

theorem valC_lt (N n : ℕ) : ∀ k c, valC k c n < N * 2 ^ k ↔ n < N
  | 0, _ => by simp [valC]
  | k + 1, c => by
      rw [← valC_lt N n k c.2, valC, pow_succ, ← mul_assoc]
      split_ifs <;> omega

theorem valC_surj {P : Type} {v : P → ℕ} {N : ℕ} (h : ∀ n < N, ∃ p, v p = n) :
    ∀ k, ∀ n < N * 2 ^ k, ∃ c p, valC k c (v p) = n
  | 0, n, hn => by
      obtain ⟨p, e⟩ := h n (by simpa using hn)
      exact ⟨(), p, e⟩
  | k + 1, n, hn => by
      obtain ⟨c, p, e⟩ := valC_surj h k (n / 2) (by rw [pow_succ, ← mul_assoc] at hn; omega)
      refine ⟨(decide (n % 2 = 1), c), p, ?_⟩
      simp only [valC, e, decide_eq_true_eq]
      split_ifs <;> omega

theorem pos_surj (m : ℕ) : ∀ ks : List ℕ, ∀ n < 2 ^ m * 2 ^ ks.sum, ∃ p, pos m ks p = n
  | [], n, hn => by
      obtain ⟨c, -, e⟩ := valC_surj (v := fun _ : Unit => 0) (N := 1) (fun n hn => ⟨(), by omega⟩) m n (by simpa using hn)
      exact ⟨c, e⟩
  | k :: ks, n, hn => by
      obtain ⟨c, p, e⟩ := valC_surj (pos_surj m ks) k n (by
        rwa [List.sum_cons, pow_add, mul_comm (2 ^ k), ← mul_assoc] at hn)
      exact ⟨(c, p), e⟩

/-- Every vector is the coefficient vector of a polynomial, of degree below n if it vanishes at positions from n on. -/
def PolyRep {P : Type} [Fintype P] (t : F → P → F) (v : P → ℕ) : Prop :=
  ∀ f : P → F, ∃ p : F[X], (∀ n, (∀ i, n ≤ v i → f i = 0) → p = 0 ∨ p.natDegree < n) ∧
    (∀ z, p.eval z = ∑ i, f i * t z i) ∧ (p = 0 → f = 0)

theorem card_cube : ∀ k, Fintype.card (Cube k) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      have := Fintype.card_prod Bool (Cube k)
      rw [card_cube k, Fintype.card_bool, ← pow_succ'] at this
      exact this

theorem tenC_rep {P : Type} [Fintype P] {t : F → P → F} {v : P → ℕ} (h : PolyRep t v) : ∀ k (f : Cube k → P → F),
    ∃ p : F[X], (∀ n, (∀ c i, n ≤ valC k c (v i) → f c i = 0) → p = 0 ∨ p.natDegree < n) ∧
      (∀ z, p.eval z = ∑ c, ∑ i, f c i * tenC t k z c i) ∧ (p = 0 → ∀ c, f c = 0)
  | 0, f => by
      obtain ⟨p, d, e, z⟩ := h (f ())
      exact ⟨p, fun n hn => d n (hn ()), fun x => by rw [sum_cube0]; exact e x, fun h _ => z h⟩
  | k + 1, f => by
      obtain ⟨p0, d0, e0, z0⟩ := tenC_rep h k fun c => f (false, c)
      obtain ⟨p1, d1, e1, z1⟩ := tenC_rep h k fun c => f (true, c)
      have hd : (X ^ 2 + X : F[X]).natDegree = 2 := by compute_degree!
      have cz : ∀ p : F[X], p.comp (X ^ 2 + X) = 0 → p = 0 := fun p hp => by
        rcases comp_eq_zero_iff.mp hp with h | ⟨-, h⟩
        · exact h
        · rw [h, natDegree_C] at hd; omega
      refine ⟨p0.comp (X ^ 2 + X) + X * p1.comp (X ^ 2 + X), fun n hn => ?_, ?_, ?_⟩
      · have a0 := d0 ((n + 1) / 2) fun c i hi => hn (false, c) i (by simp only [valC]; split_ifs <;> omega)
        have a1 := d1 (n / 2) fun c i hi => hn (true, c) i (by simp only [valC, if_true]; omega)
        have h1 := natDegree_add_le (p0.comp (X ^ 2 + X)) (X * p1.comp (X ^ 2 + X))
        have h2 : (X * p1.comp (X ^ 2 + X)).natDegree ≤ 1 + p1.natDegree * 2 :=
          le_trans natDegree_mul_le (by rw [natDegree_X, natDegree_comp, hd])
        rw [natDegree_comp, hd] at h1
        rcases a1 with rfl | a1
        · rw [zero_comp, mul_zero, add_zero, natDegree_comp, hd]
          rcases a0 with rfl | a0
          exacts [.inl zero_comp, .inr (by omega)]
        · rcases a0 with rfl | a0
          · rw [natDegree_zero] at h1; exact .inr (by omega)
          · exact .inr (by omega)
      · intro z
        rw [sum_cubeS, eval_add, eval_mul, eval_comp, eval_comp, e0, e1, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun c _ => ?_
        simp [tenC, mul_sum, mul_left_comm]
      · intro h0
        have h1 : p1 = 0 := by
          by_contra hp
          have := congrArg natDegree (eq_neg_of_add_eq_zero_left h0)
          rw [natDegree_neg, natDegree_X_mul (fun e => hp (cz _ e)), natDegree_comp, natDegree_comp, hd] at this
          omega
        rw [h1, zero_comp, mul_zero, add_zero] at h0
        rintro ⟨b, c⟩
        cases b
        exacts [z0 (cz _ h0) c, z1 h1 c]

theorem ten_rep (m : ℕ) : ∀ ks, PolyRep (ten (F := F) m ks) (pos m ks)
  | [] => fun f => by
      obtain ⟨p, d, e, z⟩ := tenC_rep (t := fun (_ : F) (_ : Unit) => (1 : F)) (v := fun _ => 0)
        (fun g => ⟨C (g ()), fun n hn => by
          rcases n with _ | n
          exacts [.inl (by rw [hn () le_rfl, C_0]), .inr (by simp)], by simp,
          fun h => funext fun _ => C_eq_zero.mp h⟩) m fun c _ => f c
      refine ⟨p, fun n hn => d n fun c _ => hn c, fun x => (e x).trans (sum_congr rfl fun c _ => ?_),
        fun h => funext fun c => congrFun (z h c) ()⟩
      simp [ten]
  | k :: ks => fun f => by
      obtain ⟨p, d, e, z⟩ := tenC_rep (ten_rep m ks) k fun c i => f (c, i)
      exact ⟨p, fun n hn => d n fun c i => hn (c, i), fun x => (e x).trans (Fintype.sum_prod_type
        (fun i : Cube k × Idx m ks => f i * ten m (k :: ks) x i)).symm,
        fun h => funext fun c => congrFun (z h c.1) c.2⟩

theorem PolyRep.roots {P : Type} [Fintype P] {t : F → P → F} {v : P → ℕ} (h : PolyRep t v) (n : ℕ) (f : P → F)
    (hs : ∀ i, ¬ v i < n → f i = 0) (hf : f ≠ 0) (Z : Finset F) (hZ : ∀ z ∈ Z, ∑ i, f i * t z i = 0) :
    #Z ≤ n - 1 := by
  obtain ⟨p, d, e, z⟩ := h f
  have := (d n fun i hi => hs i (not_lt.mpr hi)).resolve_left fun h => hf (z h)
  exact poly_roots p (fun h => hf (z h)) _ (by omega) Z fun x hx => by rw [e, hZ x hx]

theorem PolyRep.surj {P : Type} [Fintype P] {t : F → P → F} {v : P → ℕ} (h : PolyRep t v) (n : ℕ) (h0 : 0 < n)
    (hv : ∀ j < n, ∃ i, v i = j) (hq : n - 1 < Fintype.card F) (p : F[X]) (hp : p.natDegree ≤ n - 1) :
    ∃ f : P → F, (∀ i, ¬ v i < n → f i = 0) ∧ ∀ z, p.eval z = ∑ i, f i * t z i := by
  choose φ d e z using id h
  choose ι hι using fun j : Fin n => hv j j.2
  have inj : Function.Injective ι := fun a b hab => Fin.ext (by rw [← hι, ← hι, hab])
  have sup : ∀ (g : Fin n → F) i, ¬ v i < n → Function.extend ι g 0 i = 0 := fun g i hi =>
    Function.extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; exact hi (hι j ▸ j.2))
  have deg : ∀ g : Fin n → F, (φ (Function.extend ι g 0)).natDegree < n := fun g =>
    (d _ n fun i hi => sup g i (not_lt.mpr hi)).elim (fun e => by rw [e, natDegree_zero]; exact h0) id
  have ext : ∀ a b : F[X], a.natDegree < n → b.natDegree < n →
      (fun i : Fin n => a.coeff i) = (fun i : Fin n => b.coeff i) → a = b := by
    intro a b ha hb hab
    ext i
    by_cases hi : i < n
    · exact congrFun hab ⟨i, hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hinj : Function.Injective fun g : Fin n → F => fun i : Fin n => (φ (Function.extend ι g 0)).coeff i := by
    intro f g hfg
    have := ext _ _ (deg f) (deg g) hfg
    have hz : Function.extend ι f 0 - Function.extend ι g 0 = 0 := by
      by_contra hne
      have := h.roots n _ (fun i hi => by simp [sup f i hi, sup g i hi]) hne univ fun x _ => by
        simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, ← e, this, sub_self]
      rw [card_univ] at this; omega
    funext j
    simpa [inj.extend_apply, sub_eq_zero] using congrFun hz (ι j)
  obtain ⟨g, hg⟩ := Finite.injective_iff_surjective.mp hinj fun i => p.coeff i
  exact ⟨_, sup g, fun x => by rw [← ext _ _ (deg g) (by omega) hg, e]⟩

/-- The mutual correlated agreement conclusion of 2026/2056 for evaluation points w, with exceptional count N. -/
def MutualAgreement {ι : Type} [Fintype ι] (w : ι → F) (D A N : ℕ) : Prop :=
  ∀ f g : ι → F, ∃ E : Finset F, #E ≤ N ∧ ∀ z, z ∉ E → ∀ p : F[X], p.natDegree ≤ D →
    A ≤ #{i | p.eval (w i) = f i + z * g i} → ∃ p0 p1 : F[X], p0.natDegree ≤ D ∧ p1.natDegree ≤ D ∧
      ∀ i, p.eval (w i) = f i + z * g i → p0.eval (w i) = f i ∧ p1.eval (w i) = g i

structure Par (F : Type) where
  (t s g A N : ℕ)
  w : Fin t × Fin s → F

structure Par.Good (a : Par F) (D : ℕ) : Prop where
  inj : Function.Injective a.w
  hA : a.A ≤ a.t * a.s
  hA2 : 2 ≤ a.A
  hD : D < a.A
  john : a.t * a.s * D < a.A ^ 2
  mca : MutualAgreement a.w D a.A a.N

/-- Reed-Solomon codes and out-of-domain weights for every fold schedule. The final vector has nf entries. -/
def rs (m nf : ℕ) (par : List ℕ → Par F) : Sched F m where
  code ks := let a := par ks; let D := nf * 2 ^ ks.sum - 1
    { t := a.t, s := a.s, g := a.g, A := a.A, D := D, N := a.N,
      L := a.t * a.s * (a.A - D) / (a.A ^ 2 - a.t * a.s * D), gen := fun x => ten m ks (a.w x),
      sup := fun p => pos m ks p < nf * 2 ^ ks.sum }
  ood := ten m
  dO ks := nf * 2 ^ ks.sum - 1
  sup k ks c p := by
    show valC k c (pos m ks p) < nf * 2 ^ (k + ks.sum) ↔ _
    rw [pow_add, mul_comm (2 ^ k), ← mul_assoc, valC_lt]

theorem rs_code_good (m nf : ℕ) (h1 : 1 ≤ nf) (hn : nf ≤ 2 ^ m) (par : List ℕ → Par F) (ks)
    (h : (par ks).Good (nf * 2 ^ ks.sum - 1)) : ((rs m nf par).code ks).Good := by
  have h0 : 0 < nf * 2 ^ ks.sum := by positivity
  have hv : ∀ j < nf * 2 ^ ks.sum, ∃ p, pos m ks p = j := fun j hj =>
    pos_surj m ks j (lt_of_lt_of_le hj (Nat.mul_le_mul_right _ hn))
  have hpos : 0 < (par ks).t * (par ks).s := by have := h.hA; have := h.hA2; omega
  have hq : nf * 2 ^ ks.sum - 1 < Fintype.card F := by
    have := Fintype.card_le_of_injective _ h.inj
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    have := h.hA; have := h.hD; omega
  refine ⟨?_, h.hD, h.hA2, Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos, ?_, ?_⟩
  · intro f hm hf S hS
    refine le_trans (le_of_eq (card_image_of_injective S h.inj).symm) ((ten_rep m ks).roots _ f hm hf _ ?_)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact hS x hx
  · intro f g
    obtain ⟨E, hE, hz⟩ := h.mca f g
    refine le_trans (card_le_card ?_) hE
    intro z hb
    by_contra hn'
    simp only [mem_filter] at hb
    obtain ⟨S, hS, ⟨_, ⟨c, hm, rfl⟩, hc⟩, hbad⟩ := hb.2
    obtain ⟨p, d, e, -⟩ := ten_rep m ks c
    have dp : p.natDegree ≤ nf * 2 ^ ks.sum - 1 := by
      rcases d _ fun i hi => hm i (not_lt.mpr hi) with rfl | d
      exacts [by simp, by omega]
    have ag : ∀ i ∈ S, p.eval ((par ks).w i) = f i + z * g i := fun i hi => (e _).trans (hc i hi)
    obtain ⟨p0, p1, d0, d1, hp⟩ := hz z hn' p dp (le_trans hS (card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _, ag i hi⟩))
    obtain ⟨f0, m0, e0⟩ := (ten_rep m ks).surj _ h0 hv hq p0 d0
    obtain ⟨f1, m1, e1⟩ := (ten_rep m ks).surj _ h0 hv hq p1 d1
    exact hbad ⟨⟨_, ⟨f0, m0, rfl⟩, fun i hi => (e0 _).symm.trans (hp i (ag i hi)).1⟩,
      ⟨_, ⟨f1, m1, rfl⟩, fun i hi => (e1 _).symm.trans (hp i (ag i hi)).2⟩⟩
  · intro n hn
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt h.john)).mpr
    zify [h.john.le, h.hD.le]
    simpa [rs] using hn

theorem rs_good (m nf : ℕ) (h1 : 1 ≤ nf) (hn : nf ≤ 2 ^ m) (par : List ℕ → Par F) : ∀ ks,
    (∀ ks', ks' <:+ ks → (par ks').Good (nf * 2 ^ ks'.sum - 1)) → (rs m nf par).Good ks
  | [], h => rs_code_good m nf h1 hn par [] (h _ (List.suffix_refl _))
  | k :: ks, h => ⟨rs_code_good m nf h1 hn par _ (h _ (List.suffix_refl _)), (ten_rep m (k :: ks)).roots _,
      rs_good m nf h1 hn par ks fun ks' hk => h ks' (hk.trans (List.suffix_cons _ _))⟩

theorem tenC_mem (K : Subfield F) {P : Type} {t : F → P → F} (ht : ∀ z ∈ K, ∀ p, t z p ∈ K) :
    ∀ k, ∀ z ∈ K, ∀ c p, tenC t k z c p ∈ K
  | 0, z, hz, _, p => ht z hz p
  | k + 1, z, hz, c, p => K.mul_mem (by split_ifs; exacts [hz, K.one_mem])
      (tenC_mem K ht k _ (K.add_mem (K.pow_mem hz 2) hz) _ _)
theorem ten_mem (K : Subfield F) (m) : ∀ ks, ∀ z ∈ K, ∀ p, ten m ks z p ∈ K
  | [], z, hz, _ => tenC_mem K (fun _ _ _ => K.one_mem) _ z hz _ _
  | _ :: ks, z, hz, _ => tenC_mem K (ten_mem K m ks) _ z hz _ _

/-- Main soundness theorem (ZK shape): an accepted transcript without bad challenge has a valid witness in the level-0 list. -/
theorem mca_soundness_zk {nf : ℕ} (h1 : 1 ≤ nf) (hn : nf ≤ 2 ^ m) (par : List ℕ → Par F)
    (hp : ∀ ks', ks' <:+ ks → (par ks').Good (nf * 2 ^ ks'.sum - 1)) (hR : R.Good) (K : Subfield F)
    (hK : ∀ w ∈ K, ∑ i, R.bits w i * R.β i = w) (hw : ∀ x, (par ks).w x ∈ K)
    (pad pad8 u uG) (hu : ∀ r x, u r x ∈ K) (h : AcceptNoBad (iopZK (rs m nf par) ks R pad pad8 u uG)) :
    ∃ W G, ((rs m nf par).code ks).In (Sum.elim u fun _ : Unit => uG) (Sum.elim W fun _ => G) ∧ R.Valid W ∧
      (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 :=
  iopZK_sound _ ks R (rs_good m nf h1 hn par ks hp) hR K hK (fun x p => ten_mem K m ks _ (hw x) p) pad pad8 u uG hu
    (not_doomed_of_accept h)

theorem mca_soundness_plain {nf : ℕ} (h1 : 1 ≤ nf) (hn : nf ≤ 2 ^ m) (par : List ℕ → Par F)
    (hp : ∀ ks', ks' <:+ ks → (par ks').Good (nf * 2 ^ ks'.sum - 1)) (hR : R.Good) (K : Subfield F)
    (hK : ∀ w ∈ K, ∑ i, R.bits w i * R.β i = w) (hw : ∀ x, (par ks).w x ∈ K)
    (u) (hu : ∀ r x, u r x ∈ K) (h : AcceptNoBad (iop0 (rs m nf par) ks R u)) :
    ∃ W, ((rs m nf par).code ks).In u W ∧ R.Valid W ∧ (∀ r p, W r p ∈ K) ∧ ∀ r, u r = 0 → W r = 0 :=
  iop0_sound _ ks R (rs_good m nf h1 hn par ks hp) hR K hK (fun x p => ten_mem K m ks _ (hw x) p) u hu
    (not_doomed_of_accept h)

/-! ### The fixed point r_b = X^(2^b)/(1+X^(2^b)) -/
def fixpt : ∀ k, F → Pt F k
  | 0, _ => ()
  | k + 1, x => (x / (1 + x), fixpt k (x ^ 2))
/-- x^(binary value of c). -/
def mon : ∀ k, F → Cube k → F
  | 0, _, _ => 1
  | k + 1, x, c => (if c.1 then x else 1) * mon k (x ^ 2) c.2

theorem eqw_fixpt : ∀ k (x : F), 1 + x ≠ 0 → ∃ κ : F, κ ≠ 0 ∧ ∀ c, eqw (fixpt k x) c = κ * mon k x c
  | 0, _, _ => ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩
  | k + 1, x, hx => by
      obtain ⟨κ, hκ, e⟩ := eqw_fixpt k (x ^ 2) (fun h => hx (pow_eq_zero_iff (two_ne_zero) |>.mp
        (by linear_combination h + x * (two0 (F := F)))))
      refine ⟨κ / (1 + x), div_ne_zero hκ hx, ?_⟩
      rintro ⟨b, c⟩
      cases b
      · show (1 + x / (1 + x)) * eqw (fixpt k (x ^ 2)) c = _ * (1 * mon k (x ^ 2) c)
        rw [e]; field_simp
        linear_combination (x * mon k (x ^ 2) c) * (two0 (F := F))
      · show (x / (1 + x)) * eqw (fixpt k (x ^ 2)) c = _ * (x * mon k (x ^ 2) c)
        rw [e]; field_simp

theorem indep_fixpt (k : ℕ) (x : F) (hx : 1 + x ≠ 0) (h : Indep (mon k x)) : Indep (eqw (fixpt k x)) := by
  obtain ⟨κ, hκ, e⟩ := eqw_fixpt k x hx
  intro b hb h0
  apply h b hb
  simp only [e, mul_assoc, ← mul_sum] at h0
  exact (mul_eq_zero.mp h0).resolve_left hκ

#print axioms mca_soundness_zk
#print axioms mca_soundness_plain
#print axioms indep_fixpt
end LeafProofGame
