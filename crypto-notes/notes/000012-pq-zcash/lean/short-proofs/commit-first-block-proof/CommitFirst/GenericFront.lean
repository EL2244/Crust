import FlatWalletOracleProof
/-! Soundness of the protocol, the one-layer front, for any tables.  No pads, no del.
Signs are those of characteristic 0. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Polynomial
namespace CommitFirst
open SampledLists SampledLists.Pt SampledLists.MaskedFront SampledLists.FlatSoundness Module
open UniformProbability (Pr Pr_mono Pr_false)
variable {K Row Z : Type} [Field K] [Fintype K] [Fintype Row] [Fintype Z] {l h n f fp hu hc : ℕ}
local notation "q" => (Fintype.card K : ℚ)

/-- what V holds after the tail round: eta, the point r, weights on A, B, C of each position and on the forms -/
structure Wg (K : Type) (l h n fp : ℕ) where
  η : K
  r : Fin l → K
  (wa wb wc : Cube h → Fin n → K)
  wf : Cube fp → K

/-- public data.  U = weight of a position, μ = the public factor on C (1 + un); w, k, g, g1 = the pull-back:
row u has A = k u + Σ g u cell · (bits of cell), B = w u; g1 = G(one) -/
structure Fr (K Row Z : Type) [Field K] (l h n f fp hu hc : ℕ) where
  (g0 ns dq dS : ℕ)
  nm : Nm l f → Fin ns × Fin g0
  (ε0 ε1 εt : ℚ)
  m : K[X]
  U : (Nm l f → K) → K → Cube h → Fin n → K
  μ : Cube l → Cube h → Fin n → K
  pub : Cube fp → K
  (w k : Wg K l h n fp → Cube hu → Z → K)
  g : Wg K l h n fp → Cube hu → Cube hc × Row → K
  g1 : Wg K l h n fp → K

/-- claimed value v of Σ A'(row) tau(col) ee(z) bit; tau = tensor of (1, xc) -/
structure Out (K Row Z : Type) (hc : ℕ) where
  v : K
  ee : Z → K
  Ap : Row → K
  xc : Fin hc → K
  ok : Prop
def Out.Wt (o : Out K Row Z hc) (c : Cube hc × Row) (z : Z) : K := o.Ap c.2 * ten tw o.xc c.1 * o.ee z
def Out.tv (o : Out K Row Z hc) (bit : Cube hc × Row → Z → K) : K := ∑ c, ∑ z, o.Wt c z * bit c z

variable (P : Fr K Row Z l h n f fp hu hc)
/-- tail coins ((c0.., c3 unused), (c5.., c4)) -/
abbrev Co (K : Type) (n fp : ℕ) := ((Fin n → K) × K) × ((Fin fp → K) × K)
noncomputable def Fr.wg (U : Cube h → Fin n → K) (η : K) (r : Fin l → K) (x : Fin h → K) (m : Fin n → K)
    (c : Co K n fp) : Wg K l h n fp :=
  ⟨η, r, fun a i => c.1.1 i * ten tw x a, fun a i => m i * ten twi x a * U a i,
    fun a i => U a i * ∑ I, ten eqw r I * P.μ I a i, fun i => c.2.2 * ten tw c.2.1 i⟩
noncomputable def Fr.ee (t : Wg K l h n fp) (x : Fin hu → K) (z : Z) : K := ∑ u, ten twi x u * P.w t u z
noncomputable def Fr.kc (t : Wg K l h n fp) (x : Fin hu → K) : K := ∑ u, ten tw x u * ∑ z, P.k t u z * P.ee t x z
noncomputable def Fr.Ap (t : Wg K l h n fp) (x : Fin hu → K) (y : Fin hc → K) (row : Row) : K :=
  ∑ col, ten twi y col * ∑ u, ten tw x u * P.g t u (col, row)
noncomputable def Fr.step3 (t : Wg K l h n fp) (v : K) (ok : Prop) : Pt (Out K Row Z hc) :=
  (Hr K hu (v - P.g1 t)).bind fun o => (Hr K hc (o.2 - P.kc t o.1)).bind fun o' =>
  ret ⟨o'.2, P.ee t o.1, P.Ap t o.1 o'.1, o'.1, ok ∧ (∀ b, o.1 b ≠ 0) ∧ ∀ b, o'.1 b ≠ 0⟩
noncomputable def Fr.lay (U : Cube h → Fin n → K) (η : K) (τ : Fin l → K) (v : K) : Pt (Out K Row Z hc) :=
  (Er τ v).bind fun o => (Hr K h o.2).bind fun o' => round P.εt (Fin n → K) (Co K n fp) inferInstance fun m c =>
    P.step3 (P.wg U η o.1 o'.1 m c) (o'.2 + ∑ i, c.1.1 i * m i + ∑ i, c.2.2 * ten tw c.2.1 i * P.pub i)
      (∀ b, o'.1 b ≠ 0)
/-- the front end run -/
noncomputable def Fr.run : Pt (Out K Row Z hc) :=
  (draws K P.ε0 P.g0 P.ns).bind fun c0 => round P.ε1 (Fin P.dq → K) K inferInstance fun Q η =>
    P.lay (P.U (fun i => c0 (P.nm i).1 (P.nm i).2) η) η (fun b => c0 (P.nm (.inl (.inl b))).1 (P.nm (.inl (.inl b))).2)
      (P.m.eval η * ∑ j : Fin P.dq, η ^ (j : ℕ) * Q j)

lemma lab_iter {S ε M} (h : ε ∈ S) : ∀ l u (v : K), LabS S (iter ε M l u v)
  | 0, _, _ => .ret
  | l + 1, _, _ => .round h fun _ _ => (lab_iter h l _ _).bind fun _ => .ret
lemma lab_draws {S ε g} (h : ε ∈ S) : ∀ n, LabS S (draws K ε g n)
  | 0 => .ret
  | n + 1 => .round h fun _ _ => (lab_draws h n).bind fun _ => .ret
theorem Fr.lab {S : List ℚ} (h : ∀ ε ∈ [P.ε0, P.ε1, 2 / q, P.εt], ε ∈ S) : LabS S P.run :=
  have t := fun l u v => lab_iter (K := K) (M := K × K) (h (2 / q) (by simp)) l u v
  (lab_draws (h _ (by simp)) _).bind fun _ => .round (h _ (by simp)) fun _ _ =>
    (lab_iter (h _ (by simp)) _ _ _).bind fun _ => (t _ _ _).bind fun _ => .round (h _ (by simp)) fun _ _ =>
      (t _ _ _).bind fun _ => (t _ _ _).bind fun _ => .ret

variable (bit : Cube hc × Row → Z → K)
def Fr.t3 (t : Wg K l h n fp) : K := ∑ u, ∑ z, (P.k t u z + ∑ c, P.g t u c * bit c z) * P.w t u z + P.g1 t

theorem step3 (t v) (ok : Prop) :
    ((ok → v ≠ P.t3 bit t) → Holds (fun o => o.ok → o.v ≠ o.tv bit) (P.step3 t v ok)) ∧
    ((ok → v = P.t3 bit t) → Wins (fun o => o.ok → o.v = o.tv bit) (P.step3 t v ok)) := by
  let A : Cube hu → Z → K := fun u z => P.k t u z + ∑ c, P.g t u c * bit c z
  have ra := H_rounds (dotProductBilin K K) (le_refl (2 / q)) A (P.w t) 0 0
  have rb := fun x => H_rounds (dotProductBilin K K) (le_refl (2 / q))
    (fun col row => bit (col, row) ⬝ᵥ P.ee t x) (fun col row => ∑ u, ten tw x u * P.g t u (col, row)) 0 0
  simp only [dotProductBilin_apply_apply, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    sum_const_zero] at ra rb
  rw [show ∑ u, A u ⬝ᵥ P.w t u = P.t3 bit t - P.g1 t from (add_sub_cancel_right _ _).symm] at ra
  have mid : ∀ x, tfold tw x A ⬝ᵥ tfold twi x (P.w t) - P.kc t x =
      ∑ col, (fun row => bit (col, row) ⬝ᵥ P.ee t x) ⬝ᵥ fun row => ∑ u, ten tw x u * P.g t u (col, row) := fun x => by
    rw [show tfold twi x (P.w t) = P.ee t x from funext fun z => by simp [tfold, Fr.ee, ten], Fr.kc]
    generalize P.ee t x = ee
    rw [sub_eq_iff_eq_add]
    show (∑ u, ten tw x u • A u) ⬝ᵥ ee = _
    rw [sum_dotProduct]
    simp only [A, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    rw [add_comm, ← Fintype.sum_prod_type' fun col row => ∑ u, ∑ z, bit (col, row) z * ee z *
      (ten tw x u * P.g t u (col, row))]
    congr 1
    · conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp only [mul_assoc]
  have post : ∀ x x' v ok, Out.tv ⟨v, P.ee t x, P.Ap t x x', x', ok⟩ bit =
      tfold tw x' (fun col row => bit (col, row) ⬝ᵥ P.ee t x) ⬝ᵥ
        tfold twi x' fun col row => ∑ u, ten tw x u * P.g t u (col, row) := fun x x' v ok => by
    rw [show (tfold twi x' fun col row => ∑ u, ten tw x u * P.g t u (col, row)) = P.Ap t x x' from
      funext fun z => by simp [tfold, Fr.Ap, ten], Out.tv, tfold, sum_dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    simp only [Out.Wt, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul, ten]
    exact sum_congr rfl fun _ _ => by ring
  constructor <;> intro h <;> by_cases k : ok
  · refine (ra.sound _ fun e => h k (sub_left_injective e)).bind fun o a => ?_
    by_cases k' : ∀ b, o.1 b ≠ 0
    · refine ((rb o.1).sound _ fun e => a k' ?_).bind fun o' b => .ret fun z e => b z.2.2 (e.trans (post ..))
      linear_combination e - mid o.1
    · exact (iter_triv (by positivity) _ _ _).bind fun _ _ => .ret fun z => absurd z.2.1 k'
  · exact (iter_triv (by positivity) _ _ _).bind fun _ _ => (iter_triv (by positivity) _ _ _).bind
      fun _ _ => .ret fun z => absurd z.1 k
  · unfold Fr.step3
    rw [h k]
    refine ra.compl.bind fun o a => ?_
    by_cases k' : ∀ b, o.1 b ≠ 0
    · rw [a k', mid]
      exact (rb o.1).compl.bind fun o' b => .ret fun z => (b z.2.2).trans (post ..).symm
    · exact (iter_triv' _ _ _).bind fun _ _ => .ret fun z => absurd z.2.1 k'
  · exact (iter_triv' _ _ _).bind fun _ _ => (iter_triv' _ _ _).bind fun _ _ => .ret fun z => absurd z.1 k

variable {P bit}
theorem layer (ht : (fp + 1) / q ≤ P.εt) (A B C : Cube l → Cube h → Fin n → K) (fm : Cube fp → K) (U η τ v)
    (pull : ∀ t, t.η = η → P.t3 bit t = ∑ I, ten eqw t.r I * ∑ a, ∑ i,
      (t.wa a i * A I a i + t.wb a i * B I a i + t.wc a i * C I a i) + ∑ i, t.wf i * fm i) :
    let tv := ∑ I, ten eqw τ I * ∑ a, ∑ i, U a i * (A I a i * B I a i + P.μ I a i * C I a i)
    (v ≠ tv ∨ fm ≠ P.pub → Holds (fun o => o.ok → o.v ≠ o.tv bit) (P.lay U η τ v)) ∧
    (v = tv → fm = P.pub → Wins (fun o => o.ok → o.v = o.tv bit) (P.lay U η τ v)) := by
  intro tv
  let T : Cube l → Fin 4 → Cube h → Fin n → K := fun I => ![A I, U * B I, P.μ I, U * C I]
  let p : ∀ k a i, (Fin 4 → Cube h → Fin n → K) →ₗ[K] K := fun k a i =>
    .proj i ∘ₗ .proj (φ := fun _ => Fin n → K) a ∘ₗ .proj (φ := fun _ => Cube h → Fin n → K) k
  have rE := eq_rounds (ε := 2 / q) ((Deg.sum univ fun a => Deg.sum univ fun i => (Deg.lin (p 0 a i)).mul
    (Deg.lin (p 1 a i))).add (Deg.sum univ fun a => Deg.sum univ fun i => (Deg.lin (p 2 a i)).mul
    (Deg.lin (p 3 a i)))) (by norm_num) l τ T 0 0
  rw [show tfold eqw τ _ + 0 = tv by
    rw [add_zero]
    refine sum_congr rfl fun c _ => congrArg _ ?_
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    show A c a i * (U a i * B c a i) + P.μ c a i * (U a i * C c a i) = _
    ring] at rE
  let ρ := fun r : Fin l → K => ∑ a, ∑ i, p 2 a i (tfold eqw r T) * p 3 a i (tfold eqw r T)
  have rH := fun r => H_rounds (dotProductBilin K K) (le_refl (2 / q)) (tfold eqw r T 0) (tfold eqw r T 1) (ρ r) 0
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sum_const_zero] at rH
  have mid : ∀ r : Fin l → K, (∑ a, ∑ i, p 0 a i (tfold eqw r T) * p 1 a i (tfold eqw r T) + ρ r) +
      (0 + ∑ b : Fin l, wP (K := K) (fun _ => τ b) (r b) ((0 : Fin l → Fin (1 + 1) → K) b)) =
      ∑ a, dotProductBilin K K (tfold eqw r T 0 a) (tfold eqw r T 1 a) + ρ r := fun r => by
    simp only [wP, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]; rfl
  have post : ∀ r x m (c : Co K n fp) v, v + ∑ i, c.1.1 i * m i + ∑ i, c.2.2 * ten tw c.2.1 i * P.pub i =
      P.t3 bit (P.wg U η r x m c) ↔ v + ∑ i, c.1.1 i * m i = ∑ i, m i * tfold twi x (tfold eqw r T 1) i +
        ∑ i, c.1.1 i * tfold tw x (tfold eqw r T 0) i + ρ r + c.1.2 * 0 + c.2.2 * tfold tw c.2.1 (fm - P.pub) := by
    intro r x m c v
    have k : ∀ (w : K → Bool → K) (m : Fin n → K) (k), ∑ i, m i * tfold w x (tfold eqw r T k) i =
        ∑ I, ten eqw r I * ∑ a, ∑ i, m i * ten w x a * T I k a i := fun w m k => by
      simp only [tfold, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ten]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have k2 : ρ r = ∑ I, ten eqw r I * ∑ a, ∑ i, (U a i * ∑ I, ten eqw r I * P.μ I a i) * C I a i := by
      have : ∀ k a i, p k a i (tfold eqw r T) = ∑ I, ten eqw r I * T I k a i := fun k a i => tfold_map _ _ _ _
      simp only [ρ, this]
      generalize hs : (fun a i => ∑ I, ten eqw r I * P.μ I a i) = s
      have hs : ∀ a i, ∑ I, ten eqw r I * P.μ I a i = s a i := fun a i => by rw [← hs]
      show ∑ a, ∑ i, (∑ I, ten eqw r I * P.μ I a i) * ∑ I, ten eqw r I * (U a i * C I a i) = _
      simp only [hs, mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have k3 : c.2.2 * tfold tw c.2.1 (fm - P.pub) = ∑ i, c.2.2 * ten tw c.2.1 i * fm i -
        ∑ i, c.2.2 * ten tw c.2.1 i * P.pub i := by simp [tfold, mul_sub, mul_sum, ten, mul_assoc]
    have k5 : ∀ a i I, T I 0 a i = A I a i := fun _ _ _ => rfl
    have k6 : ∀ a i I, T I 1 a i = U a i * B I a i := fun _ _ _ => rfl
    rw [pull _ rfl, k, k, k2, k3]
    simp only [k5, k6, Fr.wg, mul_add, sum_add_distrib, ← mul_assoc]
    constructor <;> intro z <;> linear_combination z
  have t0 : 0 ≤ P.εt := le_trans (by positivity) ht
  have S3 := step3 P bit
  have fin : ∀ r x v, ((∀ b, x b ≠ 0) → v ≠ dotProductBilin K K (tfold tw x (tfold eqw r T 0))
      (tfold twi x (tfold eqw r T 1)) + ρ r ∨ (0 : K) ≠ 0 ∨ fm - P.pub ≠ 0) →
      Holds (fun o => o.ok → o.v ≠ o.tv bit) (round P.εt (Fin n → K) (Co K n fp) inferInstance fun m c =>
        P.step3 (P.wg U η r x m c) (v + ∑ i, c.1.1 i * m i + ∑ i, c.2.2 * ten tw c.2.1 i * P.pub i)
          (∀ b, x b ≠ 0)) := fun r x v h => by
    by_cases k : ∀ b, x b ≠ 0
    · exact .round _ (fun m => (tail3 _ _ m _ v _ _ (h k)).trans ht) fun m c z =>
        (S3 ..).1 fun _ n => z ((post ..).1 n)
    · exact .round (fun _ _ => False) (fun _ => by rwa [Pr_false (by simp)]) fun _ _ _ =>
        (S3 ..).1 fun z => absurd z k
  refine ⟨?_, fun h g => ?_⟩
  · rintro (h | h)
    · exact (rE.sound _ h).bind fun o a => ((rH o.1).sound _ (mid _ ▸ a fun _ => trivial)).bind
        fun _ b => fin _ _ _ fun k => .inl (b k)
    · exact (iter_triv (by positivity) _ _ _).bind fun _ _ => (iter_triv (by positivity) _ _ _).bind
        fun _ _ => fin _ _ _ fun k => .inr (.inr (sub_ne_zero.2 h))
  · unfold Fr.lay
    rw [h]
    refine rE.compl.bind fun o a => ?_
    rw [(a fun _ => trivial).trans (mid _)]
    refine (rH o.1).compl.bind fun o' b => .round (tfold tw o'.1 (tfold eqw o.1 T 0))
      fun c => (S3 ..).2 fun z => (post ..).2 ?_
    have z2 : tfold tw c.2.1 (0 : Cube fp → K) = 0 := by simp [tfold]
    rw [b z, g, sub_self, z2, mul_zero, mul_zero, add_zero, add_zero]
    exact add_right_comm _ _ _

structure Fr.OK (P : Fr K Row Z l h n f fp hu hc) : Prop where
  nm : Function.Injective P.nm
  e0 : P.g0 / q ≤ P.ε0
  e1 : P.dS / q ≤ P.ε1
  et : (fp + 1) / q ≤ P.εt
  mon : P.m.Monic
  pos : 0 < P.m.natDegree
  deg : P.m.natDegree + P.dq = P.dS + 1

/-- The hidden tables for one array of bits: operands A, B, C (glue entries depend on eta), forms fm,
E = bit rows packed by X^z, Gl = glue rows as unreduced polynomials in Y. -/
structure Fr.Wires (P : Fr K Row Z l h n f fp hu hc) (bit : Cube hc × Row → Z → K)
    (E : Cube l → Cube f → K) (Gl : Cube l → Cube f → K[X]) (fm : Cube fp → K) : Prop where
  ex : ∀ η, ∃ A B C : Cube l → Cube h → Fin n → K,
    (∀ c I, ∑ a, ∑ i, P.U c η a i * (A I a i * B I a i + P.μ I a i * C I a i) = ∑ j,
      ten tw (fun j => c (.inl (.inr j))) j * (c (.inr true) * E I j + c (.inr false) * (Gl I j).eval η)) ∧
    ∀ t, t.η = η → P.t3 bit t = ∑ I, ten eqw t.r I * ∑ a, ∑ i,
      (t.wa a i * A I a i + t.wb a i * B I a i + t.wc a i * C I a i) + ∑ i, t.wf i * fm i
  dG : ∀ I j, (Gl I j).natDegree ≤ P.dS

/-- **Soundness, front.** -/
theorem front (O : P.OK) {E Gl fm} (H : P.Wires bit E Gl fm) :
    (¬ ((E = 0 ∧ ∀ I j, P.m ∣ Gl I j) ∧ fm = P.pub) → Holds (fun o => o.ok → o.v ≠ o.tv bit) P.run) ∧
    ((E = 0 ∧ ∀ I j, P.m ∣ Gl I j) ∧ fm = P.pub → Wins (fun o => o.ok → o.v = o.tv bit) P.run) := by
  have e0 : 0 ≤ P.ε0 := le_trans (by positivity) O.e0
  have e1 : 0 ≤ P.ε1 := le_trans (by positivity) O.e1
  choose A B C h1 h2 using H.ex
  have L := fun (c : Nm l f → K) η v => layer O.et (A η) (B η) (C η) fm (P.U c η) η (fun b => c (.inl (.inl b))) v (h2 η)
  let S : (Nm l f → K) → K[X] := phi (fun I h => Polynomial.C (E I h)) Gl 0
  have dS : ∀ c, (S c).natDegree ≤ P.dS := fun c => by
    simp only [S, phi, tfold, add_zero, Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    iterate 2 refine natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_smul_le _ _).trans ?_
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (by simp))
      ((natDegree_smul_le _ _).trans (H.dG _ _)))
  let pl : (Fin P.dq → K) → K[X] := fun Q => ∑ j : Fin P.dq, monomial j (Q j)
  have key : ∀ c Q η, P.m.eval η * ∑ j : Fin P.dq, η ^ (j : ℕ) * Q j = ∑ I, ten eqw (fun b => c (.inl (.inl b))) I *
      ∑ a, ∑ i, P.U c η a i * (A η I a i * B η I a i + P.μ I a i * C η I a i) ↔
      (S c - P.m * pl Q).eval η = 0 := fun c Q η => by
    rw [eval_sub, sub_eq_zero, eq_comm]
    refine iff_of_eq (congrArg₂ _ ?_ ?_)
    · simp only [h1]
      simp only [S, phi, tfold, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, eval_add, eval_C,
        eval_finsetSum, eval_smul, smul_eq_mul, add_zero, mul_sum, ten]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp only [pl, eval_mul, eval_finsetSum, eval_monomial, mul_comm (Q _)]
  have md : ∀ p : K[X], modByMonicHom P.m p = 0 ↔ P.m ∣ p := fun p => modByMonic_eq_zero_iff_dvd O.mon
  refine ⟨fun z => ?_, ?_⟩
  · by_cases h1 : E = 0 ∧ ∀ I j, P.m ∣ Gl I j
    · exact (draws_triv e0 _ _).1.bind fun c _ => .round (fun _ _ => False)
        (fun _ => by rwa [Pr_false (by simp)]) fun Q η _ => (L _ η _).1 (.inr fun k => z ⟨h1, k⟩)
    refine (draws_named O.e0 O.nm _ (phi_MA (fun I h => modByMonicHom P.m (Polynomial.C (E I h)))
      (fun I h => modByMonicHom P.m (Gl I h)) (modByMonicHom P.m 0)) fun z => h1 ?_).bind fun c hc => ?_
    · obtain ⟨a, b⟩ := phi_zero z
      refine ⟨funext₂ fun I h => by_contra fun n => ?_, fun I j => (md _).1 (congrFun (congrFun b I) j)⟩
      have := natDegree_le_of_dvd ((md _).1 (congrFun (congrFun a I) h)) (C_ne_zero.2 n)
      have := O.pos
      rw [natDegree_C] at *; omega
    rw [← phi_map] at hc
    refine .round _ (fun Q => (Pr_poly (g := S _ - P.m * pl Q) (fun z => hc ((md _).2 ⟨_, sub_eq_zero.1 z⟩))
      ?_).trans O.e1) fun Q η n => (L _ η _).1 (.inl fun e => n ((key ..).1 e))
    refine (natDegree_sub_le _ _).trans (max_le (dS _) ?_)
    simp only [pl, mul_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
    have := natDegree_monomial_le (m := j) (Q j)
    have := j.2
    have := O.deg
    omega
  · rintro ⟨⟨rfl, h3⟩, h4⟩
    refine (draws_triv e0 _ _).2.bind fun c _ => ?_
    obtain ⟨R, hR⟩ : P.m ∣ S fun i => c (P.nm i).1 (P.nm i).2 := (md _).1 (by
      simp only [S]
      rw [phi_map]
      simp only [fun I j => (md _).2 (h3 I j)]
      simp [phi, tfold])
    refine .round (fun j => R.coeff j) fun η => (L (fun i => c (P.nm i).1 (P.nm i).2) η _).2 ((key (fun i => c (P.nm i).1 (P.nm i).2) (fun j => R.coeff j) η).2 ?_) h4
    have : pl (fun j => R.coeff j) = R := by
      by_cases r0 : R = 0
      · simp [pl, r0]
      have d := dS fun i => c (P.nm i).1 (P.nm i).2
      rw [hR, natDegree_mul O.mon.ne_zero r0] at d
      have := O.deg
      simp only [pl]
      rw [← Finset.sum_range fun j => monomial j (R.coeff j), ← as_sum_range' R _ (by omega)]
    rw [this, hR, sub_self, eval_zero]

/-- a tree with nonnegative labels holds True -/
theorem holds_true {α : Type} {S : List ℚ} (hS : ∀ ε ∈ S, 0 ≤ ε) {t : Pt α} (h : LabS S t) : Holds (fun _ => True) t := by
  induction h with
  | ret => exact .ret trivial
  | round a _ ih => exact .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; exact hS _ a) fun m c _ => ih m c
/-- the form the back half takes -/
theorem front_holds (O : P.OK) {E Gl fm} (H : P.Wires bit E Gl fm) {Rel : Prop}
    (hR : (E = 0 ∧ ∀ I j, P.m ∣ Gl I j) ∧ fm = P.pub → Rel) :
    Holds (fun o => ¬ Rel → o.ok → o.v ≠ o.tv bit) P.run := by
  by_cases k : Rel
  · refine (holds_true (fun ε h => ?_) (P.lab fun _ h => h)).mono fun _ _ z => absurd k z
    have := O.e0; have := O.e1; have := O.et
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [le_trans (by positivity) O.e0, le_trans (by positivity) O.e1, by positivity, le_trans (by positivity) O.et]
  · exact ((front O H).1 fun z => k (hR z)).mono fun _ a _ => a
end CommitFirst
#print axioms CommitFirst.front
#print axioms CommitFirst.front_holds
#print axioms CommitFirst.Fr.lab
