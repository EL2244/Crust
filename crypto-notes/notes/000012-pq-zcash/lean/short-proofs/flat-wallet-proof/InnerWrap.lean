import FrontForReductionRounds
import LayeredJoinShapes

/-! The inner wrap, from the oracle to the queries. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Fold Pt XP
open UniformProbability (Pr Pr_mono Pr_false)

lemma moore {F0 L K U : Type} [Field F0] [Field L] [Finite L] [Field K] [Algebra F0 L] [Algebra L K]
    [Fintype U] [DecidableEq U] (b : Basis U F0 L) (es : U → L)
    (dual : ∀ c c', Algebra.trace F0 L (es c * b c') = if c = c' then 1 else 0) (fr : RingAut K)
    (hfr : ∀ o a, (fr ^ o) a = a ^ Nat.card F0 ^ o) {n : ℕ} (hN : finrank F0 L = n + 1) {S : U → K}
    (z : ∀ t < n + 1, ∑ u, algebraMap L K (b u) * (fr ^ t) (S u) = 0) (u0 : U) : S u0 = 0 := by
  have k : ∀ o ∈ range (n + 1), ∑ u, (fr ^ o) (algebraMap L K (b u)) * (fr ^ n) (S u) = 0 := fun o ho => by
    have := congrArg (fr ^ o) (z (n - o) (by omega))
    simp only [map_sum, map_mul, map_zero, ← RingAut.mul_apply', ← pow_add] at this
    rwa [show o + (n - o) = n by have := mem_range.1 ho; omega] at this
  have s : ∑ o ∈ range (n + 1), (fr ^ o) (algebraMap L K (es u0)) *
      ∑ u, (fr ^ o) (algebraMap L K (b u)) * (fr ^ n) (S u) = 0 :=
    sum_eq_zero fun o ho => by rw [k o ho, mul_zero]
  have d : ∀ u, ∑ o ∈ range (n + 1), (fr ^ o) (algebraMap L K (es u0)) * (fr ^ o) (algebraMap L K (b u)) =
      if u = u0 then 1 else 0 := fun u => by
    have := congrArg (algebraMap L K) (bit_eq b es dual (b u) u0)
    simp only [hN, map_sum, map_mul, map_pow, ← hfr] at this
    rw [← this]
    by_cases c : u = u0 <;> simp [c]
  simp only [mul_sum, ← mul_assoc] at s
  rw [sum_comm] at s
  simp only [← sum_mul, d, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at s
  exact (map_eq_zero_iff _ (fr ^ n).injective).1 s

section
variable {F0 F ι R J K Im Ω X S0 Qs U : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K] [Fintype Im] [DecidableEq Im]
  [Fintype Ω] [Fintype Qs] [Algebra F0 F] [Algebra F0 K] [IsScalarTower F0 F K] [Fintype U] [DecidableEq U]
  {b m l lr lc : ℕ} {D : KD F0 F R J K Im Ω X S0 Qs U b m l lr lc} {lp : ℕ}
/-- the weight of bit u of symbol (i,c,j) is eqc · Uw(half-lane, u); D.Wt, D.ε1, D.ε2 are not read -/
structure LD (D : KD F0 F R J K Im Ω X S0 Qs U b m l lr lc) (lp : ℕ) where
  Z : Coin2 K
  eqc : S0 → R → Fin b → Fin (m + 1) → K
  hl : R → Fin b → Fin (m + 1) → Fin lp → Bool
  Uw : S0 → (Fin lp → Bool) → U → K
namespace LD
variable (E : LD D lp)
def ee (n : ℕ) : K → Pt ((Fin n → K) × K) := iter2 1 E.Z n fun _ => ![2, 1, 1]
/-- A = Σ_t β^t (eq w_p)^(t) -/
def A (s : S0) (z : Fin lp → K) (β : K) (i : R) (c : Fin b) (j : Fin (m + 1)) : K :=
  ∑ t : Fin (2 ^ l), β ^ (t : ℕ) * (D.B.fr ^ (t : ℕ)) (E.eqc s i c j * eqv z (E.hl i c j))
noncomputable def vS (β : K) (S : U → K) : K :=
  ∑ t : Fin (2 ^ l), β ^ (t : ℕ) * ∑ u, algebraMap F K (D.B.e u) * (D.B.fr ^ (t : ℕ)) (S u)
abbrev St (_ : LD D lp) := D.St × Prop × (R → Fin b → Fin (m + 1) → K)
/-- Ee on p; S; Ee on rows, Ee on lo -/
noncomputable def rest (s : S0) : Pt E.St :=
  (E.ee lp (D.val s)).bind fun o1 => round ((2 ^ l - 1 : ℕ) / Fintype.card K) (U → K) K inferInstance fun S β =>
    (E.ee lr (vS (D := D) β S)).bind fun o2 => (E.ee lc o2.2).bind fun o3 =>
      ret ((s, 0, o2.1, o3.1, o3.2), o1.2 = ∑ u, tfold eqw o1.1 (E.Uw s) u * S u, E.A s o1.1 β)
def At (s : E.St) (j : Fin (m + 1)) : K := ∑ c, D.ta s.1 c * ∑ i, D.u s.1 i * s.2.2 i c j
noncomputable def xp : XP F R J K Im Ω X E.St (Fin (m + 1) → K) Qs b :=
  { D.xp with
    mid := fun st ω y => (D.P0.mid st ω y).bind E.rest
    Bh := fun s i c => C (D.u s.1 i * D.ta s.1 c)
    hB := fun _ _ _ => (natDegree_C _).le
    ck := fun st s h => D.P0.ck st s.1.1 () ∧ s.2.1 ∧ s.1.2.2.2.2 = ∑ j, E.At s j * h j }
noncomputable def form : E.xp.Form := E.xp.const (fun s => D.u s.1) fun s => D.ta s.1
def tv (s : S0) (W : R → Fin b → Fin (m + 1) → U → F0) : K :=
  ∑ i, ∑ c, ∑ j, ∑ u, E.eqc s i c j * E.Uw s (E.hl i c j) u * algebraMap F0 K (W i c j u)

lemma ee_triv (n v) : Holds (fun _ => True) (E.ee n v) := (iter2_triv _ _ _ _ _).1
lemma rest_any {P : E.St → Prop} {s} (h : ∀ (o : (Fin lp → K) × K) (S : U → K) β v, Holds P ((E.ee lr v).bind fun o2 =>
    (E.ee lc o2.2).bind fun o3 => ret ((s, 0, o2.1, o3.1, o3.2), o.2 = ∑ u, tfold eqw o.1 (E.Uw s) u * S u,
      E.A s o.1 β))) : Holds P (E.rest s) :=
  (E.ee_triv _ _).bind fun _ _ => .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; positivity)
    fun _ _ _ => h _ _ _ _
lemma ee_alive {V I : Type} [AddCommGroup V] [Module K V] [Fintype I] {n} {r : I → Fin n → Bool}
    (hr : Function.Injective r) (T : I → V) (h : T ≠ 0) (v : K) :
    Holds (fun o => ∑ i, eqv o.1 (r i) • T i ≠ 0) (E.ee n v) :=
  (aliveEqFold E.Z 1 n _ v (Function.extend r T 0) fun e => h
    (funext fun i => by simpa [hr.extend_apply] using congrFun e (r i))).mono fun o k => by rwa [tfold_ext hr] at k
variable (h3 : 2 < Fintype.card K)
include h3
lemma ee_rd {V I : Type} [AddCommGroup V] [Module K V] [Fintype I] {n} {r : I → Fin n → Bool}
    (hr : Function.Injective r) (β : V →ₗ[K] V →ₗ[K] K) (A B : I → V) :
    Rd (E.ee n) (fun _ => True) (∑ i, β (A i) (B i))
      fun x => β (∑ i, eqv x (r i) • A i) (∑ i, eqv x (r i) • B i) := by
  have := Ee_rd E.Z h3 β (Function.extend r A 0) (Function.extend r B 0)
  rw [sum_ext hr A (fun c a => β a (Function.extend r B 0 c)) (by simp)] at this
  simpa only [ee, tfold_ext hr, hr.extend_apply] using this

lemma rest_rd (s x) : (D.val s ≠ E.tv s (D.bits x) →
      Holds (fun o => o.2.1 → o.1.2.2.2.2 ≠ ∑ j, E.At o j * D.hh o.1 x j) (E.rest s)) ∧
    (D.val s = E.tv s (D.bits x) →
      Wins (fun o => o.1.1 = s ∧ o.2.1 ∧ o.1.2.2.2.2 = ∑ j, E.At o j * D.hh o.1 x j) (E.rest s)) := by
  classical
  let S0 : (Fin lp → K) → U → K := fun z u => ∑ n : R × Fin b × Fin (m + 1),
    E.eqc s n.1 n.2.1 n.2.2 * eqv z (E.hl n.1 n.2.1 n.2.2) * algebraMap F0 K (D.bits x n.1 n.2.1 n.2.2 u)
  have r1 : Rd (E.ee lp) (fun _ => True) (E.tv s (D.bits x)) fun z => ∑ u, tfold eqw z (E.Uw s) u * S0 z u := by
    convert Ee_rd E.Z h3 (sumB U (LinearMap.mul K K)) (E.Uw s) fun p u => ∑ n : R × Fin b × Fin (m + 1),
      if E.hl n.1 n.2.1 n.2.2 = p then E.eqc s n.1 n.2.1 n.2.2 * algebraMap F0 K (D.bits x n.1 n.2.1 n.2.2 u) else 0
      using 1
    · rfl
    · simp only [sumB_apply, LinearMap.mul_apply', mul_sum, mul_ite, mul_zero]
      rw [sum_comm (s := (univ : Finset (Fin lp → Bool))), sum_congr rfl fun u _ => sum_comm, sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true, tv, Fintype.sum_prod_type, mul_assoc, mul_left_comm]
    · funext z
      refine sum_congr rfl fun u _ => congrArg _ ?_
      simp only [tfold, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true, S0, eqv, mul_assoc, mul_left_comm]
  have fin : Finite F0 := .of_injective _ (algebraMap F0 K).injective
  have tr : ∀ z β, vS (D := D) β (S0 z) = ∑ i, ∑ c, ∑ j, E.A s z β i c j * algebraMap F K (x i c j) := fun z β => by
    have := Fintype.ofFinite F0
    have g : ∀ (t : ℕ) a, (D.B.fr ^ t) (algebraMap F0 K a) = algebraMap F0 K a := fun t a => by
      rw [D.B.pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
    have e : ∀ i c j, ∑ u, D.bits x i c j u • algebraMap F K (D.B.e u) = algebraMap F K (x i c j) := fun i c j => by
      conv_rhs => rw [← D.B.e.sum_repr (x i c j)]
      simp only [map_sum, KD.bits, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    simp only [vS, S0, S_true _ (g _), e, A, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, mul_assoc]
  have r2 := fun z β => E.ee_rd h3 D.hri (sumB (Fin b) (sumB (Fin (m + 1)) (LinearMap.mul K K)))
    (E.A s z β) fun i c j => algebraMap F K (x i c j)
  have r3 := fun z β z' => E.ee_rd h3 D.hci (sumB (Fin (m + 1)) (LinearMap.mul K K))
    (fun c j => ∑ i, eqv z' (D.ri i) * E.A s z β i c j) fun c j => ∑ i, eqv z' (D.ri i) * algebraMap F K (x i c j)
  simp only [sumB_apply, LinearMap.mul_apply', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← tr] at r2 r3
  refine ⟨fun h => (r1.sound _ h).bind fun o1 a => .round (fun S β => S ≠ S0 o1.1 ∧
    vS (D := D) β S = vS (D := D) β (S0 o1.1)) (fun S => ?_) fun S β n => ?_, fun h => ?_⟩
  · by_cases c : S = S0 o1.1
    · rw [Pr_false fun _ k => k.1 c]; positivity
    refine le_trans (Pr_mono fun β k => ?_) (Pr_pow (c := fun t : Fin (2 ^ l) => ∑ u, algebraMap F K (D.B.e u) *
      (D.B.fr ^ (t : ℕ)) (S u - S0 o1.1 u)) fun z => c (funext fun u => sub_eq_zero.1 (moore D.B.e D.B.es D.B.dual
        D.B.fr D.B.pow (n := 2 ^ l - 1) (by rw [D.B.rk, Nat.sub_add_cancel Nat.one_le_two_pow])
        (S := fun u => S u - S0 o1.1 u) (fun t e => congrFun z ⟨t, by have := @Nat.one_le_two_pow l; omega⟩) u)))
    simp only [map_sub, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.2 k.2
  · by_cases c : S = S0 o1.1
    · exact (E.ee_triv _ _).bind fun _ _ => (E.ee_triv _ _).bind fun _ _ => .ret fun k => absurd (c ▸ k) (a trivial)
    exact ((r2 _ _).sound _ fun k => n ⟨c, k⟩).bind fun o2 a => ((r3 _ _ _).sound _ (a trivial)).bind
      fun o3 a => .ret fun _ => a trivial
  unfold rest
  rw [h]
  refine r1.compl.bind fun o1 a1 => .round (S0 o1.1) fun β => (r2 _ _).compl.bind fun o2 a => ?_
  rw [a trivial]
  exact (r3 _ _ _).compl.bind fun o3 a => .ret ⟨rfl, a1 trivial, a trivial⟩

variable {η κ a D' σ0 : ℕ} {εp εg εQ : ℚ}
/-- back end of the inner wrap.  Labels: εp, 0, the front's, Z.ε (2/q at an odd bit), (2^l-1)/q, (k1-1+s0)/|Zs|, εg, εQ -/
theorem inner_wrap_back (hk : κ + 1 = b * (m + 1)) (Wit : X → (R → Fin b → Fin (m + 1) → U → F0) → Prop)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) D.P0.ξ D.P0.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F (th D.P0.T ζ) D')
    (front : ∀ st ω y W, Holds (fun s => ¬ Wit st W → D.P0.ck st s () → D.val s ≠ E.tv s W) (D.P0.mid st ω y))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => D.P0.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (E.form.xtree ι η κ a εp (((m + σ0 : ℕ) : ℚ) / D.P0.Zs.card) εg εQ
      fun st acc π => acc → ∃ x, π = (1, fun i => asmX D.P0.T D.P0.Xc (D.comp x i)) ∧
        (∀ i, (π.2 i).natDegree ≤ κ) ∧ Wit st (D.bits x)) := by
  have hb := D.P0.hT.pos
  have := rbr_knowledge_const_b (ι := ι) (E.xp.const_ok κ (by nlinarith) (fun s => D.u s.1) (fun s => D.ta s.1) fun _ _ _ => rfl)
    hk rfl (fun s i c => D.u s.1 i * D.ta s.1 c) (fun _ _ _ => rfl)
    (fun st f => ∃ x, f = D.comp x ∧ Wit st (D.bits x)) hpin hD hZ
    (fun st ω y V _ _ g g0 => (front st ω y 0).bind fun s _ => E.rest_any fun _ _ _ _ =>
      (E.ee_alive D.hri g g0 _).bind fun o2 a => (E.ee_alive D.hci _ a _).bind fun o3 a =>
        .ret fun _ _ z => a (by
          rw [← z, sum_comm]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_sum, smul_smul, KD.u, KD.ta, mul_comm]))
    (fun st ω y f hf => by
      choose x hx using fun i c => span_X D.hY (f i c)
        (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hf i c)))
      obtain rfl : f = D.comp x := funext₂ hx
      refine (front st ω y (D.bits x)).bind fun s hs => ?_
      by_cases k : D.val s = E.tv s (D.bits x)
      · exact E.rest_any fun _ _ _ _ => (E.ee_triv _ _).bind fun o2 _ =>
          (E.ee_triv _ _).bind fun o3 _ => .ret fun w h c _ => hs (fun z => w ⟨x, rfl, z⟩) c.1 k
      · refine ((E.rest_rd h3 s x).1 k).mono fun o a _ h c z => a c.2.1 ?_
        rw [← D.hp_inj (z.trans (D.hp_hh o.1 x).symm)]; exact c.2.2) hQ hQ0
  have kb : max E.xp.dh (E.xp.dB + κ / b) = m := by
    have : κ / b < m + 1 := Nat.div_lt_of_lt_mul (by omega)
    show max m (0 + κ / b) = m
    omega
  rw [kb] at this
  refine Sim.holds ?_ this
  refine .round fun _ _ => .round fun _ _ => Sim.bind _ fun _ => .round fun _ _ =>
    .round fun _ _ => .round fun _ _ => .ret fun k acc => ?_
  obtain ⟨f, a1, a2, x, rfl, a3⟩ := k acc
  refine ⟨x, a2, fun i => ?_, a3⟩
  have := asmX_deg D.P0.hT D.P0.hX (a1 i)
  exact (congrArg (fun π => (π.2 i).natDegree) a2).trans_le (Nat.le_of_succ_le_succ (this.trans hk.ge))

/-- on coins not refused (rs, rq) the honest prover passes the same checks -/
theorem inner_wrap_back_complete {εζ : ℚ} {rs : S0 → Prop} {rq} (hk : κ + 1 = b * (m + 1)) (hκ : 1 ≤ κ) (hξ : ∀ ω j, Gen F (D.P0.ξ ω j) 2)
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F ζ 2) (p : ι → F) (hpos : ∀ q, rq q → ∀ u ∈ D.P0.pos q, ∃ i, p i = u) (st0 : X) (x)
    (hm : ∀ i, (asmX D.P0.T D.P0.Xc (D.comp x (D.P0.im i))).coeff κ = 0)
    (front : ∀ ω y, Wins (fun s => rs s → D.P0.ck st0 s () ∧ D.val s = E.tv s (D.bits x)) (D.P0.mid st0 ω y)) :
    Wins id (E.form.xtreeR ι η κ (fun s => rs s.1.1) rq a εp εζ εg εQ fun st good acc _ => good → st = st0 ∧ acc) := by
  have hb := D.P0.hT.pos
  have e : ∀ h, E.xp.hp h = D.xp.hp h := fun _ => rfl
  refine XP.xtreeR_complete (E.xp.const_ok κ (by nlinarith) (fun s => D.u s.1) (fun s => D.ta s.1) fun _ _ _ => rfl) hκ hξ
    (fun ζ h => gen_th _ (hZ ζ h)) p hpos st0 (D.comp x) (fun i => Nat.le_of_succ_le_succ
      ((asmX_deg D.P0.hT D.P0.hX (D.comp_deg x i)).trans hk.ge)) hm fun ω y =>
    (front ω y).bind fun s hs => Wins.mono (P := fun o => rs o.1.1 → E.xp.ck st0 o (D.hh o.1 x)) ?_ fun o a =>
      ⟨D.hh o.1 x, by rw [e, KD.hp_hh]; simp only [smul_eq_C_mul]; rfl, ?_, a⟩
  · by_cases k : rs s
    · exact ((E.rest_rd h3 s x).2 (hs k).2).mono fun o a _ => ⟨a.1 ▸ (hs k).1, a.2⟩
    · exact (iter2_triv _ _ _ _ _).2.bind fun _ _ => .round 0 fun _ => (iter2_triv _ _ _ _ _).2.bind fun _ _ =>
        (iter2_triv _ _ _ _ _).2.bind fun _ _ => .ret fun z => absurd z k
  rw [e, KD.hp_hh]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun c _ =>
    (natDegree_smul_le _ _).trans (natDegree_map_le.trans (D.comp_deg x i c))

end LD
end

namespace BuiltInstances
open MaskedFront
variable {F K G Wr Tm I J Im Ω X Qs U ι : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype G] [DecidableEq G]
  [Fintype Wr] [DecidableEq Wr] [Fintype Tm] [DecidableEq Tm] [Fintype I]
  [Field F] [Fintype F] [Algebra Z2 F] [Algebra F K] [IsScalarTower Z2 F K]
  [Fintype J] [DecidableEq J] [Fintype Im] [DecidableEq Im] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U]
  [Fintype ι] [DecidableEq ι] {l N r lr lc lp m : ℕ} (hF : finrank Z2 F = 32) (e : Basis U Z2 F) (hr : r ≤ 2 ^ lr)
  (h3 : 2 < Fintype.card K) (C : X → Circ K G Wr Tm I l N)
  (call : Fin r → Fin (2 ^ lc) → Fin (m + 1) → Option (Cube l)) (hl : Fin r → Fin (2 ^ lc) → Fin (m + 1) → Cube lp)
  (gi : Cube lp → U → Finset G)
  (ξ : Ω → J → K) (φ : Ω → J → Fin r → K) (Zs : Finset K) (im : Im → Fin r) (pos : Qs → Finset F)
/-- symbol (i,a,j) is half-lane hl of call 'call'; bit u of half-lane p is read by the gates gi p u -/
def rowL (st : X) (B : Fin r → Fin (2 ^ lc) → Fin (m + 1) → U → Z2) (c : Cube l) (g : G) : Z2 :=
  (C st).c0 c g + ∑ i, ∑ a, ∑ j, ∑ u, if call i a j = some c ∧ g ∈ gi (hl i a j) u then B i a j u else 0
noncomputable def kdL := mkKD (m := m) hF e hr (mkXP lc 0 0 ξ φ (fun st _ _ =>
    frontR (C st).p (C st).top (fun i => innerRS ((C st).lay i) (coinPow K 4 (by norm_num)) h3) (N + 1) |>.bind fun s =>
      ret { s with v := s.v - ∑ c, ten eqw s.τ c * s.U c (upb K ((C st).c0 c)) }) (fun _ s => s.ok) Zs im pos)
  (fun _ _ _ _ _ => 0) (·.v)
noncomputable def ldL : LD (kdL (m := m) (lc := lc) hF e hr h3 C ξ φ Zs im pos) lp where
  Z := coinPow K 4 (by norm_num)
  eqc s i a j := (call i a j).elim 0 (ten eqw s.τ)
  hl := hl
  Uw s p u := s.U default fun g => if g ∈ gi p u then 1 else 0

/-- **The inner wrap**: coins (x, x^4), label 10/q; tails 2^(n-1)/q; S 31/q -/
theorem inner_wrap (hK : finrank F K = 4) (τ : K →+ Z2) (hτ : (Zk τ).Nonempty) {η κ a σ0 : ℕ} {εp εg εQ : ℚ}
    (hk : κ + 1 = 2 ^ lc * (m + 1)) (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) ξ φ x v κ a 4 σ0 εp εg)
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    let D := kdL (m := m) (lc := lc) hF e hr h3 C ξ φ (Zk τ) im pos
    Holds id ((ldL hF e hr h3 C call hl gi ξ φ (Zk τ) im pos).form.xtree ι η κ a εp
      (((m + σ0 : ℕ) : ℚ) / (2 ^ 127 : ℕ)) εg εQ
      fun st acc π => acc → ∃ x, π = (1, fun i => asmX D.P0.T D.P0.Xc (D.comp x i)) ∧
        (∀ i, (π.2 i).natDegree ≤ κ) ∧ (C st).Rel (rowL C call hl gi st (D.bits x))) := by
  rw [← (Zk_ok hF hK).2.1 τ hτ]
  refine (ldL hF e hr h3 C call hl gi ξ φ (Zk τ) im pos).inner_wrap_back h3 hk (fun st B => (C st).Rel (rowL C call hl gi st B))
    hpin (by norm_num) (fun ζ h => gen_th _ ((Zk_ok hF hK).1 τ ζ h)) (fun st ω y B => ?_) hQ hQ0
  by_cases n : (C st).Rel (rowL C call hl gi st B)
  · exact (frontR_triv _ _ _ _).bind fun _ _ => .ret fun k => absurd n k
  generalize hb : rowL C call hl gi st B = b at n
  refine ((layered_front_rbr _ (x := fun i c => upb K ((C st).bw b i c)) (fun i _ => ⟨(C st).lay_true b i, by
    simp only [Circ.lay]; split_ifs <;> omega⟩) (by simp [Circ.lay]) (fun _ => (C st).sums b) (fun _ => (C st).vws b)
    (C st).sched).1 fun z => n ⟨z.1, fun c j => ?_⟩).bind fun s ⟨V, eV, h⟩ => .ret fun _ c z => h c ?_
  · have : (∑ i, (C st).bX i • lft K ((C st).je j i)) (upb K _) = 0 := z.2 c j
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, lft_up, smul_eq_mul] at this
    exact congrFun ((FlatSoundness.packed_zero (C st).ind _).1 this)
  have z : s.v - ∑ c, ten eqw s.τ c * s.U c (upb K ((C st).c0 c)) = ∑ i, ∑ a, ∑ j, ∑ u, (call i a j).elim 0
    (ten eqw s.τ) * s.U default (fun g => if g ∈ gi (hl i a j) u then 1 else 0) * algebraMap Z2 K (B i a j u) := z
  have k : ∀ c, upb K ((C st).bw b 0 c) = upb K ((C st).c0 c) + ∑ i, ∑ a, ∑ j, ∑ u, (if call i a j = some c then
      algebraMap Z2 K (B i a j u) else 0) • fun g => if g ∈ gi (hl i a j) u then (1 : K) else 0 := fun c => by
    funext g
    simp only [← hb, upb, Circ.bw, rowL, map_add, map_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ite_and, apply_ite (algebraMap Z2 K), map_zero, ite_mul, zero_mul]
    simp only [mul_ite, mul_one, mul_zero]
  rw [sub_eq_iff_eq_add'.1 z, eV]
  simp only [k, map_add, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  symm
  iterate 4 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  generalize call _ _ _ = o
  cases o <;> simp [mul_comm, mul_left_comm]
end BuiltInstances
end SampledLists
#print axioms SampledLists.LD.inner_wrap_back
#print axioms SampledLists.LD.inner_wrap_back_complete
#print axioms SampledLists.BuiltInstances.inner_wrap
