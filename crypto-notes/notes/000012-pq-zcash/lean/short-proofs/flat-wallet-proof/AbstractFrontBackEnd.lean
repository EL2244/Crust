import BackEndCommonLemmas

/-! A back end after an abstract front end.
Rows i ∈ R, lo ∈ Fin b, hi ∈ Fin (m+1), bits u ∈ U; k = κ+1 = b (m+1). -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts Pt Fold XP
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)

/-- The data of this back end. P0.mid is the front end, P0.ck its clear checks (P0.Bh, hp, dh, dB are not read) -/
structure KD (F0 F R J K Im Ω X S0 Qs U : Type) [Field F0] [Field F] [Field K] [Algebra F0 F]
    [DecidableEq U] (b m l lr lc : ℕ) where
  P0 : XP F R J K Im Ω X S0 Unit Qs b
  B : BitD F0 F K U l
  Yh : Fin (m + 1) → F[X]
  hY : ∀ h, (Yh h).degree = (h : ℕ)
  ri : R → Fin lr → Bool
  hri : Function.Injective ri
  ci : Fin b → Fin lc → Bool
  hci : Function.Injective ci
  Wt : S0 → R → Fin b → Fin (m + 1) → U → K
  val : S0 → K
  ε1 : ℚ
  ε2 : ℚ

variable {F0 F ι R J K Im Ω X S0 Qs U : Type} [Field F0] [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
  [Fintype R] [Fintype J] [DecidableEq J] [Field K] [Algebra F K] [Fintype K] [Fintype Im] [DecidableEq Im]
  [Fintype Ω] [Fintype Qs] [Algebra F0 F] [Algebra F0 K] [IsScalarTower F0 F K] [Fintype U] [DecidableEq U]
  {b m l lr lc : ℕ} (D : KD F0 F R J K Im Ω X S0 Qs U b m l lr lc)

namespace KD
/-- state: front end, coins of the bit rounds, of k2 on i, of k2 on lo, v -/
abbrev St (_ : KD F0 F R J K Im Ω X S0 Qs U b m l lr lc) :=
  S0 × (Fin l → K) × (Fin lr → K) × (Fin lc → K) × K
def u (s : D.St) (i : R) : K := eqv s.2.2.1 (D.ri i)
def ta (s : D.St) (c : Fin b) : K := eqv s.2.2.2.1 (D.ci c)
/-- the folded weight A~(hi) -/
def At (s : D.St) (h : Fin (m + 1)) : K :=
  ∑ c, D.ta s c * ∑ i, D.u s i * D.B.wt s.2.1 (D.Wt s.1 i c h)
/-- the bit rounds, then k2 -/
def rest (s : S0) : Pt D.St :=
  (D.B.rounds D.ε1 (D.val s)).bind fun o1 => (k2 D.ε2 lr o1.2).bind fun o2 =>
    (k2 D.ε2 lc o2.2).bind fun o3 => ret (s, o1.1, o2.1, o3.1, o3.2)
noncomputable def xp : XP F R J K Im Ω X D.St (Fin (m + 1) → K) Qs b where
  T := D.P0.T
  hT := D.P0.hT
  Xc := D.P0.Xc
  hX := D.P0.hX
  Xs := D.P0.Xs
  hS := D.P0.hS
  ξ := D.P0.ξ
  φ := D.P0.φ
  mid st ω y := (D.P0.mid st ω y).bind D.rest
  Bh s i c := C (D.u s i * D.ta s c)
  dB := 0
  hB _ _ _ := (natDegree_C _).le
  hp h := ∑ j, h j • (D.Yh j).map (algebraMap F K)
  dh := m
  ck st s h := D.P0.ck st s.1 () ∧ s.2.2.2.2 = ∑ j, D.At s j * h j
  Zs := D.P0.Zs
  im := D.P0.im
  pos := D.P0.pos
/-- the last two stages -/
noncomputable def form : D.xp.Form := D.xp.const D.u D.ta
/-- component (i, lo) of the row with symbols x -/
noncomputable def comp (x : R → Fin b → Fin (m + 1) → F) (i : R) (c : Fin b) : F[X] := ∑ j, x i c j • D.Yh j
noncomputable def bits (x : R → Fin b → Fin (m + 1) → F) (i : R) (c : Fin b) (j : Fin (m + 1)) (u : U) : F0 :=
  D.B.e.repr (x i c j) u
/-- the value the front end claims -/
def tv (s : S0) (W : R → Fin b → Fin (m + 1) → U → F0) : K :=
  ∑ i, ∑ c, ∑ j, ∑ u, D.Wt s i c j u * algebraMap F0 K (W i c j u)
def hh (s : D.St) (x : R → Fin b → Fin (m + 1) → F) (j : Fin (m + 1)) : K :=
  ∑ c, D.ta s c * ∑ i, D.u s i * algebraMap F K (x i c j)

lemma hp_hh (s x) : D.xp.hp (D.hh s x) =
    ∑ i, ∑ c, (D.u s i * D.ta s c) • (D.comp x i c).map (algebraMap F K) := by
  simp only [xp, hh, comp, Polynomial.map_sum, Polynomial.map_smul, sum_smul, smul_sum, mul_sum, smul_smul]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun c _ => sum_comm) (sum_comm.trans ?_)
  simp only [mul_assoc, mul_left_comm]
lemma hp_inj : Function.Injective D.xp.hp := fun h h' e => by
  have := asmX_inj (T := Polynomial.X ^ (m + 1)) (Xc := fun j => (D.Yh j).map (algebraMap F K))
    ⟨monic_X_pow _, natDegree_X_pow _, by omega⟩ (fun j => by rw [degree_map, D.hY])
    (G := fun j => C (h j)) (G' := fun j => C (h' j)) (by simpa [asmX, xp, smul_eq_C_mul, mul_comm] using e)
  exact funext fun j => C_injective (congrFun this j)
lemma comp_deg (x i c) : (D.comp x i c).natDegree ≤ m := natDegree_sum_le_of_forall_le _ _ fun j _ =>
  (natDegree_smul_le _ _).trans (by rw [natDegree_eq_of_degree_eq_some (D.hY j)]; omega)

variable (h1 : 1 / (Fintype.card K : ℚ) ≤ D.ε1) (h2 : 2 / (Fintype.card K : ℚ) ≤ D.ε2)
include h1 h2
lemma rest_rd (s x) : (D.val s ≠ D.tv s (D.bits x) →
      Holds (fun o => o.1 = s ∧ o.2.2.2.2 ≠ ∑ j, D.At o j * D.hh o x j) (D.rest s)) ∧
    (D.val s = D.tv s (D.bits x) →
      Wins (fun o => o.1 = s ∧ o.2.2.2.2 = ∑ j, D.At o j * D.hh o x j) (D.rest s)) := by
  have r1 := D.B.rd h1 (I := R × Fin b × Fin (m + 1)) (fun n => D.Wt s n.1 n.2.1 n.2.2)
    (fun n => x n.1 n.2.1 n.2.2) 0 0
  have r2 := fun z => quad_rd D.hri (sumB (Fin b) (sumB (Fin (m + 1)) (LinearMap.mul K K))) h2
    (fun i c j => D.B.wt z (D.Wt s i c j)) fun i c j => algebraMap F K (x i c j)
  have r3 := fun z z' => quad_rd D.hci (sumB (Fin (m + 1)) (LinearMap.mul K K)) h2
    (fun c j => ∑ i, eqv z' (D.ri i) * D.B.wt z (D.Wt s i c j))
    fun c j => ∑ i, eqv z' (D.ri i) * algebraMap F K (x i c j)
  simp only [Fintype.sum_prod_type, Pi.zero_apply, map_zero, mul_zero, sum_const_zero, add_zero,
    sumB_apply, LinearMap.mul_apply', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at r1 r2 r3
  refine ⟨fun h => (r1.sound _ h).bind fun o1 a => ((r2 _).sound _ (a trivial)).bind fun o2 a =>
    ((r3 _ _).sound _ (a trivial)).bind fun o3 a => .ret ⟨rfl, a trivial⟩, fun h => ?_⟩
  unfold rest
  rw [h]
  refine r1.compl.bind fun o1 a => ?_
  rw [a trivial]
  refine (r2 _).compl.bind fun o2 a => ?_
  rw [a trivial]
  exact (r3 _ _).compl.bind fun o3 a => .ret ⟨rfl, a trivial⟩

variable {η κ a D' σ0 : ℕ} {εp εg εQ : ℚ}
/-- **Back end.**  Labels: εp, 0 (y), the front end's, ε1 ≥ 1/|K| (bit rounds), ε2 ≥ 2/|K| (k2),
(k1-1+s0)/|Zs|, εg, εQ. -/
theorem back_end_k_sound (hk : κ + 1 = b * (m + 1)) (Wit : X → (R → Fin b → Fin (m + 1) → U → F0) → Prop)
    (hpin : ∀ (x : ι → F) v, SampledLists.PinOK (Fin η → F) D.P0.ξ D.P0.φ x v κ a D' σ0 εp εg) (hD : 2 ≤ D')
    (hZ : ∀ ζ ∈ D.P0.Zs, Gen F ζ D')
    (front : ∀ st ω y W, Holds (fun s => ¬ Wit st W → D.P0.ck st s () → D.val s ≠ D.tv s W)
      (D.P0.mid st ω y))
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => D.P0.pos q ⊆ A) ≤ εQ) (hQ0 : 0 ≤ εQ) :
    Holds id (D.form.xtree ι η κ a εp (((m + σ0 : ℕ) : ℚ) / D.P0.Zs.card) εg εQ
      fun st acc π => acc → ∃ x, π = (1, fun i => asmX D.P0.T D.P0.Xc (D.comp x i)) ∧
        (∀ i, (π.2 i).natDegree ≤ κ) ∧ Wit st (D.bits x)) := by
  have hb := D.P0.hT.pos
  have e1 : 0 ≤ D.ε1 := le_trans (by positivity) h1
  have e2 : 0 ≤ D.ε2 := le_trans (by positivity) h2
  have := rbr_knowledge_const_b (ι := ι) (D.xp.const_ok κ (by nlinarith) D.u D.ta fun _ _ _ => rfl) hk rfl
    (fun s i c => D.u s i * D.ta s c) (fun _ _ _ => rfl)
    (fun st f => ∃ x, f = D.comp x ∧ Wit st (D.bits x)) hpin hD (fun ζ h => gen_th _ (hZ ζ h))
    (fun st ω y V _ _ g g0 => (front st ω y 0).bind fun s _ => (iter_triv e1 _ _ _).bind fun o1 _ =>
      (quad_alive D.hri h2 g g0 _).bind fun o2 a => (quad_alive D.hci h2 _ a _).bind fun o3 a =>
        .ret fun _ _ z => a (by
          rw [← z, sum_comm]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_sum, smul_smul, u, ta, mul_comm]))
    (fun st ω y f hf => by
      choose x hx using fun i c => span_X D.hY (f i c)
        (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hf i c)))
      obtain rfl : f = D.comp x := funext₂ hx
      refine (front st ω y (D.bits x)).bind fun s hs => ?_
      by_cases k : D.val s = D.tv s (D.bits x)
      · exact (iter_triv e1 _ _ _).bind fun o1 _ => (iter_triv e2 _ _ _).bind fun o2 _ =>
          (iter_triv e2 _ _ _).bind fun o3 _ => .ret fun w h c _ => hs (fun z => w ⟨x, rfl, z⟩) c.1 k
      · refine ((D.rest_rd h1 h2 s x).1 k).mono fun o a _ h c z => a.2 ?_
        rw [← D.hp_inj (z.trans (D.hp_hh o x).symm)]; exact c.2) hQ hQ0
  have kb : max D.xp.dh (D.xp.dB + κ / b) = m := by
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

end KD
end SampledLists
#print axioms SampledLists.KD.back_end_k_sound
