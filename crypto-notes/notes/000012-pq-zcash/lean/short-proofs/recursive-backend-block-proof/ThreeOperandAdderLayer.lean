import TerminalNodeLayer

/-! The program layer with three-operand adders: the front is Σ a b'(1 + d) + c'; places may share a weight. -/
open Polynomial Finset Module
namespace SampledLists.TerminalLayers
open Pt BuiltInstances PinProtocolCounts PinRoundKnowledge Fold
open UniformProbability (Pr Pr_mono Pr_false)

section Adders
variable {K Kp P U G I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Field Kp] [Fintype Kp] [Algebra Z2 Kp] [Fintype P] [Fintype U]
  [DecidableEq U] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
local notation "q" => (Fintype.card K : ℚ)
structure K3 (K P U G I : Type) [Field K] [Algebra Z2 K] where
  (ai ab : List ℕ) (ex : ℕ → ℕ) (deg N : ℕ) (pt sp : ℕ → K)
  hp : Set.InjOn pt (Set.Iic N)
  hs : Set.InjOn sp (Set.Iic 93)
  hN : ∀ a ∈ ai ++ ab, 3 * a ≤ N
  bX : I → K
  ind : LinearIndependent Z2 bX
  kind : Grid ai → Option (Fin 3 × I)
  (x y z d : Grid ai → Grid ab → Fin 32 → Fm Z2 P U)
  row : Grid ai → Grid ab → Option G
  (A B D : Grid ai → Grid ab → Fm K P U)
  C : G → Fm K P U
  γ : G → ℕ
  i0 : G → Grid ab
  j0 : Grid ai
  inj : Function.Injective (Sum.elim (fun s : Grid ab × Fin 3 => expo ab ex s.1 + s.2) γ)
  le : ∀ s, Sum.elim (fun s : Grid ab × Fin 3 => expo ab ex s.1 + s.2) γ s ≤ deg
  lr : ∀ j i g, row j i = some g → expo ab ex i ≤ γ g
  l0 : ∀ g, expo ab ex (i0 g) ≤ γ g
  /-- pads of the skip round and of the digits (0 without a mask) -/
  p0 : ℕ → Fm K P U
  (p1 p2 : ℕ → ℕ → Fm K P U)
variable (L : K3 K P U G I) (B : FB Kp U) (Gx : ℕ → P → Kp) {Cm : Type} [Fintype Cm] (εm : ℚ) (Θ : Cm → K →ₗ[Z2] Kp)
namespace K3
open Classical in
/-- (a, b', c', d) -/
noncomputable def tab (r : K) (u : Fin 32) (j : Grid L.ai) (i : Grid L.ab) : Fm K P U × Fm K P U × Fm K P U × Fm K P U :=
  (L.kind j).elim (L.A j i, (L.row j i).elim 0 fun g => r ^ (L.γ g - expo _ L.ex i) • L.B j i, 0, L.D j i)
    (fun k => (up (L.x j i u), (r ^ k.1.1 * L.bX k.2) • up (L.y j i u), (r ^ k.1.1 * L.bX k.2) • up (L.z j i u), up (L.d j i u))) +
  (0, 0, if j = L.j0 then ∑ g with L.i0 g = i, r ^ (L.γ g - expo _ L.ex i) • L.C g else 0, 0)
/-- all adder bits and all rows -/
def Rel (W : P → U → Z2) : Prop := (∀ u i k, ∑ j with L.kind j = some k, (ev W (L.x j i u) * ev W (L.y j i u) * (1 + ev W (L.d j i u)) + ev W (L.z j i u)) = 0) ∧
  ∀ g, ∑ i, ∑ j with L.kind j = none ∧ L.row j i = some g, ev W (L.A j i) * ev W (L.B j i) * (1 + ev W (L.D j i)) + ev W (L.C g) = 0
noncomputable def front : Pt (Out P Kp) :=
  round (L.deg / q) Unit K inferInstance fun _ r =>
  round (93 / q) (Fin 62 → K) K inferInstance fun m z =>
  (digits L.pt 3 Unit L.ai (fun _ _ => 1) L.p1 (∑ t, lag L.sp 93 z (Fin.natAdd 32 t) • (m t, L.p0 t)) ()).bind fun o1 =>
  (digits L.pt 3 Unit L.ab (fun d u => r ^ (L.ex d * u)) L.p2 o1.2.1 ()).bind fun o2 =>
  round (1 / q + εm) (K × K) ((Bool → K) × Cm) inferInstance fun ya c =>
  let t := ∑ i, o2.1 i • (∑ j, o1.1 j • (∑ u, lag L.sp 31 z u • L.tab r u) j) i
  let f := (ya.1 * (1 + ya.2)) • t.2.1 + t.2.2.1 + c.1 true • t.1 + c.1 false • t.2.2.2 + o2.2.1.2
  (desc B.fr B.hs (Θ c.2 (o2.2.1.1 + c.1 true * ya.1 + c.1 false * ya.2 - f.1))).bind fun o => ret (True, B.sw Gx (fun p u => Θ c.2 (f.2 p u)) o.1, o.2)
lemma lab {S} (h : ∀ n ∈ L.deg :: 93 :: (L.ai ++ L.ab).map (3 * ·), (n : ℚ) / q ∈ S) (h1 : 1 / q + εm ∈ S)
    (h2 : 1 / (Fintype.card Kp : ℚ) ∈ S) : LabS S (L.front B Gx εm Θ) :=
  have k := fun a e => h (3 * a) (.tail _ (.tail _ (List.mem_map_of_mem e)))
  .round (h _ (by simp)) fun _ _ => .round (h 93 (by simp)) fun _ _ => (lab_digits _ _ _ _ _ fun a e => k a (by simp [e])).bind fun _ =>
    (lab_digits _ _ _ _ _ fun a e => k a (by simp [e])).bind fun _ => .round h1 fun _ _ => (lab_desc _ h2 _ _).bind fun _ => .ret

variable (W : P → U → Z2)
def Pv (t : Fm K P U × Fm K P U × Fm K P U × Fm K P U) : K := ev W t.1 * ev W t.2.1 * (1 + ev W t.2.2.2) + ev W t.2.2.1
lemma Pv_dg : Dg (Pv W : _ → K) 3 := by
  have l := Dg.lin (ev (K := K) W)
  exact (((l.comp (.fst K _ (Fm K P U × Fm K P U × Fm K P U))).mul ((l.comp (.fst K _ _)).comp (.snd K _ _))).mul
    (((Dg.const 1).mono zero_le_one).add (((l.comp (.snd K _ _)).comp (.snd K _ _)).comp (.snd K _ _)))).add
    ((((l.comp (.fst K _ _)).comp (.snd K _ _)).comp (.snd K _ _)).mono (by omega))
def Sv (r : K) (T : Grid L.ai → Grid L.ab → Fm K P U × Fm K P U × Fm K P U × Fm K P U) : K :=
  ∑ j, wt _ (fun _ _ => 1) j * ∑ i, wt _ (fun d u => r ^ (L.ex d * u)) i * Pv W (T j i)
def cf (u : Fin 32) : Grid L.ab × Fin 3 ⊕ G → K := Sum.elim (fun s => ∑ t, L.bX t * algebraMap Z2 K (∑ j with L.kind j = some (s.2, t),
    (ev W (L.x j s.1 u) * ev W (L.y j s.1 u) * (1 + ev W (L.d j s.1 u)) + ev W (L.z j s.1 u)))) fun g =>
  ∑ i, ∑ j with L.kind j = none ∧ L.row j i = some g, ev W (L.A j i) * ev W (L.B j i) * (1 + ev W (L.D j i)) + ev W (L.C g)
lemma Sv_eq (r u) : L.Sv W r (L.tab r u) =
    ∑ s, L.cf W u s * r ^ Sum.elim (fun s : Grid L.ab × Fin 3 => expo _ L.ex s.1 + s.2) L.γ s := by
  classical
  have : ∀ j i, r ^ expo _ L.ex i * Pv W (L.tab r u j i) = (∑ e : Fin 3, ∑ t, if L.kind j = some (e, t) then L.bX t * algebraMap Z2 K
      (ev W (L.x j i u) * ev W (L.y j i u) * (1 + ev W (L.d j i u)) + ev W (L.z j i u)) * r ^ (expo _ L.ex i + e) else 0) +
      ((∑ g, if L.kind j = none ∧ L.row j i = some g then ev W (L.A j i) * ev W (L.B j i) * (1 + ev W (L.D j i)) * r ^ L.γ g else 0) +
      ∑ g, if j = L.j0 then if L.i0 g = i then ev W (L.C g) * r ^ L.γ g else 0 else 0) := fun j i => by
    simp only [tab, Pv, Prod.fst_add, Prod.snd_add, add_zero, map_add, mul_add (r ^ _), ← add_assoc]
    congr 1
    · rcases L.kind j with _ | ⟨e, t⟩
      · rcases h : L.row j i with _ | g
        · simp
        · simp [← pow_mul_pow_sub r (L.lr _ _ _ h)]; ring
      · simp [ev_up, ite_and]; ring
    · split_ifs
      · rw [map_sum, mul_sum, sum_filter]
        refine sum_congr rfl fun g _ => ite_congr rfl (fun h => ?_) fun _ => rfl
        rw [← pow_mul_pow_sub r (L.l0 g), h, map_smul, smul_eq_mul]; ring
      · simp
  simp only [Fintype.sum_sum_type, cf, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, add_mul, sum_mul, sum_filter, map_sum,
    mul_sum, apply_ite (algebraMap Z2 K), map_zero, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Sv, wt_one, one_mul, wt_pow, this, sum_add_distrib]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · iterate 2 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    exact sum_comm
  · symm
    rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]
  · rw [sum_eq_single L.j0 (fun j _ n => by simp [n]) (by simp), sum_comm]; simp
lemma rel_iff : L.Rel W ↔ ∀ u s, L.cf W u s = 0 := by
  simp only [Rel, Sum.forall, cf, Sum.elim_inl, Sum.elim_inr, FlatSoundness.packed_zero L.ind, forall_and, forall_const, funext_iff, Pi.zero_apply]
  exact and_congr_left' ⟨fun h u s t => h u s.1 (s.2, t), fun h u i k => h u (i, k.1) k.2⟩

/-- **Three-operand adders**: errors deg, 93, 3a a digit, 1/q + εm (Θ = all maps, Pr_map; or times om at two levels), 2^-κ a descent round; complete when del = 0 -/
theorem three_adder_reduce (h0 : 0 ≤ εm) (hΘ : ∀ e ≠ 0, ∀ d, Pr (fun c => Θ c e = d) ≤ εm) (Om : P → Kp) : Red (L.front B Gx εm Θ) (L.Rel fun p => B.e.repr (Om p)) (Out.no Om) fun s => B.del Gx Om = 0 → s.yes Om := by
  classical
  set W : P → U → Z2 := fun p => B.e.repr (Om p)
  refine .round (fun _ r => ∀ u, L.Sv W r (L.tab r u) = 0) (fun k _ => ?_)
    (fun k => ⟨(), fun r u => by simp [Sv_eq, (L.rel_iff W).1 k]⟩) fun _ r => ?_
  · rw [rel_iff] at k
    push Not at k
    obtain ⟨u, s, k⟩ := k
    refine (Pr_mono fun r e => ?_).trans (Pr_poly (g := ∑ s, monomial _ (L.cf W u s)) (fun z => k ?_)
      (natDegree_sum_le_of_forall_le _ _ fun s _ => (natDegree_monomial_le _).trans (L.le s)))
    · simpa only [Sv_eq, eval_finsetSum, eval_monomial] using e u
    · simpa only [finsetSum_coeff, coeff_monomial, L.inj.eq_iff, sum_ite_eq', mem_univ, ite_true, coeff_zero] using congrArg (coeff · (Sum.elim (fun s : Grid L.ab × Fin 3 => expo _ L.ex s.1 + s.2) L.γ s)) z
  have d1 := (Pv_dg (K := K) W).pi (wt L.ab fun d u => r ^ (L.ex d * u))
  obtain ⟨g, g1, g2⟩ := d1.pi (wt L.ai fun _ _ => 1) _ 31 (lagP L.sp 31) (L.tab r) (lag_deg L.hs (by omega))
  have g3 : ∀ u : Fin 32, g.eval (L.sp u) = L.Sv W r (L.tab r u) := fun u => by
    rw [← g2]; simp only [← lag.eq_1, lag_node L.hs (show 31 ≤ 93 by omega), ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, Sv]
  let w : (Fin 62 → K) → Fin (32 + 62) → K := fun m => Fin.append 0 fun t => m t - ev W (L.p0 t)
  refine .round (fun m z => ∑ u, lag L.sp 93 z u * w m u = g.eval z)
    (fun k m => vals L.hs le_rfl g1 fun y => k fun u => by simpa [w, g3] using (y (Fin.castAdd 62 u)).symm)
    (fun k => ⟨fun t => g.eval (L.sp (32 + t)) + ev W (L.p0 t), fun z => ?_⟩) fun m z =>
    .bind (.iff (digits_rd L.hp d1 (by omega) (ev W) _ _ _ _ _ (∑ u, lag L.sp 31 z u • L.tab r u)
      (fun a e => L.hN a (by simp [e])) fun _ => rfl) ?_) fun o1 =>
    .bind (digits_rd L.hp (Pv_dg W) (by omega) (ev W) _ _ _ _ _ _ (fun a e => L.hN a (by simp [e])) (by simp)) fun o2 => ?_
  · rw [← lag_int L.hs le_rfl g1]
    exact sum_congr rfl fun u _ => congrArg _ (Fin.addCases (m := 32) (n := 62) (fun u => by simp [w, g3, k]) (fun t => by simp [w]) u)
  · simp only [lag.eq_1 L.sp 31, g2]
    rw [Fin.sum_univ_add (a := 32) (b := 62)]
    simp [w, Prod.fst_sum, Prod.snd_sum, mul_sub, sub_eq_iff_eq_add]
  generalize ∑ i, o2.1 i • (_ : Fm K P U × Fm K P U × Fm K P U × Fm K P U) = t
  have key : ∀ (ya : K × K) (c : (Bool → K) × Cm) (f : Fm K P U), f = (ya.1 * (1 + ya.2)) • t.2.1 + t.2.2.1 + c.1 true • t.1 + c.1 false • t.2.2.2 + o2.2.1.2 →
      (Θ c.2 (o2.2.1.1 - (ya.1 * (1 + ya.2) * ev W t.2.1 + ev W t.2.2.1 + ev W o2.2.1.2) +
        (c.1 true * (ya.1 - ev W t.1) + c.1 false * (ya.2 - ev W t.2.2.2))) = B.del Gx Om ↔
      Θ c.2 (o2.2.1.1 + c.1 true * ya.1 + c.1 false * ya.2 - f.1) = ∑ p, ∑ u, B.bit (Om p) u * Θ c.2 (f.2 p u) + B.del Gx Om + 0) := fun ya c f e => by
    have : ∑ p, ∑ u, B.bit (Om p) u * Θ c.2 (f.2 p u) = Θ c.2 (ev W f - f.1) := by
      simp [ev, FB.bit, ← Algebra.smul_def, W]
    rw [this, add_zero, ← sub_eq_iff_eq_add', ← map_sub, sub_sub_sub_cancel_right, e]
    simp only [map_add (ev W), map_smul, smul_eq_mul]
    ring_nf
  refine ⟨fun k => .round _ (fun ya => ?_) fun ya c n => ((B.ring Gx _ Om _ 0).1 ((key ya c _ rfl).not.1 n)).bind fun o y =>
    .ret fun _ => by simpa using y, fun k => .round (ev W t.1, ev W t.2.2.2) fun c => ?_⟩
  · refine le_trans (Pr_step (fun μ : Bool → K => o2.2.1.1 - (ya.1 * (1 + ya.2) * ev W t.2.1 + ev W t.2.2.1 + ev W o2.2.1.2) +
        (μ true * (ya.1 - ev W t.1) + μ false * (ya.2 - ev W t.2.2.2)) = 0)
      (fun c : (Bool → K) × Cm => Θ c.2 (o2.2.1.1 - (ya.1 * (1 + ya.2) * ev W t.2.1 + ev W t.2.2.1 + ev W o2.2.1.2) +
        (c.1 true * (ya.1 - ev W t.1) + c.1 false * (ya.2 - ev W t.2.2.2))) = B.del Gx Om)
      (c := εm) h0 fun μ e => hΘ _ e _) (add_le_add ((Pr_mono fun μ e => ?_).trans
      (Pr_aff (d := fun b => cond b (ya.1 - ev W t.1) (ya.2 - ev W t.2.2.2)) (c := ya.1 * (1 + ya.2) * ev W t.2.1 + ev W t.2.2.1 + ev W o2.2.1.2 - o2.2.1.1)
        (by_contra fun e => k ?_))) le_rfl)
    · rw [Fintype.sum_bool, cond, cond]; linear_combination e
    push Not at e
    rw [Pv, ← sub_eq_zero.1 (congrFun e.1 true), ← sub_eq_zero.1 (congrFun e.1 false)]; linear_combination -e.2
  · by_cases d : B.del Gx Om = 0
    · exact ((B.ring Gx _ Om _ 0).2 ((key _ c _ rfl).1 (by rw [d, k, Pv, mul_right_comm]; simp))).bind fun o y => .ret fun _ _ => by simpa using y
    · exact ((B.ring 0 0 Om _ _).2 (by simp [FB.del]; rfl)).bind fun o y => .ret fun e => absurd e d
end K3
end Adders
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.K3.three_adder_reduce
