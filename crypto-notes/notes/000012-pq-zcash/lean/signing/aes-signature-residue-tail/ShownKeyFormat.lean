import LayoutCoefficients
import ResidueFormWeights
open Finset Polynomial
namespace AesProofSig
open AesBytes WideWeights
attribute [local irreducible] xi om un16 frob in
/-- The second byte format, shown key, tb = 1, down to field elements: points, places, bases, cells, pads, forms and omitted symbols are
those of the format and are fixed before pk; tail_list_test and tail_unique_fit (at their sets with tb = 1), weightsShown, sim, joinAny, joinM, joinP apply, for any wires and unused elements t0. -/
theorem fmtShown {S : Type} [Field S] [Fintype S] [Algebra S LL] (hS : Fintype.card S = 2 ^ 16) (N l m' j e c0 rows : ℕ) (hN : N ≤ 4096)
    (set : (m', j, e, c0) ∈ [(1, 4, 1, 2), (1, 8, 0, 1), (2, 4, 3, 2), (3, 4, 5, 2)]) (hr : 55 ≤ rows * m') :
    ∃ (p : PubR S LL (Fin N) (Fin 4) Unit (Fin 3) (Fin rows) (Fin j) (Fin m') 2 5 3) (cl : Fin 55 → Fin rows × Fin m'),
      let cell := fun W : ℕ => cl ⟨W % 31, by omega⟩
      let kp : Fin 24 → Fin rows × Fin m' ⊕ Fin 3 → LL := fun n => Pi.single (.inl (cl ⟨31 + n, by omega⟩)) 1
      (∀ n, (cl n).1 = n.1 / m' ∧ (cl n).2 = n.1 % m') ∧ p.e = e ∧ p.d = m' * 8 + l + e ∧ Function.Injective p.x ∧
      (∀ i, algebraMap S LL (p.x i) = algebraMap K LL (om be 12 i)) ∧ (∀ i, p.xs i = NN S ((e + 1) * i)) ∧
      (∀ h, p.hp h = algebraMap K LL (om be 12 h)) ∧ Function.Injective p.hp ∧
      (∀ b, p.z b = xi b ∧ p.ka b = algebraMap K LL (be b) ∧ (minpoly S (p.z b)).natDegree = 8) ∧
      (∀ t, p.pa t = (pad0 (kp ((ia t).castLE (by omega))), 0)) ∧ (∀ i, p.ζq i = (pad0 (kp ⟨11 + i, by omega⟩), 0)) ∧
      (∀ i, p.ζ i = ((pad0 (kp ⟨14 + 2 * i, by omega⟩), 0), (pad0 (kp ⟨15 + 2 * i, by omega⟩), 0))) ∧
      p.Pi = (∑ s : Fin 3, padAt frob s.1 (kp ⟨4 + s, by omega⟩) + ∑ s : Fin 4, padAt frob (s.1 + 3) (kp ⟨7 + s, by omega⟩), 0) ∧
      (∀ key q t0, (∀ i < 32, pk key i = q i) → (∀ W < 31, t0 (cell W) = pk16 fun i => wires key (16 * W + i)) → Sat q (wire16 cell t0)) ∧
      ∀ xc fc : ℕ → _, (∀ u, Evs cell (xc u) fun q v => xin q v u) → (∀ i, Evs cell (fc i) fun q v => fcl q v i) → ∀ pv, pv 2 = 1 →
      let pb := fm {p with pubv := pv} lvS (fun u => wbShown cell (ixS u)) (fun u => xc (ixS u)) fun _ β => pack16 fun i => fc i β
      CompR pb cell (fun t b h => ixS (t, b, h)) (q2 pv) ∧ ∀ t0, ∃ z : pb.LayR l (Fin j → {c : Fin (pb.d + 1) // c0 ≤ c} → S),
        (∀ c, z.mk' c = ∑ t, c t • NN S t) ∧ (∀ W i c, z.pj W i c = W i c) ∧
        (z.fp.Monic ∧ z.fp.natDegree = m' * 8 ∧ ∀ t s, (z.Dt t s).natDegree ≤ m' * 8) ∧
        (∀ f u, z.tbl f u = if h : 31 ≤ m' * u.1.1 + u.2.1 ∧ m' * u.1.1 + u.2.1 < 55 then
          padR f ⟨m' * u.1.1 + u.2.1 - 31, by omega⟩ else t0 u) ∧ ∀ f, pb.Rel (z.tbl f) ↔ Sat (q2 pv) (wire16 cell t0) := by
  obtain ⟨h1, h4, hj⟩ : 1 ≤ m' ∧ m' ≤ 4 ∧ j * (e + 1) = m' * 8 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at set
    rcases set with s | s | s | s <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := s <;> omega
  obtain ⟨x, hxx⟩ := pts_S hS N hN
  obtain ⟨xs, hxs⟩ : ∃ xs : ℕ → S[X], ∀ i, xs i = NN S ((e + 1) * i) := ⟨_, fun _ => rfl⟩
  have hx : ∀ i, (xs i).degree = ((e + 1) * i : ℕ) := fun i => hxs i ▸ NN_deg _
  have x0 : xs 0 = 1 := hxs 0
  have fr : Module.finrank S LL = 8 := by
    have := Module.card_eq_pow_finrank (K := S) (V := LL)
    rw [card_L, hS, ← pow_mul] at this
    have := Nat.pow_right_injective (le_refl 2) this; omega
  have dz : ∀ b : Fin m', (minpoly S (xi b)).natDegree = 8 := fun b => (xi_ok hS b (by omega)).1
  have crt : ∀ w : Fin m' → LL, ∃ g : S[X], g.degree < (m' * 8 : ℕ) ∧ ∀ b : Fin m', aeval (xi b) g = w b := fun w => by
    obtain ⟨g, hg⟩ := (TailVanishing.crt (K := S) (fun b : Fin m' => xi b) (fun b => by rw [dz, fr]) fun b b' n h =>
      n (Fin.ext ((xi_ok hS b (by omega)).2 b' (by omega) h))).2 w
    exact ⟨g, (mem_degreeLT.1 g.2).trans_eq (by rw [fr, Fintype.card_fin]), congrFun hg⟩
  choose lift ld lv using crt
  have ln : ∀ w, (lift w).natDegree ≤ m' * 8 := fun w => natDegree_le_of_degree_le (ld w).le
  choose sp sd sv using fun w => splitX e xs hx j (lift w) (hj ▸ ld w)
  have kne : ∀ b : Fin m', algebraMap K LL (be b) ≠ 0 := fun b => (_root_.map_ne_zero _).2 (be_ne b (by omega))
  let cl : Fin 55 → Fin rows × Fin m' := fun n => (⟨n / m', Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩, ⟨n % m', Nat.mod_lt _ h1⟩)
  have nm : ∀ n, m' * (cl n).1.1 + (cl n).2.1 = n := fun n => Nat.div_add_mod _ _
  let kp : Fin 24 → Fin rows × Fin m' ⊕ Fin 3 → LL := fun n => Pi.single (.inl (cl ⟨31 + n, by omega⟩)) 1
  let tb : (Fin rows × Fin m' → LL) → FrontR LL 2 5 3 2 4 → Fin rows × Fin m' → LL := fun t0 f u =>
    if h : 31 ≤ m' * u.1.1 + u.2.1 ∧ m' * u.1.1 + u.2.1 < 55 then padR f ⟨m' * u.1.1 + u.2.1 - 31, by omega⟩
    else t0 u
  have rd : ∀ {t0 pv} f n, ∑ u, kp n u * Sum.elim (tb t0 f) pv u = padR f n := fun f n => by
    simp only [kp, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Sum.elim_inl, tb, nm]
    rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by simp)
  have ep : ∀ {t0 pv} f n ψ k, evF (Sum.elim (tb t0 f) pv) ψ k (pad0 (kp n), 0) = padR f n := fun f n ψ k =>
    (add_zero _).trans ((lin_pad0 _ _ _ _).trans (rd f n))
  have tw : ∀ t0 f W, tb t0 f (cl ⟨W % 31, by omega⟩) = t0 (cl ⟨W % 31, by omega⟩) := fun t0 f W => by
    simp only [tb, nm]; rw [dif_neg (by omega)]
  let p : PubR S LL (Fin N) (Fin 4) Unit (Fin 3) (Fin rows) (Fin j) (Fin m') 2 5 3 := ⟨x, fun h : Fin 4 => algebraMap K LL (om be 12 h), frob, 2, 4,
    m' * 8 + l + e, e, fun b => xi b, fun b => algebraMap K LL (be b), fun i : Fin j => xs i,
    fun w i s => sp (fun b => w (s, b) / algebraMap K LL (be b)) i, fun _ _ _ => sd _ _, fun w s b => by
      rw [← Finset.sum_range fun i => xs i * sp _ i, ← sv, lv, mul_div_cancel₀ _ (kne b)],
    0, 0, 0, 0, 0, fun i => (pad0 (kp ⟨11 + i, by omega⟩), 0),
    fun i : Fin 5 => ((pad0 (kp ⟨14 + 2 * i, by omega⟩), 0), (pad0 (kp ⟨15 + 2 * i, by omega⟩), 0)),
    fun t => (pad0 (kp ((ia t).castLE (by omega))), 0),
    (∑ s : Fin 3, padAt frob s.1 (kp ⟨4 + s, by omega⟩) + ∑ s : Fin 4, padAt frob (s.1 + 3) (kp ⟨7 + s, by omega⟩), 0)⟩
  let mk : (Fin (m' * 8 + l + e + 1) → S) →ₗ[S] S[X] := (degreeLT S _).subtype.comp (degreeLTEquiv S _).symm.toLinearMap
  let co : S[X] →ₗ[S] (Fin (m' * 8 + l + e + 1) → S) := LinearMap.pi fun i => lcoeff S i
  have mc : ∀ W : S[X], W.natDegree ≤ m' * 8 + l + e → mk (co W) = W := fun W h => congrArg Subtype.val
    ((degreeLTEquiv S _).symm_apply_apply ⟨W, mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h))⟩)
  let Φ : (Fin j → Fin (m' * 8 + l + e + 1) → S) →ₗ[S] LL :=
    { toFun W := TailVanishing.ev (fun b : Fin m' => xi b) (fun b => algebraMap K LL (be b)) (∑ i, xs i.1 * mk (W i))
      map_add' := fun a b => by simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib, TailVanishing.ev_add]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← smul_sum, TailVanishing.ev, RingHom.id_apply] }
  obtain ⟨pj, hp⟩ := sec_ex Φ fun y => by
    have j0 : 0 < j := Nat.pos_of_ne_zero fun z => by rw [z] at hj; omega
    refine ⟨Pi.single ⟨0, j0⟩ (co (lift (Pi.single ⟨0, h1⟩ (y / algebraMap K LL (be 0))))), ?_⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_eq_single ⟨0, j0⟩ (fun i _ n => by rw [Pi.single_eq_of_ne n, map_zero, mul_zero]) (by simp), Pi.single_eq_same,
      mc _ ((ln _).trans (by omega)), x0, one_mul, TailVanishing.ev,
      sum_eq_single ⟨0, h1⟩ (fun i _ n => by rw [lv, Pi.single_eq_of_ne n, mul_zero]) (by simp), lv, Pi.single_eq_same]
    exact mul_div_cancel₀ _ (kne ⟨0, h1⟩)
  obtain ⟨f1, f2, f3⟩ := TailVanishing.f_facts (K := S) (fun b : Fin m' => xi b) fun b => by rw [dz]; norm_num
  refine ⟨p, cl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, x.injective, hxx, fun _ => hxs _, fun _ => rfl,
    (algebraMap K LL).injective.comp (points_inj 4 (by norm_num)), fun b => ⟨rfl, rfl, dz b⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
    fun key q t0 hk ht => sat_congr hk (key_sat key _ fun u hu => ?_), fun xc fc ex ef pv h2 => ?_⟩
  · show un16 (t0 _) _ = _
    have : ∀ b, un16 (pk16 b) = b := by unfold un16; exact (LinearEquiv.ofBijective _ pk16_bij).symm_apply_apply
    rw [ht _ (by omega), this]; exact congrArg (wires key) (by simp only []; omega)
  intro pb
  obtain ⟨hc, su⟩ := compAllInputs xc fc ex ef {p with pubv := pv} h2
  refine ⟨hc, fun t0 => ?_⟩
  have fd : (∏ b : Fin m', minpoly S (xi b)).natDegree = m' * 8 := by
    rw [natDegree_prod_of_monic _ _ fun b _ => minpoly.monic (IsIntegral.of_finite S _)]
    simp only [dz, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  suffices h : ∃ z : pb.LayR l (LinearMap.ker Φ), z.tbl = tb t0 ∧ z.fp = ∏ b : Fin m', minpoly S (xi b) ∧
      z.Dt = fun t s => lift fun b => t (s, b) by
    obtain ⟨z, hz, g1, g2⟩ := h
    obtain ⟨z', a, b, c, d1, d2⟩ := lay_fmt hS set pb (show 1 ≤ m' * 8 + l + e by omega) (fun _ => ⟨rfl, rfl⟩) (fun _ => hxs _) z
    refine ⟨z', b, c, by rw [d1, d2, g1, g2]; exact ⟨f1, fd, fun _ _ => ln _⟩, fun f u => by rw [a, hz], fun f => (relR_iff hc _).trans ?_⟩
    rw [a, hz]
    exact iff_of_eq (congrArg (Sat _) (funext fun u => congrArg (un16 · _) (tw t0 f _)))
  refine ⟨⟨tb t0, WcShown fun W => cl ⟨W % 31, by omega⟩, fun u h f f' => by obtain ⟨W, rfl⟩ := h u rfl; exact (tw _ _ _).trans (tw _ _ _).symm, fun i b h => (su i b h).1, fun i b h => (su i b h).2.1,
      fun i b h => (su i b h).2.2.1, fun _ => (su default default 0).2.2.2,
      fun i => ⟨⟨_, rfl⟩, fun f => (ep f _ _ _).trans (by fin_cases i <;> rfl)⟩,
      fun i => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun f => (congrArg₂ Prod.mk (ep f _ _ _) (ep f _ _ _)).trans (by fin_cases i <;> rfl)⟩,
      fun t => ⟨⟨_, rfl⟩, fun f => (ep f _ _ _).trans (by
        rw [show t = ![t 0, t 1] by funext i; fin_cases i <;> rfl]; cases t 0 <;> cases t 1 <;> rfl)⟩,
      fun s : Fin 3 => kp ⟨4 + s, by omega⟩, fun s : Fin 4 => kp ⟨7 + s, by omega⟩, rfl, fun f s => (rd f _).trans (by fin_cases s <;> rfl), fun f s => (rd f _).trans (by fin_cases s <;> rfl),
      fun t s => lift fun b => t (s, b), _, fun t s b => lv _ b, fun t s => (add_le_add (ln _) le_rfl).trans (by show m' * 8 + e ≤ m' * 8 + l + e; omega),
      f2, fun p => f3 _, ?_, pj, mk, co, fun c => (degreeLTEquiv S _).apply_symm_apply c, fun c => ?_, mc, hp⟩, rfl, rfl, rfl⟩
  · show _ + l + e ≤ m' * 8 + l + e; omega
  · exact natDegree_le_of_degree_le (by
      have := mem_degreeLT.1 ((degreeLTEquiv S _).symm c).2
      exact Order.le_of_lt_succ (this.trans_le (by rfl)))
end AesProofSig
#print axioms AesProofSig.fmtShown
