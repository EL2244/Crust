import ResidueFormRuns
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] xi om un16 frob in
/-- The residue instance with the public data chosen from q alone; any wires and unused elements t0; pad cells, phi, hp pinned. -/
theorem instance_residue {S : Type} [Field S] [Fintype S] [Algebra S LL] (hS : Fintype.card S = 2 ^ 16) (N l m' j e rows : ℕ)
    (x : Fin N ↪ S) (xs : ℕ → S[X]) (hx : ∀ i, (xs i).degree = ((e + 1) * i : ℕ)) (x0 : xs 0 = 1) (h1 : 1 ≤ m') (h4 : m' ≤ 4) (hj : j * (e + 1) = m' * 8) (hr : 55 ≤ rows * m') (q : ℕ → B) :
    ∃ (pb : PubR S LL (Fin N) (Fin 4) Unit Empty (Fin rows) (Fin j) (Fin m') 2 5 3) (cell : ℕ → Fin rows × Fin m'),
      CompR pb cell (fun t b h => ixS (t, b, h)) q ∧ pb.φ = frob ∧ (∀ h, pb.hp h = algebraMap K LL (om be 12 h)) ∧ pb.Pi.2 = 0 ∧ (∀ W < 31, (cell W).1 = W / m' ∧ (cell W).2 = W % m') ∧
      pb.n1 = 2 ∧ pb.n2 = 4 ∧ pb.e = e ∧ pb.d = m' * 8 + l + e ∧ pb.x = x ∧ (∀ i, pb.xs i = xs i) ∧ Function.Injective pb.hp ∧
      (∀ b, pb.z b = xi b ∧ pb.ka b = algebraMap K LL (be b) ∧ (minpoly S (pb.z b)).natDegree = 8) ∧
      (∀ key t0, (∀ W < 31, t0 (cell W) = pk16 fun i => wires key (16 * W + i)) → Sat (pk key) (wire16 cell t0)) ∧
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (pj : (Fin j → Fin (pb.d + 1) → S) →+ Q) (co : S[X] →ₗ[S] (Fin (pb.d + 1) → S))
        (pad : FrontR LL 2 5 3 pb.n1 pb.n2 → Fin 24 → LL), HEq pad padR ∧ ∀ t0, ∃ z : pb.LayR l Q, z.pj = pj ∧ z.co = co ∧
        (∀ f u, z.tbl f u = if h : 31 ≤ m' * u.1.1 + u.2.1 ∧ m' * u.1.1 + u.2.1 < 55 then
          pad f ⟨m' * u.1.1 + u.2.1 - 31, by omega⟩ else t0 u) ∧ ∀ f, pb.Rel (z.tbl f) ↔ Sat q (wire16 cell t0) := by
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
  let kp : Fin 24 → Fin rows × Fin m' ⊕ Empty → LL := fun n => Pi.single (.inl (cl ⟨31 + n, by omega⟩)) 1
  let tb : (Fin rows × Fin m' → LL) → FrontR LL 2 5 3 2 4 → Fin rows × Fin m' → LL := fun t0 f u =>
    if h : 31 ≤ m' * u.1.1 + u.2.1 ∧ m' * u.1.1 + u.2.1 < 55 then padR f ⟨m' * u.1.1 + u.2.1 - 31, by omega⟩
    else t0 u
  have rd : ∀ {t0} f n, ∑ u, kp n u * Sum.elim (tb t0 f) (0 : Empty → LL) u = padR f n := fun f n => by
    simp only [kp, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Sum.elim_inl, tb, nm]
    rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by simp)
  have ep : ∀ {t0} f n ψ k, evF (Sum.elim (tb t0 f) 0) ψ k (pad0 (kp n), 0) = padR f n := fun f n ψ k =>
    (add_zero _).trans ((lin_pad0 _ _ _ _).trans (rd f n))
  have tw : ∀ t0 f W, tb t0 f (cl ⟨W % 31, by omega⟩) = t0 (cl ⟨W % 31, by omega⟩) := fun t0 f W => by
    simp only [tb, nm]; rw [dif_neg (by omega)]
  obtain ⟨A, B', C', Li, hc, su⟩ := compR_ex (Y := Empty) (α := Fin m') (Rw := Fin rows) ⟨x, fun h : Fin 4 => algebraMap K LL (om be 12 h), frob, 2, 4,
    m' * 8 + l + e, e, fun b => xi b, fun b => algebraMap K LL (be b), fun i : Fin j => xs i,
    fun w i s => sp (fun b => w (s, b) / algebraMap K LL (be b)) i, fun _ _ _ => sd _ _, fun w s b => by
      rw [← Finset.sum_range fun i => xs i * sp _ i, ← sv, lv, mul_div_cancel₀ _ (kne b)],
    0, 0, 0, 0, 0, fun i => (pad0 (kp ⟨11 + i, by omega⟩), 0),
    fun i : Fin 5 => ((pad0 (kp ⟨14 + 2 * i, by omega⟩), 0), (pad0 (kp ⟨15 + 2 * i, by omega⟩), 0)),
    fun t => (pad0 (kp ((ia t).castLE (by omega))), 0),
    (∑ s : Fin 3, padAt frob s.1 (kp ⟨4 + s, by omega⟩) + ∑ s : Fin 4, padAt frob (s.1 + 3) (kp ⟨7 + s, by omega⟩), 0)⟩
    (fun W => cl ⟨W % 31, by omega⟩) (fun t b h => ixS (t, b, h)) (fun u hu =>
      ⟨fun i => (u / 128).testBit i, fun i => (u / 4).testBit i, ⟨u % 4, by omega⟩, ix_onto u hu⟩) q rfl rfl rfl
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
  refine ⟨_, _, hc, rfl, fun _ => rfl, rfl, fun W h => by simp only [cl, Nat.mod_eq_of_lt h, and_self], rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
    (algebraMap K LL).injective.comp (points_inj 4 (by norm_num)), fun b => ⟨rfl, rfl, dz b⟩, fun key t0 ht => key_sat key _ fun u hu => ?_, LinearMap.ker Φ, inferInstance, Fintype.ofFinite _, pj, co, padR, HEq.rfl, fun t0 =>
    ⟨⟨tb t0, Set.range fun W => Sum.inl (cl ⟨W % 31, by omega⟩), fun u ⟨W, h⟩ f f' => by rw [← Sum.inl.inj h, tw, tw], fun i b h => (su i b h).1, fun i b h => (su i b h).2.1,
      fun i b h => (su i b h).2.2.1, fun _ => (su default default 0).2.2.2,
      fun i => ⟨⟨_, rfl⟩, fun f => (ep f _ _ _).trans (by fin_cases i <;> rfl)⟩,
      fun i => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun f => (congrArg₂ Prod.mk (ep f _ _ _) (ep f _ _ _)).trans (by fin_cases i <;> rfl)⟩,
      fun t => ⟨⟨_, rfl⟩, fun f => (ep f _ _ _).trans (by
        rw [show t = ![t 0, t 1] by funext i; fin_cases i <;> rfl]; cases t 0 <;> cases t 1 <;> rfl)⟩,
      fun s : Fin 3 => kp ⟨4 + s, by omega⟩, fun s : Fin 4 => kp ⟨7 + s, by omega⟩, rfl, fun f s => (rd f _).trans (by fin_cases s <;> rfl), fun f s => (rd f _).trans (by fin_cases s <;> rfl),
      fun t s => lift fun b => t (s, b), _, fun t s b => lv _ b, fun t s => (add_le_add (ln _) le_rfl).trans (by simp only []; omega),
      f2, fun p => f3 _, ?_, pj, mk, co, fun c => (degreeLTEquiv S _).apply_symm_apply c, fun c => ?_, mc, hp⟩,
    rfl, rfl, fun _ _ => rfl, fun f => (relR_iff hc _).trans ?_⟩⟩
  · show un16 (t0 _) _ = _
    have : ∀ b, un16 (pk16 b) = b := by unfold un16; exact (LinearEquiv.ofBijective _ pk16_bij).symm_apply_apply
    rw [ht _ (by omega), this]; exact congrArg (wires key) (by simp only []; omega)
  · have := natDegree_prod_le univ fun b : Fin m' => minpoly S (xi b)
    simp only [dz, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this ⊢; omega
  · exact natDegree_le_of_degree_le (by
      have := mem_degreeLT.1 ((degreeLTEquiv S _).symm c).2
      exact Order.le_of_lt_succ (this.trans_le (by simp only []; rfl)))
  · exact iff_of_eq (congrArg (Sat q) (funext fun u => congrArg (un16 · _) (tw t0 f _)))
end AesProofSig
#print axioms AesProofSig.instance_residue
