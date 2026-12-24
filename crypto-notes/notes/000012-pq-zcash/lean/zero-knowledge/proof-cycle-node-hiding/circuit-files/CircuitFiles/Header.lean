import CircuitFiles.Checked
/-! The public input of a step hashes the statement and a true accumulator. -/
set_option linter.deprecated false
namespace StepInputs
open TowerField CompiledCircuits RecursiveGate GenericNodeText Finset
open RecursiveVerifier.NodeText hiding hdr Kd Nd V4 Op ev cD blk
open RecursiveVerifier (dE)
open RecursiveVerifier.ProductDecider (kr Gm rows_end)
open NodeHiding NodeHiding.Files
theorem eqT_eqn : ∀ n (y : ℕ → FF) j, j < 2 ^ n → TowerProofs.eqT (R n y) j = eqn n y j
  | 0, _, j, h => by rw [show j = 0 by omega]; rfl
  | n + 1, y, j, h => by
    rw [R_succ, TowerProofs.eqT, eqT_eqn n _ _ (by omega), eqn, eqn, prod_range_succ', mul_comm]
    rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [Nat.testBit_succ, Nat.testBit_zero, CharTwo.sub_eq_add, e, add_right_comm 1 (y 0) 1, CharTwo.add_self_eq_zero]
theorem ext_mle (n) (y M : ℕ → FF) : NodeHiding.ext n y M 0 = TowerProofs.mle (R n y) M := by
  rw [NodeHiding.ext_top, TowerProofs.mle_eq, len_R]; exact sum_congr rfl fun j l => by rw [eqT_eqn _ _ _ (mem_range.mp l)]
variable {g : Gt} {i : ℕ} {P : Plan} (S : Setup KK FF) (hx : S.x = AdjoinRoot.root fK) (t : g.ok = true) (m : i ∈ g.R.ids) (f : okFile g.k (g.R.C i) P = true) (h : okHeader g i P = true)
include hx t m f h
/-- In every table that satisfies the circuit, the public words are the digest of the words at P.st and P.acc, the id, the rank and 0,
and unless the root is the app's, the trapdoor call gives τ. The frame's bit is the word at P.br. -/
theorem file_header (v : ℕ → K) (one : v 168 = 1) (s : Sat S (circ (kr g.k) (Gm (g.R.C i))) (pub (iK ∘ v)) (table (iK ∘ v))) :
    let ρ := env RecursiveGate.tv g.R g.X i (g.a i) realC v; let hd := (P.st ++ P.acc).map v
    g.Rows i v ∧ R 7 (fun j => v (169 + j)) = (xof realC g.X.ka hd 0).1.l ++ [hd.getD 0 0, hd.getD 1 0, 0] ∧ hd.getD 0 0 = Leaf.n64 i ∧ g.Frame i v ∧ vk ρ (hdr (dim g.R i) 0) = hd ∧ ρ.v 304 = v P.br := by
  intro ρ hd
  simp only [okHeader, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨w, nb⟩, zb⟩, -⟩, e⟩, b⟩, -⟩ := h
  obtain ⟨y, n, rfl, ey⟩ := Gt.row t m
  obtain ⟨p, q, -⟩ := okB_id (okR_b (Gt.sp t).1) n
  have nb' : (g.R.s y.id).nb = 12 := (shOf_s _).2.2.1.trans nb
  have zb' : (g.R.s y.id).zb = 64 := q.2.2.2.trans (ey ▸ zb)
  have r := rows_end (Gt.sp t).2.1.1 ((okR_ok (Gt.sp t).1).2.2 _ m).2.2.1 ((file_rows S hx f zb' nb' v).mp s).2
  have rw' : g.Rows y.id v := ⟨one, fun j l => r.2.1 j (by rw [Gt.cap, ey, ← q.2.2.2] at l; exact (Nat.add_lt_of_lt_sub l).trans_le q.2.2.1), by rw [w]; exact r.2.2⟩
  have fr := Gt.frames t m rw'
  have eh : vk ρ (hdr (dim g.R y.id) 0) = hd := by
    have := congrArg (List.map (CompiledCircuits.ev v)) e
    rw [List.map_map, map_R] at this
    rw [vk, hdr, map_R]; exact (R_cg fun j _ => by rw [Nat.zero_add]; rfl).trans (this.trans (List.map_congr_left fun c _ => ev_vr c))
  obtain ⟨-, ⟨i0, -, ⟨z, z1, z2, z3, z4⟩, -⟩, ⟨d, d4, d5, d6⟩, -⟩ := id fr
  have g0 := fun j l => (congrArg (·.getD j 0) eh).symm.trans (hdr_v (ρ := ρ) (d := dim g.R y.id) (j := j) 0 l)
  refine ⟨rw', ?_, (g0 0 (by omega)).trans i0, fr, eh, (congrArg (CompiledCircuits.ev v) b).trans (ev_vr _)⟩
  rw [g0 0 (by omega), g0 1 (by omega), ← eh]
  erw [← z3, ← d4, ← d5, ← d6, show g.X.ka = uD z.1.1 from (congrArg uD z4).symm]
  have := congrArg uD ((congrArg (fun c => (c 0).lo) z1.1).symm.trans z2)
  exact congrArg (·.l ++ _) (d.trans this.symm)
omit m in
/-- The program's table holds the accumulator (p, M̃(p)), with p = 0 if there are no slots. -/
theorem file_accumulator {M w D} {v : ℕ → K} (e : iK ∘ v = P.prog S (kr g.k) M w D) : let n := (dim g.R i).pt; let p := R n fun j => if P.n = 0 then 0 else P.point (iK ∘ v) j
    R n (dE (P.acc.map v)) = p ∧ dE (P.acc.map v) n = TowerProofs.mle p M := by
  intro n p
  simp only [okHeader, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨-, pn⟩, l⟩, -⟩, h⟩ := h
  replace pn : P.n = 0 ∨ P.n = (dim g.R i).pt := by split at pn <;> simp [pn]
  obtain ⟨s1, -, -, -, -, s6, -, s8, -⟩ := Plan.ok_all (okFile_ok f)
  obtain ⟨wd, fx⟩ := Plan.prog_fix (S := S) (M := M) (w := w) (D := D) (okFile_ok f)
  have hv := Plan.val_eq (S := S) (M := M) (w := w) (D := D) (okFile_ok f)
  rw [← e] at fx hv
  replace l : P.acc.length = 3 * n + 3 := by
    simp only [Plan.drawsOk, Bool.and_eq_true, decide_eq_true_eq] at s6
    have := congrArg List.length l; simp [s6.1.2, Dm.n] at this; omega
  have k := fun x (u : x < 3 * n + 3) => (h x u).elim (same_ev (t := iK ∘ v)) fun a => by
    have := Plan.solved_holds s1 fx a.1.1
    rw [Con.Holds, Con.lhs, a.1.2, same_ev a.2, Files.ev_cons] at this
    exact (add_zero _).trans (CharTwo.add_eq_zero.mp this.symm)
  simp only [Files.ev_cons, Files.ev_nil, Files.iF_kT, iK1, map_one, one_mul, add_zero] at k
  have d : ∀ j ≤ n, dE (P.acc.map v) j = Files.ev (iK ∘ v) (tri [P.acc.getD (3 * j) 0, P.acc.getD (3 * j + 1) 0, P.acc.getD (3 * j + 2) 0]) := fun j u => by
    have y : ∀ x < 3 * n + 3, (P.acc.map v).getD x 0 = v (P.acc.getD x 0) := fun x u => by simp [l, u]
    rw [dE, y _ (by omega), y _ (by omega), y _ (by omega), ev_tri, iF, mul_comm _ yF, mul_comm _ (yF ^ 2)]; rfl
  refine ⟨R_cg fun j u => ?_, ?_⟩
  · rw [d j u.le, ev_tri, k _ (by omega), k _ (by omega), k _ (by omega), if_neg (show ¬ 3 * n ≤ 3 * j by omega), if_neg (show ¬ 3 * n ≤ 3 * j + 1 by omega), if_neg (show ¬ 3 * n ≤ 3 * j + 2 by omega)]
    split_ifs with z; · simp
    obtain ⟨a0, a1, a2, b0, b1, b2, e1, e2, -⟩ := Plan.three s8 (show j < P.n by omega)
    simp only [Plan.point, Plan.pt, show (3 * j + 1) / 3 = j by omega, show (3 * j + 2) / 3 = j by omega, Nat.mul_div_cancel_left j (by omega : 0 < 3), Nat.mul_add_mod, Nat.mul_mod_right,
      e1, e2, Files.ev_app, ev_tri, List.getD_cons_zero, List.getD_cons_succ, Files.ev_cons, Files.ev_nil, Files.iF_kT, iK1, map_one]
    ring
  simp only [Plan.foldOk, Plan.wrote, Bool.and_eq_true, decide_eq_true_eq] at s8
  obtain ⟨a0, a1, a2, e1⟩ := len3 s8.1.2.1.1
  rw [d n le_rfl, ev_tri, k _ (by omega), k _ (by omega), k _ (by omega), if_pos le_rfl, if_pos (by omega), if_pos (by omega), Nat.sub_self, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rw [e1, ev_tri] at hv
  simp only [e1, List.getD_cons_zero, List.getD_cons_succ, Files.ev_cons, Files.ev_nil, Files.iF_kT, iK1, map_one, one_mul, add_zero, hv, p]
  split_ifs with z
  · rw [z, NodeHiding.ext_zero, TowerProofs.mle_eq, len_R, TowerProofs.ip, R_cg (h := fun b => if 0 / 2 ^ b % 2 = 1 then (1 : FF) else 0) fun _ _ => by simp]
    simp only [eqT_bits _ _ _ (Nat.two_pow_pos n)]; simp
  · rw [ext_mle, show P.n = n by omega]
/-- On a valid input, for all draws: the table satisfies the circuit, the public input is the statement of the object with the header (id, rank, key, root, A), and A is a true accumulator. -/
theorem input_public {app a} {x : Input} (o : okInput g i P app a = true) (c : x.Valid g i app) (D) :
    let y := P.prog S (kr g.k) (registryTable g i) (x.table g i app a) D
    Sat S (circ (kr g.k) (Gm (g.R.C i))) (pub y) (table y) ∧ ∃ A : List K, let hd := words g i ++ x.root.l ++ A; P.acc.map y = A.map iK ∧ g.R.Dec i hd ∧
      List.ofFn (pub y) = (1 :: (xof realC g.X.ka hd 0).1.l ++ [Leaf.n64 i, Leaf.n64 (g.X.lo i), 0]).map iK := by
  intro y
  obtain ⟨v, e⟩ : ∃ v, iK ∘ v = y := TowerProofs.HiddenFolds.iK_sur.comp_left _
  obtain ⟨w, st, -⟩ := file_input S hx t f o c
  obtain ⟨-, -, -, s4, -, s6, -⟩ := Plan.ok_all (okFile_ok f)
  simp only [Plan.shapeOk, Plan.drawsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at s4 s6
  have one : v 168 = 1 := iK_inj ((congrFun e _).trans ((Plan.prog_free s4.1).trans (w.one.trans iK_one.symm)))
  have es : P.st.map v = words g i ++ x.root.l := List.map_injective_iff.mpr iK_inj (by
    rw [List.map_map, e, ← st]; exact List.map_congr_left fun c m => Plan.prog_free (s6.2 c m))
  have p := (file_header S hx t m f h v one (e ▸ (file_sat S _ hx f w).1 D)).2.1
  obtain ⟨a1, a2⟩ := file_accumulator S hx t f h e
  rw [List.map_append, es] at p
  refine ⟨(file_sat S _ hx f w).1 D, P.acc.map v, by rw [List.map_map, e], a2.trans (congrArg (TowerProofs.mle · _) a1.symm), ?_⟩
  rw [← e, ← one]; exact congrArg (fun l => (v 168 :: l).map iK) p
/-- The converse of file_input: a table that satisfies the circuit, with children that pass Check and have the headers that the table holds,
holds a valid input. So the app's statements ask no more than the circuit does. -/
theorem table_input {app a kids} (o : okApp g i app a = true) (v : ℕ → K) (one : v 168 = 1) (s : Sat S (circ (kr g.k) (Gm (g.R.C i))) (pub (iK ∘ v)) (table (iK ∘ v)))
    (k : List.Forall₂ (fun p (o : Object) => o.id ∈ p ∧ o.Checks g) (g.kids i) kids)
    (hd : (kd RecursiveGate.tv g.R g.X i (g.a i) realC v (g.Calls i v)).map (·.m) = kids.map (·.header g)) :
    (Input.read g i a v kids).Valid g i app ∧ (Input.read g i a v kids).root.l = P.root.map v := by
  obtain ⟨r, -, -, ⟨-, ⟨-, -, -, rt, ks, -⟩, -, pt⟩, eh, -⟩ := file_header S hx t m f h v one s
  refine ⟨⟨k, fun y q => ?_, ?_⟩, ?_⟩
  · have w : g.wd i = false := by simp only [okHeader, Bool.and_eq_true, Bool.not_eq_true'] at h; tauto
    simp only [okApp, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o
    obtain ⟨⟨o1, o2⟩, o3⟩ := o y q
    have g2 := r.2.2; rw [w] at g2
    obtain ⟨z, -, p⟩ := check_sat real_graph (fun _ _ => []) one r.2.1 o1 (by
      simp only [tableC, List.mem_toArray, List.forall_mem_cons, List.forall_mem_flatMap, CompiledCircuits.parts_iff, rowsG_iff]; exact ⟨rfl, g2⟩)
    refine ⟨z, p.trans ?_⟩
    rw [o2, List.map_map]
    refine List.map_congr_left fun n u => ?_
    rw [Input.port]; split; swap; · rfl
    have := congrArg (·[n]?) pt
    replace this := congrArg (Option.getD · 0) this
    simp only [List.getElem?_map, (o3 n u).resolve_left (by omega), Option.map_some, ← List.getD_eq_getElem?_getD] at this
    refine Eq.symm ((congrArg (List.getD · n 0) ?_).trans this)
    rw [kd, List.map_map] at hd
    rw [vk, GenericNodeText.ports, List.map_append, List.map_flatMap]
    refine congrArg₂ (· ++ ·) rfl (Eq.symm ?_)
    generalize (txt ..).1.2 = l at ks hd; generalize (nd ..).kids = N at ks
    clear k q; show _ = kids.flatMap _
    induction ks generalizing kids with
    | nil => cases kids; rfl; cases hd
    | cons a _ ih =>
      rcases kids with _ | ⟨o, kids⟩; · cases hd
      obtain ⟨e, hd⟩ := List.cons.inj hd
      obtain ⟨⟨-, ⟨z, z1, z2, z3, z4⟩, -⟩, -⟩ := a
      refine congrArg₂ (· ++ ·) ?_ (ih hd)
      have d := congrArg uD ((congrArg (fun c => (c 0).lo) z1.1).symm.trans z2)
      change (xof realC (uD z.1.1) (RecursiveVerifier.WholeMessageStep.ms z.1) 0).1 = _ at d
      rw [z3.trans e, z4] at d
      replace e : vk _ _ = _ := e
      simp only [List.map_append, q4, Leaf.D.l, List.map, v_gk, e]
      exact congrArg₂ _ (congrArg₂ _ rfl (congrArg Leaf.D.l d.symm)) rfl
  · by_cases e : (Input.read g i a v kids).br = true
    · rw [if_pos e]; exact (rt.resolve_left fun q => of_decide_eq_true e (congrArg _ q)).2.2
    · rw [if_neg e]; have := not_not.mp (mt decide_eq_true e); simp only [Leaf.D.l, List.cons.injEq] at this; exact Leaf.D.ext this.1 this.2.1 this.2.2.1 this.2.2.2.1
  · have s6 := (Plan.ok_all (okFile_ok f)).2.2.2.2.2.1
    simp only [Plan.drawsOk, Bool.and_eq_true, decide_eq_true_eq] at s6
    have := congrArg (fun l => (l.take 10).drop 6) eh
    rw [List.map_append, List.take_left' (by simp [s6.1.2]), ← List.map_drop, vk, hdr, map_R, take_R _ (by unfold Dm.n; omega)] at this
    exact this
end StepInputs
#print axioms StepInputs.file_input
#print axioms StepInputs.file_header
#print axioms StepInputs.input_public
#print axioms StepInputs.table_input
