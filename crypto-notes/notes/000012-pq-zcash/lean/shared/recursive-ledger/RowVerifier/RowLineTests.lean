import RowVerifier.CellStates
import RowVerifier.RowArithmetic
/-! The tests of the text give Row.Test on the line of row n. -/
set_option maxRecDepth 4000
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle TowerProofs.SlotPrograms List
variable {ρ : Env} {F : Type} [Field F] [CharP F 2] [Fintype F] (e : Emb F) {c : Par} {V : ℕ → ℕ → ℕ → Tm} {ch}
attribute [local irreducible] arith colT PP
theorem test (o : c.ok = true) (y : c.lay = true) (k : c.okV = true) {n} (g : n < c.G) (h : ∀ t ∈ (stm ch c V).zs, t.v ρ = 0) {y0 ys yj} (c0 : Cv ρ (capS c V n) y0) : let q := run 1 (capS c V n) (msgs c V n)
    Forall₂ (fun o y => vl ρ o.1 = ol y.1 ∧ Cv ρ o y) q ys → Forall₂ (fun o y => vl ρ o.1 = ol y.1 ∧ Cv ρ o y) (joint c V (fronts c V)) yj →
    let l := ((msgs c V n).map (pm ρ ·.1)).zip ys ++ ((jmsgs c V).map (pm ρ ·.1)).zip yj; let A := e.row c n (vl ρ (R 8 (V n 0))); let W := fun j : Fin c.s.t => pos c.s.d (fun k => (w (more (q.getLastD default) 0) k).v ρ) j
    l.length = A.N ∧ l[32 + A.F.LR]?.bind (A.C.qch ·.2) = some W ∧ A.Test l (A.C.seed y0) W (cv20 ρ c V n ·) := by
  intro q F1 F2
  have d := (Par.el o).1
  obtain ⟨-, -, y3, y4, -, y6, -⟩ := of_decide_eq_true y
  simp only [stm, forall_mem_append, forall_mem_flatMap] at h
  have hr := h.2 (q, n) (mem_zipIdx_iff_getElem?.2 (by simp [fronts, R, g, q]))
  simp only [row, forall_mem_append, forall_mem_flatMap] at hr
  obtain ⟨⟨⟨g1, ar⟩, cl⟩, -⟩ := hr
  have lm : (msgs c V n).length = 33 + c.s.LR := by simp [msgs, fr_len]
  have ln : (jmsgs c V).length = 19 + c.s.LR := by simp [jmsgs, ax_len]
  have lq : q.length = 33 + c.s.LR := by simp [q, run, lm]
  have lJ : (joint c V (fronts c V)).length = 19 + c.s.LR := by simp [joint, run, ln]
  have c1 := cells F1 g1; have c2 := cells F2 h.1
  have n1 : (((msgs c V n).map (pm ρ ·.1)).zip ys).length = 33 + c.s.LR := by simp [lm, ← F1.length_eq, lq]
  have n2 : (((jmsgs c V).map (pm ρ ·.1)).zip yj).length = 19 + c.s.LR := by simp [ln, ← F2.length_eq, lJ]
  clear h g1 F1 F2; clear_value q
  generalize joint c V (fronts c V) = J, ((msgs c V n).map (pm ρ ·.1)).zip ys = l1, ((jmsgs c V).map (pm ρ ·.1)).zip yj = l2 at *
  have m1 : ∀ (j : ℕ) a, (msgs c V n)[j]? = some a → ∃ b, c.fr[j]? = some b ∧ a.1.length = 2 * b.1 ∧ a.2.2 = b.2 := fun j a u => by
    simp only [msgs, getElem?_map, getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at u; obtain ⟨b, u, rfl⟩ := u; exact ⟨b, u, by simp [R], rfl⟩
  have m2 : ∀ (j : ℕ) a, (jmsgs c V)[j]? = some a → ∃ b, c.ax[j]? = some b ∧ a.1 = (range c.G).flatMap (amsg c V · j) ∧ a.2.2 = b.2 := fun j a u => by
    simp only [jmsgs, getElem?_map, getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at u; obtain ⟨b, u, rfl⟩ := u; exact ⟨b, u, by simp, rfl⟩
  generalize hQ : (((msgs c V n).zip q).map fun x => (es x.1.1, coin x.2)) = Q at *
  generalize hB : (J.zipIdx.map fun x => (es (amsg c V n x.2), coin x.1)) = B at *
  have eJ : J.map coin = B.map (·.2) := by rw [← hB, map_map]; conv_lhs => rw [← zipIdx_map_fst 0 J, map_map]
                                           rfl
  have sQ : Q.map (·.1.length) = c.fr.map (·.1) := by
    rw [← hQ, map_map]; show map ((fun a : Msg => (es a.1).length) ∘ Prod.fst) _ = _
    rw [← map_map, map_fst_zip (by omega), msgs, map_map, ← zipIdx_map_fst 0 c.fr, map_map, zipIdx_map_fst]
    exact map_congr_left fun x _ => by simp [es_len, R]
  have sB : B.map (·.1.length) = c.ax.map (·.1) := ext_getElem (by simp [← hB, lJ, ax_len]) fun i a b => by simp [← hB, es_len, amsg, R, show i < c.ax.length by simpa using b]
  have lQ : Q.length = 33 + c.s.LR := by simp [← hQ, lm, lq]
  intro l A W
  have la : ∀ j, j < 33 + c.s.LR → l[j]? = l1[j]? := fun j b => getElem?_append_left (n1 ▸ b)
  have lb : ∀ j, l[33 + c.s.LR + j]? = l2[j]? := fun j => by rw [getElem?_append_right (by omega), n1, Nat.add_sub_cancel_left]
  have eq : A.q l = Q.map (e.rv ρ) := (congrArg _ (take_left' n1)).trans (ext_getElem? fun j => by
    rw [getElem?_map, getElem?_map]
    cases u : l1[j]? with
    | none => rw [List.getElem?_eq_none_iff] at u; rw [getElem?_eq_none (by omega)]; rfl
    | some x =>
      obtain ⟨a, s, u1, u2, u3, -, u4, -⟩ := c1 j x u; obtain ⟨b, -, u5, -⟩ := m1 j a u1
      rw [← hQ, getElem?_map, (getElem?_zip_eq_some (z := (a, s))).2 ⟨u1, u2⟩]
      exact congrArg some (Prod.ext (funext fun i => by dsimp only; rw [u3]; exact v_es e (by omega) i) (coin_v e u4).1))
  have ea : A.a l = B.map (e.rv ρ) := (congrArg _ (drop_left' n1)).trans (ext_getElem? fun j => by
    rw [getElem?_map, ← hB, getElem?_map, getElem?_map, getElem?_zipIdx]
    cases u : l2[j]? with
    | none => rw [List.getElem?_eq_none_iff] at u; rw [getElem?_eq_none (by omega)]; rfl
    | some x =>
      obtain ⟨a, s, u1, u2, u3, -, u4, -⟩ := c2 j x u; obtain ⟨b, u5, u6, -⟩ := m2 j a u1
      rw [u2, Nat.zero_add]
      exact congrArg some (Prod.ext (funext fun i => by dsimp only; rw [u3, u6]; exact dA_v e y3 g u5 i) (coin_v e u4).1))
  obtain ⟨x0, e0⟩ : ∃ x, l1[0]? = some x := ⟨_, getElem?_eq_getElem (by omega)⟩
  obtain ⟨x1, e1⟩ : ∃ x, l1[32 + c.s.LR]? = some x := ⟨_, getElem?_eq_getElem (by omega)⟩
  obtain ⟨x2, e2⟩ : ∃ x, l2[18 + c.s.LR]? = some x := ⟨_, getElem?_eq_getElem (by omega)⟩
  obtain ⟨a0, s0, p1, p2, -, p3, -, p4⟩ := c1 _ _ e0; obtain ⟨b0, p5, -, p6⟩ := m1 _ _ p1
  obtain ⟨a1, s1, r1, r2, -, r3, -, r4⟩ := c1 _ _ e1; obtain ⟨b1, r5, -, r6⟩ := m1 _ _ r1
  obtain ⟨a2, s2, t1, t2, -, t3, t4, -⟩ := c2 _ _ e2; obtain ⟨b2, t5, -, t6⟩ := m2 _ _ t1
  rw [p6, fr_get p5, if_pos rfl] at p3; rw [r6, fr_get r5, if_neg (by omega), if_pos rfl] at r3
  replace t3 : gr (c.s.x + 2) x2.2 := gr_le (by have := (ax_get t5).1; rw [if_neg (by omega), if_pos rfl] at this; omega) t3
  have h0 : q.headD default = s0 := by rw [headD_eq_head?_getD, head?_eq_getElem?, p2]; rfl
  have h1 : q.getLastD default = s1 := by rw [getLastD_eq_getLast?, getLast?_eq_getElem?, show q.length - 1 = 32 + c.s.LR by omega, r2]; rfl
  have h2 : J.getLastD default = s2 := by rw [getLastD_eq_getLast?, getLast?_eq_getElem?, show J.length - 1 = 18 + c.s.LR by omega, t2]; rfl
  rw [h0, eJ, ← map_take, ← map_drop] at ar cl; rw [h2] at cl
  have l9 : (sqn s0 9).length = 9 := rfl
  have et : e.l ρ ((sqn s0 9).set 6 (C tau6.1, C tau6.2)) = A.F.ta fun i => e.el x0.2 (4 + if i.1 < 6 then i.1 else i.1 + 1) := by
    have s := fun i (l : i < 9) => sqn_v e p4 l (by omega)
    generalize sqn s0 9 = z at l9 s
    match z, l9 with
    | [_, _, _, _, _, _, _, _, _], _ => exact cons_eq_cons.2 ⟨s 0 (by omega), cons_eq_cons.2 ⟨s 1 (by omega), cons_eq_cons.2 ⟨s 2 (by omega), cons_eq_cons.2 ⟨s 3 (by omega), cons_eq_cons.2 ⟨s 4 (by omega), cons_eq_cons.2 ⟨s 5 (by omega),
      cons_eq_cons.2 ⟨rfl, cons_eq_cons.2 ⟨s 7 (by omega), cons_eq_cons.2 ⟨s 8 (by omega), rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have va := e.v_arith ρ ch c A.F (u := R 4 fun i => V n 0 (4 + i)) ⟨rfl, fun i l => by interval_cases i <;> rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩ d.1 k l9 sQ sB rfl rfl ar
  rw [et] at va
  replace ar := va.1; rw [← eq, ← ea] at ar
  refine ⟨by rw [length_append, n1, n2]; show _ = 52 + 2 * c.s.LR; omega, (congrArg (Option.bind · _) ((la _ (show 32 + c.s.LR < _ by omega)).trans e1)).trans ((if_pos r3).trans (congrArg some (funext fun j => plc_eq (h1 ▸ r4) (by omega) j))),
    _, e.el x2.2 0, (congrArg (Option.bind · _) ((la _ (by omega)).trans e0)).trans (if_pos p3), ⟨x2, ?_, if_pos t3⟩, fun j x a b f u => if_pos ?_, ar, fun j => ?_⟩
  · rw [show A.N - 1 = 33 + c.s.LR + (18 + c.s.LR) from (by omega : 52 + 2 * c.s.LR - 1 = _), lb, e2]
  · replace b : j ≠ 32 + c.s.LR := b
    replace f : j + 1 < 52 + 2 * c.s.LR := f
    show gr (_ + if 24 ≤ j ∧ j < 31 ∨ 39 + c.s.LR ≤ j ∧ j < 46 + c.s.LR then 0 else if j = 31 + c.s.LR then 2 else 1) _
    by_cases v : j < 33 + c.s.LR
    · obtain ⟨_, _, u1, -, -, u2, -⟩ := c1 j x ((la j v).symm.trans u); obtain ⟨_, u3, -, u4⟩ := m1 _ _ u1
      exact gr_le (by rw [u4, fr_get u3]; split_ifs <;> omega) u2
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
      obtain ⟨_, _, u1, -, -, u2, -⟩ := c2 j x ((lb j).symm.trans u); obtain ⟨_, u3, -, u4⟩ := m2 _ _ u1
      exact gr_le (by have := (ax_get u3).1; rw [u4]; split_ifs at this ⊢ <;> omega) u2
  · have z := cl (posB c (more (q.getLastD default) 0) j, j) (mem_zipIdx_iff_getElem?.2 (by simp [R, show (j : ℕ) < c.s.t from j.2]))
    have f0 : ((Q.map (e.rv ρ)).getD 0 (0, 0)).1 = fun i => e.v ρ (BlakeRowVerifier.g (Q.headD default).1 i) := by cases Q; simp at lQ; omega; rfl
    have q1 : Q[32 + c.s.LR]? = some (Q.getLastD default) := by rw [getLastD_eq_getLast?, getLast?_eq_getElem?, show Q.length - 1 = 32 + c.s.LR by omega, getElem?_eq_getElem (by omega)]; rfl
    have f1 : ((Q.map (e.rv ρ)).getD (32 + A.F.LR) (0, 0)).1 = fun i => e.v ρ (BlakeRowVerifier.g (Q.getLastD default).1 i) := by rw [getD_eq_getElem?_getD, getElem?_map, show A.F.LR = c.s.LR from rfl, q1]; rfl
    have lY : (Q.getLastD default).1.length ≤ c.s.K0 := by
      have := congrArg getLast? sQ
      rw [getLast?_map, getLast?_eq_getElem?, show Q.length - 1 = 32 + c.s.LR by omega, q1] at this; simp [Par.fr, getLast?_append, getLast?_cons] at this ⊢; omega
    have fs : A.C.seed y0 = fun k : Fin (c.s.r + 1) => (e.v ρ (BlakeRowVerifier.g (sqn (capS c V n) (2 * c.s.r + 2)) (2 * k)), e.v ρ (BlakeRowVerifier.g (sqn (capS c V n) (2 * c.s.r + 2)) (2 * k + 1))) := funext fun k : Fin (c.s.r + 1) => by
      have : (k : ℕ) < c.s.r + 1 := k.2
      rw [sqn_v e c0 (by omega) (by omega), sqn_v e c0 (by omega) (by omega)]; rfl
    rw [eq, f0, f1, fs, (coin_v e t4).2]
    exact Jn_congr e (cv_get y6) va.2 (e.col_jn ρ ch o (j := j) (fun i l => e.posB_v ρ (by omega) _ j l) _ _ _ _ _ _ _ _ _ (R 4 (V n 0)) _ lY rfl (by simp [col, R]) (fun i l => by interval_cases i <;> rfl) [] z)
#print axioms test
end CompiledCircuits.BlakeRowVerifier
