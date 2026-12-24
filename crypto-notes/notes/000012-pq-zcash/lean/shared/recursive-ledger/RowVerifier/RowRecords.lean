import RowVerifier.DerivationRecord
import RecursiveNode.ReGlueStep
/-! The rows of re give the records that re_app2 asks for. -/
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness Leaf CompiledCircuits.FrameRows List
/-- words o.. of the head of row g -/
def hw (V : Nat → Nat → Nat → Tm) (ρ : Env) (g o : Nat) : Dg := ⟨(V g 0 o).v ρ, (V g 0 (o + 1)).v ρ, (V g 0 (o + 2)).v ρ, (V g 0 (o + 3)).v ρ⟩
theorem ports (V ρ) : ∀ l : List Nat, CompiledCircuits.grp ((l.flatMap fun n => R 8 (V n 0)).map (·.v ρ)) = l.flatMap fun n => [hw V ρ n 0, hw V ρ n 4]
  | [] => rfl
  | n :: l => congrArg (hw V ρ n 0 :: hw V ρ n 4 :: ·) (ports V ρ l)
theorem two4 {α} {a b d e p q : Nat → α} : ∀ {l n : List Nat}, (l.flatMap fun i => [a i, b i, d i, e i]) = n.flatMap (fun g => [p g, q g]) → ∀ i ∈ l, (∃ g ∈ n, a i = p g ∧ b i = q g) ∧ ∃ g ∈ n, d i = p g ∧ e i = q g
  | [], _, _ => nofun
  | _ :: _, [], h => nomatch h
  | _ :: _, [_], h => by simp at h
  | _ :: _, g :: g' :: _, h => by
    simp only [flatMap_cons, cons_append, nil_append, cons.injEq] at h
    exact forall_mem_cons.2 ⟨⟨⟨g, by simp, h.1, h.2.1⟩, g', by simp, h.2.2.1, h.2.2.2.1⟩, fun i m => (two4 h.2.2.2.2 i m).imp (fun ⟨y, k, z⟩ => ⟨y, by simp [k], z⟩) fun ⟨y, k, z⟩ => ⟨y, by simp [k], z⟩⟩
variable {Lg : Calls} {x : Ob} (s : x.Sat Lg) {c q ch vx p L} (k : BlakeRowVerifier.check c x.1.b x.1.cap q ch vx p L = true)
include s k
/-- ROWS => TEXT, for any compression that agrees with the logged calls -/
theorem rows_text {f : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → f t lf k p q = (lo, hi)) : let ρ := L.env x.2 f fun _ _ => []
    (∀ z ∈ (stm ch c (vars vx)).zs, z.v ρ = 0) ∧ CompiledCircuits.grp (q.map x.2) = (range c.G).flatMap fun n => [hw (vars vx) ρ n 0, hw (vars vx) ρ n 4] := by
  simp only [BlakeRowVerifier.check, Bool.and_eq_true, beq_iff_eq] at k
  have h := k.1 ▸ check_sat hL (fun _ _ => []) s.1 s.2.1 k.2 (tableC_holds s.2.2)
  exact ⟨h.1, h.2.2 ▸ ports _ _ _⟩
/-- re_app2 with R = At, for any list of objects that holds x -/
theorem re_rows {I : Inst} {P Hs sg lk rr d alg m} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {ns} (fr : Frm x ns) {p' L' D O} (o : x ∈ O)
    (e : (reR m).checkC I.cv x.1.b x.1.cap (x.1.F.take 4 ++ q) p' L' = true) : let v := wit L' decW x.2
    (∀ i ∈ osE m, ∀ n ∈ [1, 2], (1070, [v.w i, ccA (val I.o) v i, v.w (i + 1), (val I.o).n n]) ∈ D) →
    (∀ i ∈ osE m, (∀ u ∈ [v.w (i + 2), v.w (i + 3)], RecOf I.o D (At c.G x.1.b x.1.cap q O) (v.w i) u) → rr (v.w i) (I.o.H 1071 [v.w (i + 2), v.w (i + 3)])) → App2 I P Hs sg lk rr d alg x [.a (raW I.o v (osE m))] := fun a => by
  have h := re_app2 (P := P) (Hs := Hs) (sg := sg) (lk := lk) (rr := rr) (d := d) (alg := alg) (D := D) (R := At c.G x.1.b x.1.cap q O) hL s fr e
  have r := rows_text s k hL
  refine h.2 fun i n => ?_
  obtain ⟨⟨g, y, z⟩, g', y', z'⟩ := two4 (n := range c.G) (p := fun n => decW (hw (vars vx) (L.env x.2 realC fun _ _ => []) n 0)) (q := fun n => decW (hw (vars vx) (L.env x.2 realC fun _ _ => []) n 4)) (h.1.symm.trans (by rw [r.2, map_flatMap]; rfl)) i n
  simp only [BlakeRowVerifier.check, Bool.and_eq_true, beq_iff_eq] at k
  have t := (k.1 ▸ check_sat hL (fun _ _ => []) s.1 s.2.1 k.2 (tableC_holds s.2.2)).2.2
  have u : ∀ g < c.G, ((q.map x.2).drop (8 * g)).take 8 = (R 8 (vars vx g 0)).map (·.v (L.env x.2 realC fun _ _ => [])) := fun g y => by
    rw [← t, stm, map_flatMap]; exact blk8 _ (fun _ => rfl) _ g g (getElem?_range y)
  exact ⟨⟨x, o, rfl, rfl, g, mem_range.1 y, by rw [u _ (mem_range.1 y)]; exact z⟩, ⟨x, o, rfl, rfl, g', mem_range.1 y', by rw [u _ (mem_range.1 y')]; exact z'⟩, a i n⟩
#print axioms re_rows
end CompiledCircuits.BlakeRowVerifier
