import TowerProofs.RegisterPrograms
/-! The symbolic and the native instance of a register program are one program (naturality in the value type). -/
set_option linter.unusedSectionVars false
namespace TowerProofs.Rows
open TowerField RowChecker
variable {V W : Type} [Lin V] [Lin W] (f : V → W)
inductive Sim : PG V → PG W → Prop
  | ret (a) : Sim (.ret a) (.ret (a.map f))
  | op (i k k') : (∀ o, Sim (k o) (k' (o.map f))) → Sim (.op i k) (.op (i.map f) k')
variable {f}
theorem Sim.op' {i j k k'} (e : i.map f = j) (h : ∀ o, Sim f (k o) (k' (o.map f))) : Sim f (.op i k) (.op j k') := e ▸ .op i k k' h
variable (hf : ∀ ts c, f (linc ts c) = linc (ts.map fun t => (t.1, f t.2)) c) (cls : Nat → List K)
include hf
theorem m_cst (a) : f (cst a) = cst a := hf [] _
theorem m_kx (k i) : (kx cls k i).map f = kx cls (k.map f) i := by simp [kx, List.map_zipWith, hf, List.zipWith_map_left]
theorem m_pad (l) : (pad l).map (Option.map f) = pad (l.map (Option.map f)) := by simp only [pad, List.map_take, List.map_append, List.map_replicate, Option.map_some, m_cst hf]
theorem m_idx (v j b) : f (idx v j b) = idx v j (b.map f) := by simp [idx, hf, List.zipIdx_map, Function.comp_def]
omit hf [Lin V] [Lin W] in
theorem m_some (l : List V) : (l.map some).map (Option.map f) = (l.map f).map some := by simp
theorem chain_sim (n t) {k k'} (h : ∀ x y z, Sim f (k x y z) (k' (x.map f) (y.map f) (z.map f))) : ∀ b i l acc last cv,
    Sim f (chain n t b i l acc last cv k) (chain n t b i (l.map (Option.map f)) (acc.map f) (last.map f) (cv.map f) k')
  | 0, _, _, _, _, _ => h ..
  | b + 1, i, l, acc, _, cv => .op' (by rw [Ins.map, m_pad hf, List.map_take]) fun o => by
    simpa only [List.map_append, List.map_take, List.map_drop] using chain_sim n t h b (i + 1) (l.drop 8) (acc ++ o.take 8) (cv.take 4 ++ o.take 8) (o.drop 8)
omit hf in
theorem squeeze_sim (last lf) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ b j acc, Sim f (squeeze last lf b j acc k) (squeeze (last.map f) lf b j (acc.map f) k')
  | 0, _, _ => h _
  | b + 1, j, acc => .op' (by simp only [Ins.map, m_some, List.map_take, List.map_drop]) fun o => by
    simpa only [List.map_append, List.map_drop] using squeeze_sim last lf h b (j + 1) (acc ++ o.drop 8)
theorem climb_sim (mk) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ bs j cur, Sim f (climb cls mk bs j cur k) (climb cls (mk.map f) (bs.map f) j (cur.map f) k')
  | [], _, _ => h _
  | b :: bs, j, cur => .op' (by rw [Ins.map, m_kx hf]) fun o => by simpa only [List.map_take] using climb_sim mk h bs (j + 1) (o.take 4)
omit hf in
theorem parents_sim (key) : ∀ n cv r {k k'}, (∀ x, Sim f (k x) (k' (x.map f))) → Sim f (parents key n cv r k) (parents (key.map f) n (cv.map (List.map f)) r k')
  | 0, cv, _, _, _, h => by cases cv <;> exact h _
  | n + 1, cv, r, k, k', h => by
    simp only [parents, List.length_map]; split
    · exact parents_sim key n cv r h
    · rw [← List.map_take, ← List.map_drop]
      exact parents_sim key n _ _ fun a => parents_sim key n _ _ fun b => .op' (by simp only [Ins.map, m_some, List.map_append]) fun o => by
        simpa only [List.map_take, List.map_drop] using h ((o.drop 8).take 4)
theorem opens_sim (mk v) {k k'} (h : ∀ x y, Sim f (k x y) (k' (x.map f) (y.map (List.map f)))) : ∀ r j bits ch acc cvs,
    Sim f (opens cls mk v r j bits ch acc cvs k) (opens cls (mk.map f) v r j (bits.map f) (ch.map f) (acc.map f) (cvs.map (List.map f)) k')
  | 0, _, _, _, _, _ => h ..
  | r + 1, j, bits, ch, acc, cvs => by
    have e : List.replicate v.w none ++ [some (idx v j ((bits.map f).take v.d))] = (List.replicate v.w none ++ [some (idx v j (bits.take v.d))]).map (Option.map f) := by
      simp [m_idx hf, List.map_take]
    rw [opens, opens, e, ← m_kx hf, ← List.map_take]
    refine chain_sim hf _ _ (fun w _ cur => List.map_take ▸ climb_sim hf cls mk (fun cur => .op' ?_ fun o => ?_) _ _ (cur.take 4)) _ _ _ [] [] _
    · simp only [Ins.map, List.getD_eq_getElem?_getD, List.getElem?_map, ← m_cst hf, Option.getD_map]
    · split
      · simpa only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, m_kx hf] using opens_sim mk v h r (j + 1) (bits.drop v.d) (kx cls mk 31) (acc ++ w.take v.w) (cvs ++ [o.take 4])
      · simpa only [List.map_append, List.map_take, List.map_drop] using opens_sim mk v h r (j + 1) (bits.drop v.d) (o.take 4) (acc ++ w.take v.w) cvs
theorem eqs_sim {k k'} (h : Sim f k k') : ∀ a b, Sim f (eqs a b k) (eqs (a.map f) (b.map f) k')
  | [], _ => h
  | _ :: _, [] => h
  | _ :: a, _ :: b => .op' (by simp [Ins.map, hf]) fun _ => eqs_sim h a b
theorem kh_sim (key n) {k k'} (h : ∀ x y, Sim f (k x y) (k' (x.map f) (y.map f))) : ∀ c i l acc cvs,
    Sim f (kh key n c i l acc cvs k) (kh (key.map f) n c i (l.map (Option.map f)) (acc.map f) (cvs.map (List.map f)) k')
  | 0, _, _, _, _ => parents_sim _ _ _ _ (h _)
  | c + 1, i, l, acc, cvs => by
    rw [kh, kh, List.length_map, ← List.map_take]
    exact chain_sim hf _ _ (fun w _ cv => by simpa only [List.map_append, List.map_drop, List.map_take, List.map_cons, List.map_nil] using kh_sim key n h c (i + 1) (l.drop 128) (acc ++ w) (cvs ++ [cv.take 4])) _ _ _ [] [] _
def Tr.map (f : V → W) (s : Tr V) : Tr W := ⟨s.tk.map f, s.key.map f, s.st.map f, s.n, s.roots.map (List.map f)⟩
omit hf [Lin V] [Lin W] in
theorem Ins.map_map {U} (g : U → V) (i : Ins U) : (i.map g).map f = i.map fun x => f (g x) := by
  cases i <;> simp [Ins.map, Function.comp_def, Prod.map]
theorem interp_sim (hiCoin out) : ∀ p (e : Array V) s, Sim f (interp cls hiCoin out p e s) (interp cls hiCoin out p (e.map f) (s.map f)) := by
  have g : ∀ (e : Array V) r, (e.map f).getD r (cst 0) = f (e.getD r (cst 0)) := fun e r => by simp [Array.getD_eq_getD_getElem?, ← m_cst hf]
  have ap : ∀ (e : Array V) (o : List V), (e ++ o).map f = e.map f ++ o.map f := fun e o => by apply Array.ext'; simp
  have c : ∀ l : List K, l.map cst = (l.map cst).map f := fun l => by simp [m_cst hf]
  intro p; induction p with
  | nil => intro e s; simpa only [interp, g, List.map_map, Function.comp_def] using Sim.ret (f := f) (out.map (e.getD · (cst 0)))
  | cons i p ih =>
    intro e s
    have r : ∀ l : List Nat, (l.map fun r => (e.map f).getD r (cst 0)) = (l.map (e.getD · (cst 0))).map f := fun l => by simp only [g, List.map_map, Function.comp_def]
    have q : ∀ l : List Nat, (l.map fun r => some ((e.map f).getD r (cst 0))) = (l.map fun r => some (e.getD r (cst 0))).map (Option.map f) := fun l => by simp only [g, List.map_map, Function.comp_def, Option.map_some]
    cases i <;> rw [interp, interp]
    · exact .op' (by simp only [Ins.map_map, g]) fun o => ap e o ▸ ih _ s
    · next ts c => simpa only [Array.map_push, hf, g, List.map_map, Function.comp_def] using ih (e.push (linc (ts.map fun t => (t.1, e.getD t.2 (cst 0))) c)) s
    · exact .op' (by rw [Array.size_map]; split; rfl; simp only [Ins.map, List.map_nil, m_cst hf]) fun o => ap e o ▸ ih _ s
    · next st =>
      refine .op' (by rw [Ins.map, m_pad hf, ← q, ← c]) fun o => ?_
      simpa only [Tr.map, List.map_take, List.map_drop, List.map_nil, r] using ih e ⟨(o.drop 8).take 4, o.drop 12, st.map (e.getD · (cst 0)), 0, []⟩
    · next xs n root nb =>
      simp only [Tr.map]
      rw [show List.replicate n (none : Option W) = (List.replicate n none).map (Option.map f) by simp, r, ← List.map_append, ← m_some, ← List.map_append, ← m_kx hf]
      refine chain_sim hf _ _ (fun w last o => ?_) _ _ _ [] [] _
      rw [← List.map_drop (l := o), ← List.map_take (l := o), ← apply_ite (List.map f)]
      refine squeeze_sim _ _ (fun c => ?_) _ _ _
      simpa only [Tr.map, ap, apply_ite (List.map f), apply_ite (List.map (List.map f)), List.map_take, List.map_drop, List.map_append, List.map_cons, List.map_nil] using
        ih (e ++ (if root then ((w.drop (4 + xs.length)).take n).drop 4 else (w.drop (4 + xs.length)).take n) ++ c) ⟨s.tk, s.key, o.take 4, s.n + 1, if root then s.roots ++ [((w.drop (4 + xs.length)).take n).take 4] else s.roots⟩
    · next v bits =>
      have : (s.map f).roots.getD v.l [cst 0, cst 0, cst 0, cst 0] = (s.roots.getD v.l [cst 0, cst 0, cst 0, cst 0]).map f := by
        simp only [Tr.map, List.getD_eq_getElem?_getD, List.getElem?_map]; cases s.roots[v.l]? <;> simp [m_cst hf]
      rw [this, r, show (s.map f).tk = s.tk.map f from rfl, ← m_kx hf]
      exact opens_sim hf cls _ _ (fun w cvs => parents_sim _ _ _ _ fun r => eqs_sim hf (ap e w ▸ ih _ s) _ _) _ _ _ _ [] []
    · next key ins =>
      rw [c, show ins.map (Option.map fun r => (e.map f).getD r (cst 0)) = (ins.map (Option.map (e.getD · (cst 0)))).map (Option.map f) by simp only [g, List.map_map, Function.comp_def, Option.map_map]]
      exact kh_sim hf _ _ (fun w d => by simpa only [ap, List.map_take] using ih (e ++ w.take ins.length ++ d) s) _ _ _ [] []
theorem start_sim (p) : Sim f (start cls p) (start cls p) := by simpa only [Array.map_empty, start, Tr.map, List.map_nil] using interp_sim hf cls p.1 p.2.2 p.2.1 #[] ⟨[], [], [], 0, []⟩
end TowerProofs.Rows
