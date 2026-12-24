import Authority.AuthorityProofs.JoinInterface
import Authority.AuthorityProofs.SpendSupply
import Authority.AuthorityProofs.Move
import Authority.AuthorityProofs.ApprovalPlaces
import Authority.AuthorityProofs.RowsRelation
/-! PartsGlue for theW (glue). -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open _root_.ByteValidator.Core
theorem ApI.Shows.mono {T hm} {I : ApI T hm} {S S' : Str → Prop} (h : ∀ s, S s → S' s) {as m g ac pc} : I.Shows S as m g ac pc → I.Shows S' as m g ac pc :=
  have u : ∀ {i os s}, AUnder S as i os s → AUnder S' as i os s := Path.mono fun _ _ z => ⟨h _ z.1, z.2⟩
  .imp fun _ x => ⟨⟨u x.1.1, u x.1.2.1, u x.1.2.2.1, u x.1.2.2.2.1, fun q l => u (x.1.2.2.2.2 q l)⟩, x.2⟩
theorem IsItem.wf {X : Type} {c} {fl : Files X} {g o j i} (h : IsItem c fl g o j i) (l : fl.aty.length = 32) (p : o.xs[j]!.g < o.xs[j]!.R) :
    i.pair ∧ CallFormat.Wf fl.aty o.xs[j]! := by
  have e : i.pair := by rw [Item.pair, h.st]; exact decide_eq_true p
  obtain ⟨⟨a, b, -⟩, -, -, d, -⟩ := h.ok.1
  rw [if_pos e] at d
  rw [h.st] at a b d
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Stmt.cut] at a b d
  exact ⟨e, l, b.2.1, d, by omega⟩
theorem partsGlue_of {M : Mods Lib} {hm dev c fl r} (mk : M.keep = fun fl => fl.tb.keep) (rw2 : RowsRelCensus) (k : fl.tb.Ok) (I : ApI fl.x.ap (hm fl))
    (pl : ∀ s, (apPlaces s).length = 37 ∧ ∀ p ∈ apPlaces s, p < 1024) (la : fl.aty.length = 32) (c1 : fl.tb.census) (c2 : fl.tb.censusFacts (hm fl)) (nO : fl.tb.nO ≤ 160)
    (pr : Proves M fl (ShowsOct k I)) : Nonempty (PartsGlue (mkW M hm dev) c fl r) := by
  have kp : Tables.KeepOk k (M.keep fl) := mk ▸ Tables.keepOk k
  let L := (leafI (c := c) k rows c1 nO kp).leaf
  let L' : Leaf (mkW M hm dev).1 c fl := ⟨L.1, L.2, L.3, L.4, L.5, L.6, L.7, L.8, L.9⟩
  let so := fun a b d e f => (stmtOf c fl.net a b d e f).bare
  obtain ⟨J, i0, i1, i2, i3⟩ := fine pr
  have key : ∀ g bs R, (mkW M hm dev).run c fl r g bs = some R → ∃ ch ys tx, ∃ os : List Oc,
      (parse c bs = some ch ∧ c.Ok ∧ Valid c ch ys ∧ txs c bs = some tx ∧ Signs c ys tx) ∧
      R.octets = os.map L'.pub ∧ (∀ o ∈ os, L'.Der so g o) ∧ (∀ y ∈ ys, ∀ x ∈ y.st, ∃ o ∈ os, x ∈ o.xs) ∧
      ∀ n g0, J n g0 → (∀ p, (g0 p).map (· 0) = (g p).map (· 0)) → (∀ p, ¬ p[0]! < 32 → g0 p = g p) → ∀ o ∈ os, ∀ j < o.xs.length,
        let S := Spelled 3 fun a => ∃ z ∈ R.seals, z.Read (mkW M hm dev).1 g a; let x := o.xs[j]!
        ∃ b : Body, ((L'.pub o).Sp S j b ∧ L'.chk ⟨o.bare, j, b.c1, b.rt⟩ (b.ms 6) o.six ∧
          (∀ p ∈ L'.places (o.an 6), L'.keep (L'.ctx o.bare o.six) (b.m 1) (b.m 6) p (b.col p)) ∧ Tie S x (L'.ports b.c1)) ∧
          (x.g < x.R → ∃ a, CallFormat.Wf fl.aty x ∧ apx g fl.aty x = some a ∧ a.pub ∈ (mkW M hm dev).apps c fl g bs ∧ I.Shows S x.as x.m x.g a.ac (pcOf b.c1 b.rt)) := by
    intro g bs R e
    obtain ⟨-, ch, ys, tx, b1, b2, b3, ⟨os, a1, a2, a3, a4⟩, -, ap⟩ := runW e
    refine ⟨ch, ys, tx, os, ⟨b1.1, b1.2.1, b1.2.2, b2⟩, a1, fun o m => (a2 o m).imp_right (.imp_left fun h x w => ?_), a3, fun n g0 i u v o m j w => ?_⟩
    · obtain ⟨y, u, w⟩ := h x w
      obtain ⟨p, q, d1, d2, d3, d4⟩ := b3 y u x w
      exact ⟨p, q, d1, d2, d3, (congrArg Stmt.bare d4 :)⟩
    obtain ⟨z, z1, t, it, f⟩ := a4 o m j w
    obtain ⟨S, ⟨b, ⟨q1, q2, q3, q4⟩, q5⟩, s⟩ := f _ ((i3 n g0 i).move u v)
    replace s : ∀ x, S x → Spelled 3 (fun a => ∃ z ∈ R.seals, z.Read (mkW M hm dev).1 g a) x := fun x y a d => ⟨z, z1, s x y a d⟩
    obtain ⟨f, p1, p2, p3⟩ := it.ok
    refine ⟨b, ⟨p3 ▸ q1.move s it.co.2.symm it.dg, ?_, fun p w => ?_, ?_⟩, fun p => ?_⟩
    · have n : o.bare[j]!.norm = t.st.norm := by rw [it.st]; simp [Oc.bare, w]; rfl
      show (_ ∧ _) ∧ Tables.Chk k o.bare[j]!.norm (fl.tb.co6 o.six) _ _ _
      dsimp only
      rw [n, ← it.co.1]
      refine ⟨⟨⟨f.1.1, ?_, f.1.2.2⟩, p1, p2⟩, q2⟩
      have := f.1.2.1
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
      simp only [Stmt.norm, List.map_cons, List.map_nil, this, zero_len]
    · show M.keep fl (fl.tb.co6 o.six) _ _ _ _ = true
      rw [mk, ← it.co.1]; exact q3 p (it.co.2 ▸ w)
    · rw [it.st] at q4
      exact ⟨fun j w => (q4.1 j w).imp_left (s _), fun t j w => (q4.2 t j w).imp_left (s _), q4.3.imp_left (s _), q4.4.imp_left (s _)⟩
    · obtain ⟨e, wf⟩ := it.wf la p
      obtain ⟨a, x, y⟩ := it.ac e
      obtain ⟨d, d1, d2⟩ := (a2 o m).2.1 _ (getElem!_pos o.xs j w ▸ List.getElem_mem w)
      have := (q5 e).mono s
      rw [it.st, ← y] at this
      exact ⟨a, wf, x, List.mem_map_of_mem ((ap a).2 ⟨d, d1, _, d2, p, x⟩), this⟩
  refine ⟨⟨⟨L', so, J, i0, i1, i2, fun g bs R e => ?_⟩, fl.aty, _, I, fun h f => ?_,
    fun s => ⟨(pl s).1, fun p => ⟨List.mem_mergeSort.symm, (pl s).2 p⟩⟩, fun g bs e o m => ?_, key⟩⟩
  · obtain ⟨ch, ys, _, os, a, b, d, e, f⟩ := key g bs R e
    exact ⟨ch, ys, os, ⟨a.1, a.2.1, a.2.2.1⟩, b, d, e, fun n i o m j w => (f n g i (fun _ => rfl) (fun _ _ => rfl) o m j w).imp fun _ => And.left⟩
  · by_cases u : h.xs[h.j]!.norm.Fits ∧ h.xs[h.j]!.norm.pid = c.pid ∧ h.xs[h.j]!.norm.K = fl.tb.K
    · refine (knowKeep k rw2 c1 nO kp _ h.c1 h.rt f u.1 u.2.1 u.2.2).mono fun ms as x T a b d Kn e => (x T a b d.2 Kn e _ c2).imp fun w => .imp fun s r => ?_
      exact ⟨⟨r.1.1, r.1.2, r.1.3, r.1.4, r.1.5, r.1.6, r.1.7, r.1.8⟩, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10, r.11⟩
    · exact safe_true (fun _ _ _ _ _ d => absurd d.1 u) _ _ _
  · obtain ⟨R, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨-, _, _, _, -, -, -, ⟨os, -, -, a3, a4⟩, -, ap⟩ := runW e
    obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨y, u, x, v, p, q⟩ := (ap a).1 m'
    obtain ⟨o, w, t⟩ := a3 y u x v
    obtain ⟨j, l, rfl⟩ := List.getElem_of_mem t
    obtain ⟨_, -, _, it, -⟩ := a4 o w j l
    rw [← getElem!_pos o.xs j l] at p q
    exact ⟨_, a, (it.wf la p).2, q, rfl⟩
attribute [local irreducible] Tables.keep in
theorem Fit.parts (ap : ApV) {c fl r} (f : Fit fl) : Nonempty (PartsGlue theW c fl r) := by
  obtain ⟨⟨a, -, b⟩, ⟨c1, c2, n⟩, k, p⟩ := f
  obtain ⟨I⟩ := ap _ _ b
  exact partsGlue_of (M := theN) (hm := (·.x.ap.hm)) (dev := (·.x.ap.dev)) rfl rowsWhole k I (fun s => (ApprovalWords.places_ok s).imp_right And.right) a c1 c2 n (p I)
theorem okW_of {X : Type} {M : Mods X} {hm dev c fl r g bs} (e : (mkW M hm dev).run c fl r g bs ≠ none) : M.ok c fl r :=
  (Option.ne_none_iff_exists'.1 e).elim fun _ y => (runW y).1
theorem okW {c fl r g bs} (e : theW.run c fl r g bs ≠ none) : theN.ok c fl r := by unfold theW at e; exact okW_of e
theorem partsGlue (ap : ApV) (c fl) : Pr (fun r => (∃ g bs, theW.run c fl r g bs ≠ none) ∧ IsEmpty (PartsGlue theW c fl r)) ≤ 1 / 2 ^ 120 :=
  le_trans (Pr_le fun _ ⟨⟨_, _, e⟩, x⟩ => ⟨okW e, fun f => (f.1.parts ap).elim x.false⟩) (fit c fl)
end ByteValidator
#print axioms ByteValidator.partsGlue
