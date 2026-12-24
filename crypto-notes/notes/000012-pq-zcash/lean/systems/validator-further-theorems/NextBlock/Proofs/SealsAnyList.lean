import NextBlock.Code.SealItems
import NextBlock.Proofs.ListCalls
import NextBlock.Proofs.FrameCloses
/-! Given BackEnds, the explicit closer seals any list of up to 512 laid items. -/
set_option linter.deprecated false
namespace ByteValidator
open SealFront SealLevels
theorem Pg.Ends.mono {α : Type} {Φ Ψ : α → Log → Prop} : ∀ {t : Pg 0 α} {n g}, t.Ends Φ n g → (∀ x h, g.Le h → Φ x h → Ψ x h) → t.Ends Ψ n g
  | .out x, _, g, u, k => k x g (.refl g) u
  | .ask .., _, _, u, k => ⟨u.1, fun a h x y => mono (u.2 a h x y) fun z i v => k z i (x.trans v)⟩
theorem DeadP.mono {g h : Log} (l : g.Le h) : DeadP g → DeadP h := DeadG.mono _ _ fun p y e =>
  have := Option.ite_none_right_eq_some.1 e; (if_pos this.1).trans (l p y this.2)
theorem Tm.ends {Φ} : ∀ (t : Tm) {e n} g, (∀ y h, g.Le h → t.eval h = some y → y.length = 32 → (e y).Ends Φ n h) → (t.k e).Ends Φ (n + t.sz) g
  | raw _, _, _, g, u => u _ g (.refl g) rfl (fit_len _ _)
  | call k t j i a b c, _, n, g, u => (a.ends (n := n + 1 + c.sz + b.sz) g fun x _ l1 e1 _ => b.ends _ fun y _ l2 e2 _ => c.ends _ fun z _ l3 e3 _ => e_dig fun s h l4 e4 =>
      u s h (l1.trans (l2.trans (l3.trans l4))) (by
        rw [eval, (Sq.tm a).mono (l2.trans (l3.trans l4)) e1, (Sq.tm b).mono (l3.trans l4) e2, (Sq.tm c).mono l4 e3]; exact e4) (dig_len e4)).le (by rw [sz]; omega)
/-- The back part of the closer ends. -/
def BackEnds : Prop := ∀ s fr p In sid g, s ≤ 2 ^ 21 → (∀ j, s ≤ j → In j = padIn) → FrontF s fr p In → List.length sid = 32 → (back s fr).Rn 1600 →
  (closeP sid (back s fr) (PP.backP s fr p In)).Ends (fun z h => DeadP h ∨ ∃ r, z.length ≤ 2 ^ 20 ∧ (back s fr).verify h sid z = some r ∧ r.1.trees.length ≤ r.2.1.length) (2 ^ 44) g
attribute [local irreducible] SealLevels.back Tm.sid Tables.census Tables.ok SealFront.Prog.wf LaidAs closeP PP.backP frontP Pg.Ends sortL Files.groups sites entry layAll inAt Files.words front Tm.k Tm.sz XP.verify Files.ver
theorem shut_ends (be : BackEnds) {f0 : Files Lib} {its : Array Item} {lay} {ix : List ℕ} {ts : List (List Str)} (c : f0.coversBoth) (y : f0.aty.length = 32) (n : ix.length ≤ 512)
    (t : ts.length ≤ 8 ∧ ∀ r ∈ ts, r.flatten.length < 2 ^ 32) (h : ∀ j ∈ ix, its[j]!.st.recs ∈ ts ∧ its[j]!.Ok (f0.nco its[j]!.st.step) ∧ LaidAs f0 its[j]! (lay its[j]!)) (g) :
    (shutP f0 its lay ix).Ends (fun s h => DeadP h ∨ s.length ≤ 2 ^ 20 ∧ ∃ z, ∀ k, h.Le k → sealV theM f0 k its (ix, s) = .ok z) (2 ^ 45) g := by
  have h1 : ∀ i ∈ ix.map (its[·]!), i.st.recs ∈ ts ∧ i.Ok (f0.nco i.st.step) ∧ LaidAs f0 i (lay i) := List.forall_mem_map.2 h
  have lo : ListOk f0.nco _ := sort_ok (fun i m => ⟨(h1 i m).2.1, (h1 i m).1⟩) (by rw [List.length_map]; omega) t
  have h2 := fun i m => (h1 i ((sortL_perm _).subset m)).2.2
  obtain ⟨e1, e2, e3, e4⟩ := ver_lay c (by rw [(sortL_perm _).length_eq, List.length_map]; exact n) h2
  have k := (Tm.sid_any (fd := f0.fd) (e := entry (sites (f0.groups (sortL (ix.map (its[·]!)))))) lo y fun i m => by
    have x := h2 i m
    unfold LaidAs at x
    replace x := x.1.2.1.1
    simp only [Files.fixed, Bool.and_eq_true, decide_eq_true_eq] at x
    have := (Tables.ok_of _ x.1.1.1.1.1).n
    show (f0.on i.st.step).tb.nco ≤ _
    unfold Tables.nco Tables.n6; omega).2
  rw [shutP]
  refine (Tm.ends _ g fun sid _ _ s1 s2 => (be _ _ _ _ sid _ e2 e3 e4 s2 (e1 ▸ rn_ver _ _)).mono fun sl j l => .imp_right fun ⟨r, v1, v2, v3⟩ =>
    ⟨v1, ({r.1 with roots := r.2.1}, r.2.2), fun k u => ?_⟩).le ((Nat.add_le_add_left k _).trans (by norm_num))
  have v : sealV theM f0 j its (ix, sl) = .ok ({r.1 with roots := r.2.1}, r.2.2) := by
    simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok]
    exact ⟨(), lo, sid, (Sq.tm _).mono l s1, r, (congrArg (XP.verify j sid · sl) e1).trans v2, (), v3, rfl⟩
  have w : (sealV theM _ k _ _).toOption = _ := (Sq.seal' theM _ _ _).1.mono u (congrArg Except.toOption v)
  revert w; cases sealV theM _ k _ _ <;> rintro ⟨⟩; rfl
end ByteValidator
#print axioms ByteValidator.shut_ends
