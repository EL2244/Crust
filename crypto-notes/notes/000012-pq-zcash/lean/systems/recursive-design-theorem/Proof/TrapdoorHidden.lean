import Proof.EndHypothesis
/-! The compiled test metB: given witnesses satisfy End's hypotheses, and show no Pair and no preimage for the simulation trapdoor. -/
set_option linter.deprecated false
namespace ReadStatement
open List
instance : Hashable W := ⟨(·.a)⟩
instance (c u) : Decidable (Trap c u) := by unfold Trap; infer_instance
def injB {α} [DecidableEq α] (h : α → W) (l : List α) : Bool := let p := l.map fun x => (h x, x); let m := Std.HashMap.ofList p; p.all fun x => x.1 ≠ 0 ∧ m[x.1]? = some x.2
theorem injB_ok {α} [DecidableEq α] {h : α → W} {l S} (b : injB h l = true) (s : ∀ x, S x → x ∈ l) : ¬ Pair h S := fun ⟨x, u, v⟩ => by
  simp only [injB, all_eq_true, forall_mem_map, decide_eq_true_eq] at b
  exact v.elim (b x (s x u)).1 fun ⟨y, w, n, e⟩ => n (Option.some.inj ((b x (s x u)).2.symm.trans (e ▸ (b y (s y w)).2)))
variable (pk : W) (c : Cfg) (F : Fl) (A : Adv) (o : Ob)
def Ob.calls : List Call := if o.kind.1 < 66 then (range (capR o.kind)).filterMap fun j => let z := fun i => o.t (256 * j + 166 + i); let q := fun i => W.mk (z i) (z (i + 1)) (z (i + 2)) (z (i + 3))
  if (z 1).toNat.testBit 56 then some ⟨z 0, z 1 &&& 0xff000000ff, q 10, q 2, q 6⟩ else none else []
def Ob.more : List Call := if o.kind.1 < 66 then moreN pk F A o.kind o.t else moreI pk o.kind o.t
def Ob.ins : List (List U) := (Std.HashSet.ofList ((lanesI pk o.kind).map fun g => ofFn (g · o.t))).toList
/-- C, Q: the calls and lanes beside the tables' -/
def shutB (l : List Ob) (C : List Call) (Q : List (List U)) : Bool := let y := (LedgerRules.BackendDecider.par (fun o : Ob => (o.calls, o.more pk F A, o.ins pk)) l.toArray).toList; let T := y.flatMap (·.1)
  injB (Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0) ((T ++ C ++ y.flatMap (·.2.1)).map .inl ++ (Q ++ y.flatMap (·.2.2)).map .inr) && T.all fun u => u.q = num 255 → ¬ Trap c u
instance (N : Claims) : Decidable N.Fits := by unfold Claims.Fits Signed.Fits Plan.Fits; infer_instance
/-- one chain: the run, its roots, the tables below them, the pairs and keys of the trapdoor -/
def met1 (κ : W) (x : List (List Str) × List Ob × Claims) : Bool := (chain pk c κ F x.1).any fun r => all pk κ F x.2.1 (zipWith (· ++ limbs ·.tail) r.1 (x.1.flatMap (·.drop 3))) && below pk κ F A x.2.1 &&
  (parse x.1).any fun ch => x.2.2.Fits && shutB pk c F A x.2.1 (x.2.2.calls c ch ++ r.2.1) r.2.2
def metB (fl : List ByteArray) (ad : ByteArray) (X : List (List (List Str) × List Ob × Claims)) : Bool := let F := dec fl; let κ := keyOf fl
  cutB fl && (adv F ad).any fun A => ldB pk c κ F A && X.all (met1 pk c F A κ)
variable {pk c F A o} {fl : List ByteArray} {ad : ByteArray}
theorem Tied.mem {C u} (h : Tied C u) : u ∈ C := by cases h <;> assumption
attribute [local irreducible] capR dec adv moreN moreI lanesI real kec Ob.k injB
theorem shut {l : List Ob} {L : List Node} {C} {r : Used} (a : A ∈ adv (dec fl) ad) (b : ∀ o ∈ l, Ob.ok (dec fl) o = true) (s : ∀ e ∈ L, (Node.kind e, e.v) ∈ l.map Ob.tab) (h : shutB pk c (dec fl) A l (C ++ r.1) r.2 = true) :
    let V := mkR pk; let T := L.flatMap (V.calls fl); let X := r :: L.map fun e => (V.more fl ad e.kind e.v, V.ins e)
    ¬ (Pair (Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0) (Sum.elim (Tied {u | u ∈ T ++ C ++ X.flatMap (·.1)}) fun l => l ∈ X.flatMap (·.2) ∧ l.length = 21) ∨ ∃ u ∈ T, Trap c u) := by
  intro V T X
  have k : ∀ e ∈ L, ∃ o ∈ l, V.calls fl e ⊆ o.calls ∧ V.more fl ad e.kind e.v ⊆ o.more pk (dec fl) A ∧ V.ins e ⊆ o.ins pk := fun ⟨y, i, v⟩ m => by
    obtain ⟨o, u, e⟩ := mem_map.1 (s _ m); have g := Ob.get (b o u); rw [e] at g; obtain rfl : o.kind = i := congrArg (·.1) e
    refine ⟨o, u, fun q w => ?_, fun q w => ?_, fun q w => by simp only [Ob.ins, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, contains_iff_mem, ← g]; exact w⟩
    · obtain ⟨j, -, w⟩ := mem_filterMap.1 w; obtain ⟨⟨x, z⟩, w⟩ := Option.ite_none_right_eq_some.1 w; simp only [V, mkR, Bool.and_eq_true, decide_eq_true_eq] at x
      have d : ∀ i, (v.drop (256 * j + 166)).getD i 0 = o.t (256 * j + 166 + i) := fun i => by simp [← g]
      simp only [getElem!_eq_getElem?_getD, ← getD_eq_getElem?_getD, show (default : U) = 0 from rfl, w4, d] at z w
      rw [Ob.calls, if_pos x.1]; exact mem_filterMap.2 ⟨j, mem_range.2 x.2, (if_pos z).trans w⟩
    · replace w := mem_of_mem_take w; simpa only [Ob.more, Option.mem_def.1 a, Option.elim, fun_arr, ← g] using w
  simp only [shutB, LedgerRules.BackendDecider.par, Task.spawn, map_toArray, map_map, Function.comp_def, flatMap_map, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at h
  have t : T ⊆ l.flatMap Ob.calls := forall_mem_flatMap.2 fun e m u v => have ⟨o, x, y⟩ := k e m; mem_flatMap.2 ⟨o, x, y.1 v⟩
  refine not_or.2 ⟨injB_ok h.1 ?_, fun ⟨u, m, v⟩ => h.2 u (t m) (congrArg (·.q) v.1) v⟩
  simp only [X, flatMap_cons, flatMap_map]; rintro (u | u) v
  · refine mem_append_left _ (mem_map_of_mem ?_); have := v.mem; simp only [Set.mem_setOf_eq, mem_append] at this ⊢
    obtain (v | v) | v | v := this; exacts [.inl (.inl (t v)), .inl (.inr (.inl v)), .inl (.inr (.inr v)), .inr (have ⟨e, m, v⟩ := mem_flatMap.1 v; have ⟨o, x, y⟩ := k e m; mem_flatMap.2 ⟨o, x, y.2.1 v⟩)]
  · exact mem_append_right _ (mem_map_of_mem (mem_append.2 ((mem_append.1 v.1).imp_right fun v => have ⟨e, m, v⟩ := mem_flatMap.1 v; have ⟨o, x, y⟩ := k e m; mem_flatMap.2 ⟨o, x, y.2.2 v⟩)))
attribute [local irreducible] keyOf chain shutB all below NodeTexts.ok parse Claims.calls in
/-- If metB passes, V accepts each given chain and every proof, fold and inner proof below it; End's hypotheses hold on the given witnesses, and these show no Pair and no trapdoor preimage. -/
theorem met (k : CodeK) (m : InMet pk (mkR pk)) {Z} (h : metB pk c fl ad Z = true) : ∀ x ∈ Z, let V := mkR pk; ∃ r ∈ V.run c fl ad x.1, ∃ ch ∈ parse x.1, let Y := zipWith (· ++ limbs ·.tail) r.1 (x.1.flatMap (·.drop 3)); let l := x.2.1.map Ob.tab
    ((∀ y ∈ Y, Serves V fl l y) ∧ Below V fl ad l) ∧ ∃ L : List Node, (∀ e ∈ L, (e.kind, e.v) ∈ l) ∧ x.2.2.Fits ∧ Ext V fl ad L ∧ Owed V {u | u ∈ r.2.1} fl Y L ∧ let T := L.flatMap (V.calls fl); let X := r.2 :: L.map fun e => (V.more fl ad e.kind e.v, V.ins e)
    ¬ (Pair (Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0) (Sum.elim (Tied {u | u ∈ T ++ x.2.2.calls c ch ++ X.flatMap (·.1)}) fun l => l ∈ X.flatMap (·.2) ∧ l.length = 21) ∨ ∃ u ∈ T, Trap c u) := fun x u => by
  simp only [metB, met1, Bool.and_eq_true, Option.any_eq_true, all_eq_true, decide_eq_true_eq] at h; obtain ⟨f, A, e, d, h⟩ := h; obtain ⟨r, q, ⟨s, b⟩, ch, p, n, t⟩ := h x u
  have a : NodeTexts.ok (dec fl) = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (par_all.1 d _ (.tail _ (.tail _ (.head _))))).1).1
  have b := below_ok k m a e b; have s := all_ok k m a b.1 s
  exact ⟨r, by simp only [mkR, runR, f, e, Option.any_some, d, Bool.and_self, if_true]; exact q, ch, p, ⟨s, b.2⟩, (b.2.ext _).imp fun L z =>
    ⟨z.2.1, n, z.1, fun y v => z.2.2 _ y (mem_filter.2 ⟨v, @decide_eq_true _ (_) (s y v)⟩), shut e b.1 z.2.1 t⟩⟩
end ReadStatement
