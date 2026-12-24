import Proof.NodeText
import Proof.DigestReads
/-! Rows give accepted items; the tree below a root (TreeI); sizes. -/
set_option linter.deprecated false
namespace ReadStatement.NodeTexts
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider RecursiveGate RecursiveGate.RootCheck GenericNodeText Cn TowerProofs RecursiveVerifier.WholeMessageStep
open DerivationTables (ids)
open CompiledCircuits.FrameRows (v4 ten Links)
variable {V : Validator} {fl : List ByteArray} {ad : ByteArray} {Y : Fl} {A : Adv} {κ : W} {i : ℕ} {y : Item} {z : Shown} {T : Set Call} {L : List Node} {e : Node}
variable (V fl T) in
/-- e serves an item whose digest has a header with the key and a true accumulator -/
def Inv (e : Node) : Prop := let G := (dec fl).rg (keyOf fl); ∃ i ∈ ids, e.kind = ReadStatement.kd i ∧ e.v.length = (V.code (ReadStatement.kd i) 0).k ∧ ∃ m : List K, m.length = (dim G i).n ∧ WholeMessageStep.w4 m 2 = G.key ∧ G.Dec i m ∧
  (xof realC (toD (dec fl).ka) m 0).1 = toD (ReadStatement.w4 e.y 3) ∧ let t := top realC (toD (dec fl).ka) m; ∀ u ∈ t.1 :: t.2, ofCu u ∈ T
theorem vals_eq (p : List U) {o} (s : S) (w) (l : p.length = o) : vals (p ++ NodeText.R s.nv fun j => (⟨CompiledCircuits.ev w ((NodeTexts.ad A i s).var j)⟩ : U)).toArray o = fun j => CompiledCircuits.ev w ((NodeTexts.ad A i s).var j) := funext fun j => by
  rw [vals, Array.getD_eq_getD_getElem?, getElem?_toArray, ← getD_eq_getElem?_getD, getD_append_right _ _ _ _ (by omega), l, Nat.add_sub_cancel_left, get_R]; split; rfl; simp only [NodeTexts.ad, *, if_false]; rfl
theorem of_nat (a : K) : (UInt64.ofNat a.toNat).toBitVec = a := by simp
theorem hk_real {ρ C N m d} (c : ρ.c = realC) (h : Hk ρ C N m d) : (xof realC N.ka m 0).1 = RecursiveGate.uD d ∧ let t := top realC N.ka m; ∀ u ∈ t.1 :: t.2, C u := by
  obtain ⟨⟨⟨_, _⟩, _⟩, ⟨a, b⟩, rfl, rfl, rfl⟩ := h; rw [c] at a b; exact ⟨congrArg (fun y : ChildLayoutSteps.Cell => RecursiveGate.uD (y 0).lo) a.symm, b⟩
attribute [local irreducible] shOf pre tv ver blk Fl.rg Rg.np Rg.Dec Rg.Tru res txt verUL shown lenOk said chkC tableC glueC LedgerRules.BackendDecider.CarryBlocks.wideOk nar RecursiveGate.top RecursiveGate.xof
section
variable {x : ByteArray} {σ : ℕ → K} {l : List U} {C : Set Call} {f : ReadStatement.Cf} (o : ok Y = true) (m : i ∈ ids) (ve : ∀ p : List U, vals (p ++ l).toArray p.length = σ) (ky : (Y.rg κ).key = D4 (en (cf f) σ) (v4 2))
theorem lg_on {s : S} {ρ g} (h : Sat ρ (fun _ u => ofCu u ∈ C) s) (q : C.EqOn g f) : ∀ u ∈ logged (·.v ρ) s, g u = f u := forall_mem_map.2 fun c b => q (h.2 c b)
theorem blk_it {c} {b : List Tm} {p : List U} (u : pu b = true) (q : length p = 16) : b.map (·.v (en c σ)) = (((p ++ (b.map (fun u => (⟨u.v (en noC σ)⟩ : U)) ++ l)).drop 16).take b.length).map (·.toBitVec) := by
  rw [drop_left' q, take_left' (length_map _), map_map]; exact map_congr_left (pu_v u _ _ σ)
include o m ve ky
theorem fold_acc {X} (ht : txt x Y i = X) (ne : X.1.2 ≠ []) (u : pu (X.2.c.flatMap (·.2.a)) = true ∧ pu (X.1.2.flatMap fun k => blk k.j k.y) = true) (d : (Y.rg κ).Dec i (vk (en (cf f) σ) (GenericNodeText.hdr (dim (Y.rg κ) i) 0)))
    (s : ∀ g, C.EqOn g f → Sat (en (cf g) σ) (fun _ u => ofCu u ∈ C) X.2) : ReadStatement.On f C (acc x Y · κ (Item.head 2 i 0 0 0 0 0 ++ ((X.1.2.flatMap fun k => blk k.j k.y).map (fun u => (⟨u.v (en noC σ)⟩ : U)) ++ l)) =
      some ⟨ReadStatement.kd (66 + i), [], said f (logged (·.v (en (cf f) σ)) X.2)⟩) := fun g q => by
  have e : ∀ l, num (Item.head 2 i 0 0 0 0 0 ++ l) 1 = i := fun _ => Nat.mod_eq_of_lt ((lits_id i m).1.2.1.trans (by decide))
  dsimp only; rw [acc, e, if_neg (not_not.2 m), if_pos (by rfl), ht]; dsimp only
  rw [← blk_len, ← length_map fun u => (⟨Tm.v (en noC σ) u⟩ : U), ← show length (Item.head 2 i 0 0 0 0 0 ++ _) = 16 + _ from length_append, ← append_assoc, ve, append_assoc, fold, e,
    if_pos ⟨ne, congrArg (·.l) (ky.symm.trans rg_kids.2), blk_it u.2 rfl, all_eq_true.2 fun t m => decide_eq_true ((s g q).1 t m), (res_dec o m fun j l => ((hdr_at l).trans (by rw [zero_add]; rfl)).symm).2 d⟩,
    logged_cg (pu_v u.1 (cf f) _ σ), said_cg (lg_on (s f fun _ _ => rfl) q)]
theorem kid_acc {j n r} {N : Nm} (hi : N.id = i) (ht : ver x (shw i) (dom i) j n = r) (c : (1000 * j + 1005 < n ∧ n < 2 ^ 24) ∧ 2 < r.1.2.length ∧ lenOk i (r.1.2.map (·.1.length)) = true ∧ pu (outs j n r) = true) : let ρ := en (cf f) σ; let b := us ((blk j r.1.1).map (·.v ρ)).toArray
    vk ρ (xs j n) = N.x → res Y i b 1 = 0 ∧ res Y i b 2 = 0 → (∀ g, C.EqOn g f → Sat (en (cf g) σ) (fun _ u => ofCu u ∈ C) r.2) → (Sx.un ((Y.rg κ).sh i)).isSome →
    let y := Item.head 1 (σ (1000 * j + 1000)).toNat (σ (1000 * j + 1000 + 1)).toNat (ofD (NodeText.V4 (en noC σ) (v4 (n - 4)))) n j 0 ++ l
    N.x = stm (y.getD · 0) ∧ ∃ z : Shown, (z.kind = ReadStatement.kd i ∧ z.ds ≠ []) ∧ ReadStatement.On f C (acc x Y · κ y = some z) ∧ ∀ d ∈ z.ds.head?, ∃ u ∈ C, d ∈ [u.k, u.p, u.q] := by
  intro ρ b xv t s u y; have k2 := congrArg (·.l) (ky.symm.trans rg_kids.2); have s0 := s f fun _ _ => rfl
  have e : vk ρ (xs j n) = stm (y.getD · 0) := congrArg₂ (fun a b => 1 :: (vk ρ (v4 (n - 4)).l ++ [a, b, 0])) (of_nat _).symm (of_nat _).symm
  have e1 : num y 1 = i := (congrArg (fun l => (getD l 5 0).toNat) (e.symm.trans xv)).trans hi
  have e7 : num y 7 = n := Nat.mod_eq_of_lt (c.1.2.trans (by decide)); have e8 : num y 8 = j := Nat.mod_eq_of_lt (by omega); have e0 : num y 0 = 1 := rfl
  have v : vals y.toArray 16 = σ := ve _; clear_value y
  refine ⟨xv.symm.trans e, shown i (r.1.2.map fun u => (vk ρ u.1, ofD (NodeText.V4 ρ u.2.1))) (said f (logged (·.v ρ) r.2)), by simp [shown], fun g q => ?_, fun d p => ?_⟩
  · dsimp only; rw [acc, e1, if_neg (not_not.2 m), if_neg (by omega), text, e1, e7, e8, ht]; dsimp only; rw [if_neg (by omega), v]
    refine proof_cg (e := (·.v ρ)) (by rw [e7, e8]; exact pu_v c.2.2.2 _ _ σ) (s g q).1 (lg_on s0 q) ?_
    rw [proof, e1, e7, e8]; exact if_pos ⟨map_append.trans (congrArg₂ _ k2 e), all_eq_true.2 fun t m => decide_eq_true (s0.1 t m), t, c.2.2.1, c.1.1⟩
  obtain ⟨w, u⟩ := Option.isSome_iff_exists.1 u; have z := (shB_ok (ok_id o κ x m).1.1).2; rw [shw, ← (rg_sh (Y := Y) (κ := κ) m).1, u] at ht; rw [← (rg_sh (Y := Y) (κ := κ) m).1] at z; subst hi ht
  obtain ⟨u, a, rfl⟩ := ver_rd u z.1 z.2 (congrArg (·.l) ky) xv s0 c.2.1 d p; exact ⟨_, a, .tail _ (.head _)⟩
end
variable (n : Noded V) (re : cf real = realC) (a : A ∈ adv (dec fl) ad) (h : okN (dec fl) A = true)
include n
theorem on_acc {C} (o : ok (dec fl) = true) (p : headD y 0 < 3) (q : ReadStatement.On real C (acc lits (dec fl) · κ y = some z)) : ReadStatement.On real C (V.acc · κ (lits :: fl) y = some z) := fun g s =>
  (n.1 _ _ _ _ p).trans (by rw [tail_cons, headD_cons, accN, okA, if_pos o]; exact q g s)
include h
theorem inv_rows (s : V.sat fl e) (I : Inv V fl T e) : let x := tb A e; (x.1 ∈ ids ∧ DerivationTables.Rows (S := shpR) (dec fl).b A.d.xb x.1 x.2 ∧ 256 * capR x.1 ≤ e.v.length) ∧ ∀ j < 8, x.2 (168 + j) = (stm (e.y.getD · 0)).getD j 0 := by
  obtain ⟨y, k, v⟩ := e; obtain ⟨i, m, rfl, l, -⟩ := I; have o := (okN_sp h).1; have := rows_of h m ((sat_rows n o m 0).1 s)
  simp only [tb, kd_v (n := i) (by have := (lits_id i m).1.2.1; omega)]; exact ⟨⟨m, this.1, l ▸ n.2.2.2.2 i m (ok_id o 0 .empty m).1.1⟩, this.2⟩
include re a
theorem node_step (x : Ext V fl ad (e :: L)) (t : ∀ u ∈ V.calls fl e, u ∈ T) (I : Inv V fl T e) (np : ¬ HdPair (dec fl).ka T) :
    ∀ s ∈ ten (((DerivationTables.pc (A.d.f e.kind)).map (tb A e).2).drop 4), ∃ k ∈ L, Inv V fl T k ∧ s = (Leaf.d4 (tb A k).2 169).l ++ [(tb A k).2 173, (tb A k).2 174] := by
  obtain ⟨⟨-, r, l⟩, sh⟩ := inv_rows n h x.1 I; obtain ⟨y, k, v⟩ := e; obtain ⟨i, m, ek, -, u, u1, u2, u3, u4, u5⟩ := I; obtain ⟨o, -, c⟩ := okN_sp h; have li := lits_id i m
  obtain rfl : k.1 = i := (congrArg _ ek).trans (kd_v (by have := li.1.2.1; omega))
  have ck := calls_blk (A := A) (fl := fl) (y := y) n li.1.2.1 l; have ow := fun y m => x.2.1 y (n.2.2.2.1 fl ad k v A a li.1.2.1 m)
  dsimp only [tb] at r sh u4; rw [tb]; replace c := c _ m; simp only [one, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at c; obtain ⟨⟨⟨c1, -⟩, c2, c3⟩, c4⟩ := c; rw [pu, all_append, Bool.and_eq_true] at c3
  rw [kidsN] at ow; dsimp only at ow ⊢; generalize V.calls fl _ = Cl at *; generalize nar A _ _ = w at *; generalize k.1 = i at *
  have tp := @txt_pre (dec fl) i lits; generalize ht : txt lits _ i = X at *; have ve := fun p => vals_eq (A := A) (i := i) p X.2 w rfl; generalize hl : (NodeText.R X.2.nv fun j => (⟨CompiledCircuits.ev w _⟩ : U)) = vl at *
  have sg := fun g (s : Set.EqOn g real {u | u ∈ Cl}) => chkC_sat (c := cf g) (fun t f k p q a b c => by rw [cf, s (ck (t, f, k, p, q) ⟨a, b, c⟩)]; exact (congrFun₃ (congrFun₂ re t f) k p q).trans (real_graph _ _ _ _ _ _ _ c.1))
    (fun _ _ => []) r.1 (RecursiveGate.blk_bk r.2.1) c1 (by have := r.2.2; split_ifs at this ⊢; exacts [this, ren_no this])
  generalize (fun j => CompiledCircuits.ev w _) = σ at *; obtain ⟨-, s2, s3⟩ := sg real fun _ _ => rfl
  replace sg : ∀ g, Set.EqOn g real {u | u ∈ Cl} → Sat (en (cf g) σ) (fun _ u => ofCu u ∈ {u | u ∈ Cl}) X.2 := fun g s => ⟨(sg g s).1.1, fun c m => ck _ ((sg g s).1.2 c m)⟩
  have pg := fun g s => tp (keyOf fl) o m (sg g s); obtain ⟨p1, p2, -⟩ := pg real fun _ _ => rfl; obtain ⟨p1, p3⟩ := hk_real re p1
  obtain rfl : vk (en (cf real) σ) (GenericNodeText.hdr (dim ((dec fl).rg (keyOf fl)) i) 0) = u := by_contra fun ne => np ⟨_, _, Ne.symm ne, u1.trans ((length_map _).trans (len_R ..)).symm, by
      have := (ok_id o (keyOf fl) lits m).1.2.2.2.2.2; rw [Rg.np] at this; simp only [Dm.n, Dm.pt] at u1; split at this <;> omega,
    u4.trans (p1.trans (Leaf.D.ext ((s2 0 _ rfl).symm.trans (sh 1 (by omega))) ((s2 1 _ rfl).symm.trans (sh 2 (by omega))) ((s2 2 _ rfl).symm.trans (sh 3 (by omega))) ((s2 3 _ rfl).symm.trans (sh 4 (by omega))))).symm,
    forall_mem_cons.2 ⟨u5, forall_mem_singleton.2 fun u q => t _ (p3 u q)⟩⟩
  have ky : ((dec fl).rg (keyOf fl)).key = D4 (en (cf real) σ) (v4 2) := by rw [← u2, WholeMessageStep.w4, TowerProofs.Rows.D.of, hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega)]; rfl
  rw [← map_drop, ← s3, vk, map_drop, ← vk, ← en, ten_eq (Kd.nm (en (cf real) σ) (WB (cf real) (ofCu · ∈ {u | u ∈ Cl})) ((dec fl).rg (keyOf fl))) fun _ => ⟨rfl, rfl⟩, map_map]; refine forall_mem_map.2 fun k mk => ?_
  have ln := p2.length_eq; have l32 := li.1.2.2.2.2.2.2; rw [length_zipIdx, rg_kids.1] at ln
  rw [if_neg (by have := length_pos_of_mem mk; rw [← length_eq_zero_iff]; omega), show vals vl.toArray 0 = σ from ve [], ← map_flatMap] at ow
  have f := (fold_iff n o m p2 ky (blk_it c3.2 rfl)).1 ((if_pos rfl).mp (ow _ (.head _) _ ⟨on_acc n o (show (2 : U) < 3 by decide) (fold_acc o m ve ky ht (ne_nil_of_mem mk) c3 u3 sg), nofun⟩)) k mk
  obtain ⟨j, q⟩ := getElem?_of_mem mk; obtain ⟨p, q1, q2, _, q3, q4⟩ := f2get p2.flip j k q
  replace pg := fun g s => let ⟨_, a, b⟩ := f2get (pg g s).2.1.flip j k q; (Option.some.inj (a.symm.trans q1) ▸ b.1.2.2 :)
  have pj : p.2 = j := by rw [getElem?_zipIdx, Option.map_eq_some_iff] at q1; obtain ⟨_, -, rfl⟩ := q1; exact zero_add j
  rw [rg_kids.1] at q1; have mp := mem_of_getElem? q1; have mq := fst_mem_of_mem_zipIdx mp
  obtain ⟨⟨d1, -, d3⟩, -⟩ := kid_res (b := us ((blk k.j k.y).map (·.v (en (cf real) σ))).toArray) o m mp q2 q3 q4 ky fun _ _ => us_v ..
  obtain ⟨⟨c6, c7, c8⟩, c9⟩ := c4 (p.1, k) (mem_of_getElem? (i := j) (getElem?_zip_eq_some.2 ⟨pj ▸ mem_zipIdx_iff_getElem?.1 mp, q⟩))
  obtain ⟨e1, -, e2⟩ := (li.2 _ mq).2 _ d1; have e3 : p.1.headD 0 ∈ ids := ((li.2 _ mq).2 _ (by cases e : p.1 <;> rw [e] at d1; cases d1; exact .head _)).1
  obtain ⟨⟨a1, a2, a3⟩, a4, -⟩ := q2; obtain ⟨⟨-, b1, -, -, b2⟩, b3⟩ := q4; replace b1 := hk_real re b1; have tr := (res_tru o e1 (b3 ky).1 rfl rfl fun _ _ => us_v (blk k.j k.y) _).2 f.2
  obtain ⟨⟨-, z1, -⟩, -⟩ := ok_id o (keyOf fl) lits m; simp only [szOk, tv, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, rg_kids.1] at z1; replace z1 := (z1.2 _ mq).1.1.2
  replace ow := ow _ (.tail _ (mem_map_of_mem mk)); generalize nvOf k.h.a = nv at *
  have xv : vk (en (cf real) σ) (xs k.j nv) = (Kd.nm (en (cf real) σ) (WB (cf real) (ofCu · ∈ {u | u ∈ Cl})) ((dec fl).rg (keyOf fl)) k).x := by rw [Kd.nm, Nm.x, a2, hdr_v _ (by omega), hdr_v _ (by omega), a3, a1]; rfl
  rw [Function.comp]; rw [(rg_sh e3).1] at z1 a4 pg; rw [← a1, ← shw] at a4 pg; rw [a4] at tr; rw [a3] at ow; erw [← e2, ← (rg_sh e1).1] at z1
  obtain ⟨g, z, ⟨z2, z3⟩, z4, z5⟩ := kid_acc (j := k.j) o e1 ve ky rfl (by rw [shw, dom, e2, ← shw, ← dom]) ⟨c6, c7, by rw [lenOk, shw, e2, ← shw, ← lenOk]; exact c8, c9⟩ xv tr pg z1
  obtain ⟨v, w1, w2⟩ := (if_neg z3).mp (ow z ⟨on_acc n o (show (1 : U) < 3 by decide) z4, z5⟩); dsimp only [en] at w1 g; generalize Item.head 1 _ _ _ _ _ _ ++ vl = y' at w1 g; have g' := fun j => congrArg (getD · j 0) g
  have I : Inv V fl T ⟨y', _, v⟩ := ⟨_, e1, z2, z2 ▸ w2, _, d3, b2.trans ky.symm, f.1, b1.1.trans (Leaf.D.ext (g' 1) (g' 2) (g' 3) (g' 4)), fun u q => t _ (b1.2 u q)⟩
  have s := fun j l => ((inv_rows n h (x.2.2.sat _ w1) I).2 j l).trans (g' j).symm
  exact ⟨_, w1, I, (map_congr_left (l := [1, 2, 3, 4, 5, 6]) fun j m => s j (by revert j; decide)).symm⟩
omit n re a h in
theorem links_app : ∀ {a b}, FrameRows.Links a → FrameRows.Links b → FrameRows.Links (a ++ b)
  | [], _, _, q => q
  | _ :: _, _, p, q => ⟨fun u s m => let ⟨y, v, e⟩ := p.1 u s m; ⟨y, mem_append_left _ v, e⟩, links_app p.2 q⟩
theorem tree {L0 c} (t : ∀ e ∈ L0, ∀ u ∈ V.calls fl e, u ∈ T) (np : ¬ HdPair (dec fl).ka T) : ∀ {L}, Ext V fl ad L → L ⊆ L0 → ∀ e ∈ L, Inv V fl T e →
    ∃ X, (∀ k ∈ e :: X, Fine V fl ad A L0 k) ∧ Links (((e :: X).map (tb A)).map (DerivationTables.ob (S := shpR) c (dec fl).b A.d.f true))
  | _ :: _, x, s, e, .tail _ m, I => tree t np x.2.2 (fun _ u => s (.tail _ u)) e m I
  | e :: L, x, s, _, .head _, I => by
    have ih := tree (c := c) t np x.2.2 fun _ u => s (.tail _ u); have st := node_step n re a h x (t _ (s (.head _))) I np; obtain ⟨⟨r1, r2, r3⟩, -⟩ := inv_rows n h x.1 I
    have : ∀ l : List (List K), (∀ s ∈ l, ∃ k ∈ L, Inv V fl T k ∧ s = (Leaf.d4 (tb A k).2 169).l ++ [(tb A k).2 173, (tb A k).2 174]) → ∃ X : List Node, (∀ k ∈ X, Fine V fl ad A L0 k) ∧
        Links ((X.map (tb A)).map (DerivationTables.ob (S := shpR) c (dec fl).b A.d.f true)) ∧ ∀ s ∈ l, ∃ k ∈ X, s = (Leaf.d4 (tb A k).2 169).l ++ [(tb A k).2 173, (tb A k).2 174] := fun l => by
      induction l with | nil => exact fun _ => ⟨[], nofun, trivial, nofun⟩ | cons _ _ i => ?_
      intro q; obtain ⟨k, m, u, v⟩ := q _ (.head _); obtain ⟨X, a, b⟩ := ih k m u; obtain ⟨Z, d, f, g⟩ := i fun _ m => q _ (.tail _ m)
      exact ⟨k :: X ++ Z, forall_mem_append.2 ⟨a, d⟩, by rw [map_append, map_append]; exact links_app b f, forall_mem_cons.2 ⟨⟨k, .head _, v⟩, fun s m => let ⟨y, p, e⟩ := g s m; ⟨y, mem_append_right _ p, e⟩⟩⟩
    obtain ⟨X, p, q, g⟩ := this _ st
    refine ⟨X, forall_mem_cons.2 ⟨⟨s (.head _), r1, r2, calls_blk n (lits_id _ r1).1.2.1 r3, fun y m z b => ?_, r3⟩, p⟩, fun _ u m => let ⟨k, v, e⟩ := g u m; ⟨_, mem_map_of_mem (mem_map_of_mem v), e⟩, q⟩
    have := x.2.1 y m z b; split_ifs at this ⊢; exacts [this, this.imp fun _ => .imp_left fun u => s (.tail _ u)]
omit n re a h
theorem root_on {x C} {f : ReadStatement.Cf} (e : [0, 1, 7, 8].map (num y) = [0, 65, 2000, 0]) (a : acc x Y f κ y = some z) : let t := text x y; let ρ := root Y f κ y t
    (∀ u ∈ logged (·.v ρ) t.2, u ∈ C) → (∀ u ∈ (fill Y f κ y t).c ++ (t.2.z ++ outs 0 2000 t).flatMap (cs' ρ), ofCu u ∈ C) → ReadStatement.On f C (acc x Y · κ y = some z) := fun p q g s => by
  simp only [map_cons, cons.injEq] at e; obtain ⟨e0, e1, e7, e8, -⟩ := e; rw [acc, if_neg (by rw [e1]; decide), if_neg (by omega)] at a ⊢; dsimp only at a ⊢; rw [if_pos e0] at a ⊢; generalize text x y = t at *
  replace q := forall_mem_append.1 fun u m => show ap5 (cf g) u = ap5 (cf f) u from congrArg (fun y : Blk => (toD y.1, toD y.2)) (s (q u m))
  have : fill Y g κ y t = fill Y f κ y t := by simp only [fill, ← Array.foldl_toList] at q ⊢; exact (fill_cg _ _).2 q.1
  have k := forall_mem_append.1 (v_cs q.2); rw [root, this]
  exact proof_cg (by rw [e7, e8]; exact k.2) (fun u m => (k.1 u m).trans (of_decide_eq_true (all_eq_true.1 (Option.ite_none_right_eq_some.1 a).1.2.1 u m))) (fun u m => s (p u m)) a
theorem treeI (n : Noded V) (re : cf real = realC) : TreeI V := fun fl ad A L U y c a h x r s w => by
  refine or_iff_not_imp_left.2 fun np => ?_; have o := (okN_sp h).1; have m : 65 ∈ ids := by decide
  simp only [rootOk, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Option.all_eq_true, any_eq_true] at r; obtain ⟨⟨e, r1, r2, r3⟩, z, r4, r5⟩ := r
  have e0 : num y 0 = 0 := congrArg (getD · 0 0) e; have e1 : num y 1 = 65 := congrArg (getD · 1 0) e; have s' := append_subset.1 s; simp only [subset_def, forall_mem_map, append_assoc] at s'
  have k := acc_kind (x := lits) ((if_pos o).trans r4); rw [if_neg (by omega), e1] at k; have p := (ok_id o (keyOf fl) lits m).1.2.2.2.2.2
  obtain ⟨v, w1, w2⟩ := (if_neg k.2).mp (w y (.head _) z ⟨on_acc n o (by cases y; decide; exact UInt64.lt_iff_toNat_lt.2 (e0.trans_lt (by decide))) (root_on e r4 (fun _ => s'.1) fun u q => s'.2 u (mem_append_right _ q)),
    fun d q => (r5 d q).imp fun _ => .imp_left (@s _)⟩)
  have I : Inv V fl {u | u ∈ L.flatMap (V.calls fl) ++ U} ⟨y, z.kind, v⟩ := ⟨65, m, k.1, k.1 ▸ w2, _, r1.trans (by rw [Rg.np] at p; simp only [Dm.n, Dm.pt, p]; rfl), (rg_kids (κ := keyOf fl)).2.symm, (res_dec o m fun j _ => by simp [us]).1 r3, re ▸ r2,
    fun u q => mem_append_right _ (s'.2 u (mem_append_left _ (re ▸ q)))⟩
  obtain ⟨X, p, q⟩ := tree n re a h (c := c) (fun e m u q => mem_append_left _ (mem_flatMap.2 ⟨e, m, q⟩)) np x (Subset.refl _) _ w1 I; have g := (inv_rows n h (x.sat _ w1) I).2
  exact ⟨_, p, q, _, mem_map.2 ⟨_, .head _, Prod.ext (congrArg (·.1) k.1) rfl⟩, (Leaf.D.ext (g 1 (by omega)) (g 2 (by omega)) (g 3 (by omega)) (g 4 (by omega))).symm⟩
#print axioms treeI
end ReadStatement.NodeTexts
