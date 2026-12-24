import RecursiveNode.LayoutGlue
import RecursiveNode.LaidOutNatural
import RecursiveNode.JoinedDerivation
/-! The texts are natural and give the steps. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (v : Vars W N B) {d g : Nat} {k : W4}
include h
theorem au_hom : auU A' (after f v) d = f.w (auU A v d) := by simp only [auU, auOf, h.H, h.pk, h.cN, map_cons, map_nil]; rfl
theorem uU_hom (a) : uU A' (after f v) a = f.w (uU A v a) := by simp only [uU, h.H, map_cons, map_nil]; rfl
theorem vU_hom : vU A' (after f v) k = f.w (vU A v k) := by simp only [vU, kU, h.H, h.pk, h.n, h.cN, map_cons, map_nil]; rfl
theorem link_hom (j a n m) : linkU A' (after f v) d j a (f.n n) (m.map f.b) = Prod.map (mapC f) (Prod.map f.n (map f.b)) (linkU A v d j a n m) := by
  have p : (pth (after f v) (a + 3) d).map (·.1) = ((pth v (a + 3) d).map (·.1)).map f.b := by simp only [pth, map_map]; rfl
  simp only [linkU, show (after f v).b a = f.b (v.b a) from rfl, p, hot_hom h, zip_map]
  simp only [map_map, Function.comp_def, Prod.map, mapC, map_cons, map_nil, Chk.map, h.H, h.climb, h.le, h.cN, h.bits, h.not, h.or, h.sub, pth_hom]; rfl
theorem pay_hom : ∀ l n m, payU A' (after f v) d l (f.n n) (m.map f.b) = Prod.map (mapC f) (Prod.map f.n (map f.b)) (payU A v d l n m)
  | [], _, _ => rfl
  | a :: l, n, m => by simp only [payU, link_hom h, Prod.map, pay_hom l, mapC, map_append]
theorem chU_hom : ∀ l x, chU A' (after f v) (f.w x) l = f.w (chU A v x l)
  | [], _ => rfl
  | a :: l, x => by simp only [chU, ← chU_hom l, uU_hom h, h.sel, h.H, map_cons, map_nil]; rfl
theorem chF_hom : ∀ l x, chF A' (after f v) (f.w x) l = f.w (chF A v x l)
  | [], _ => rfl
  | a :: l, x => by simp only [chF, ← chF_hom l, h.sel, h.H, map_cons, map_nil]; rfl
omit h in
theorem mk_hom : mkU (after f v) d = (mkU v d).map f.b := by simp only [mkU, map_map]; rfl
theorem runU_hom : runU A' (after f v) d g = Prod.map (mapC f) (Prod.map f.n (map f.b)) (runU A v d g) := by simp only [runU, ← pay_hom h, mk_hom, h.selN, h.lt, h.cN]; rfl
theorem head_hom (x) : headU A' (after f v) d g k (f.w x) = mapC f (headU A v d g k x) := by
  simp only [headU, runU_hom h, link_hom h, Prod.map, okU, finU, au_hom h, uU_hom h, vU_hom h, mk_hom, mapC, map_cons, map_append, map_nil, Chk.map, h.tt, h.H, h.n2, h.cN, h.selN, h.bits, ← chU_hom h, h.z]; rfl
theorem st_hom : stU A' (after f v) d g k = f.w (stU A v d g k) := by simp only [stU, hdU, runU_hom h, Prod.map, okU, finU, au_hom h, vU_hom h, map_cons, map_nil, h.H, h.n2, h.sel, h.or, h.bits]; rfl
theorem cell_hom (C a) : cellU A' (after f v) d C a = f.w (cellU A v d C a) := by simp only [cellU, cellOf, blU, owOf, au_hom h, map_cons, map_nil, map_map, Function.comp_def, h.H, h.n2, h.cN]; rfl
end
theorem hu_nat (P d g n k) : (huR P d g n k).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have j : jnU P (CompiledCircuits.after f v) d g n = (jnU P v d g n).map f.b := by simp only [jnU, map_map]; rfl
  have s : ∀ k, sh (CompiledCircuits.after f v) k = CompiledCircuits.after f (sh v k) := fun _ => rfl
  have u : ∀ i, outU A' P (CompiledCircuits.after f v) d g k i = f.w (outU A P v d g k i) := fun i => by simp only [outU, s, cell_hom h, vU_hom h, apply_ite f.w, h.sel, h.H, map_cons, map_nil]; rfl
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    have e := head_hom h (sh v (P.lgE + 43)) (d := d) (g := g) (k := k) (v.w (P.lgE + 9))
    simp only [huR, rlU, kid_hom P h, slot_hom h, s, mapC, map_append, map_cons, map_map, Function.comp_def] at e ⊢
    rw [← e]; simp only [Chk.map, hdU, h.tt, h.or, ← tree_hom h, j, map_map]; rfl
  · simp only [huR, s, st_hom h, map_cons, map_nil, h.H, h.sel, ← tree_hom h, j, map_map, funext u]; rfl
theorem file_nat (k n) : (fileR k n).Natural := fun {_ _ _ _ _ _ f A A'} h v => ⟨rfl, rfl, by simp only [fileR, apply_ite f.w, map_cons, map_nil, h.H, ← chF_hom h, h.z, map_flatMap]; rfl⟩
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (v : Vars W U Bool) (d g : Nat) (k : W4)
def leU (i : Nat) : Le W := let u := sh v (P.lgE + 43); let a := lfU d g P.C i; ⟨u.w a, cellU (val o) u d P.C a, vU (val o) u k, u.b a, i = 0 && v.b 0⟩
def reU (n : Nat) : Re W := ⟨⟨v.w 1, v.w 2, v.w 3, v.w 4, v.w 1, v.w 1, v.n 0, [kidW P v 5], [], false, false, false, [], [], []⟩, v.w 5, v.w 1, slW v (P.lgE + 9 + 17), (range n).map (leU o P v d g k), jnU P v d g n⟩
def huW (q : List ((W × W) × Bool)) : Hu W := ⟨slW v (P.lgE + 9), d, g, P.C, k, sh v (P.lgE + 43), q⟩
def rdF (l : List Nat) : List ((W × W) × Bool) := l.map fun i => ((v.w i, v.w (i + 1)), v.b i)
omit [DecidableEq W] in
theorem chF_val : ∀ l x, chF (val o) v x l = (chain o x ((rdF v l).map fun x => (o.H 1051 [x.1.1, x.1.2], x.2))).1
  | [], _ => rfl | _ :: l, _ => chF_val l _
variable {o P v d g k}
theorem hu_ok {n y p q rr} (h : (huR P d g n k).Holds o v y p) : let z := o.H DomainTagNumber.it [v.w 5, v.w 6]; let w := reU o P v d g k n; let u := huW P v d g k q
    w.ok o P (fun _ _ => true) z ∧ ((∀ x ∈ q, rr x.1.1 x.1.2) → (raL o q).1 = v.w (P.lgE + 46) → u.ok o P d rr w) ∧ p = [(StStep.u z w u).root o, z, v.w (P.lgE + 46)] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [huR, rlU, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map] at h
  obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, fun a b => ?_, ?_⟩
  · simp only [Re.ok, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, beq_self_eq_true _⟩, sl_ok h3⟩, ?_⟩, all_eq_true.2 fun _ _ => Bool.or_true _⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok h1 rfl rfl, rfl⟩⟩, rfl⟩
    · simp only [Re.inn, reU, length_map, length_range, map_map, ← tree_val]; exact h0
  · simp only [Hu.ok, Bool.and_eq_true, all_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨rfl, rfl⟩, sl_ok h2⟩, h4⟩, a, b⟩, fun x m => ?_⟩
    obtain ⟨i, e, r⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ mem_zipIdx_iff_getElem?.1 m); have l := mem_of_getElem? e
    rw [getElem?_range (by simpa using (List.getElem?_eq_some_iff.1 e).1)] at e; cases e
    simpa only [← r, leU, huW, beq_self_eq_true, Bool.and_true, Chk.ok] using h5 _ l
  · simp only [huR, StStep.root, Re.out, reU, length_map, length_range, map_map, ← tree_val]
    rw [show outU (val o) P v d g k = (fun x => Le.out o x) ∘ leU o P v d g k from funext fun i => by cases i <;> rfl]; rfl
end
open CompiledCircuits.FrameRows Leaf
variable {Lg : Leaf.Calls} {I : Inst} {P : ChainCircuits.Par} {Hs : Hist} {sg rr : W4 → W4 → Bool} {d m : Nat} {alg : U} {x : Ob} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (s : x.Sat Lg) {p : Prog} {L : Lay} {q : List Nat}
include hL s
/-- the glue of a file on its rows: its word (columns a) is the chain of the records, whose (label, u) stand in the columns q -/
theorem file_ok {k a} (c : (fileR k m).checkC I.cv x.1.b x.1.cap (a ++ q) p L = true) : let r := rdF (wit L decW x.2) (osF m); let y := (raL I.o r).1
    (grp ((a ++ q).map x.2)).map decW = (if k then I.o.H DomainTagNumber.it [y, zero I.o] else y) :: r.flatMap fun z => [z.1.1, z.1.2] := by
  obtain ⟨-, -, e⟩ := relC_sound hL I.real s.1 s.2.1 s.2.2 (file_nat k m) c
  rw [← e, fileR, rdF]; dsimp only; rw [chF_val, flatMap_map]; rfl
variable {ns : List Nat} (k : Frm x ns)
include k
/-- re on its rows -/
theorem re_appU {lk} (c : (fileR true m).checkC I.cv x.1.b x.1.cap (x.1.F.take 4 ++ q) p L = true) : let r := rdF (wit L decW x.2) (osF m)
    (grp (q.map x.2)).map decW = r.flatMap (fun z => [z.1.1, z.1.2]) ∧ ((∀ z ∈ r, rr z.1.1 z.1.2) → App2 I P Hs sg lk rr d alg x [.a r]) := by
  have e := file_ok hL s c; rw [List.map_append, List.map_take, k.2.2] at e
  exact ⟨(List.cons.inj e).2, fun g => one (List.cons.inj e).1 fun _ _ => all_eq_true.2 g⟩
/-- rl on its rows; a = the four columns of the pay file's word -/
theorem hu_app (b : x.1.pub) (n : x.1.g.kids = 1) {g cid p' L' a} (l : a.length = 4) (c : (huR P d g m cid).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ a) p L = true) (c' : (fileR false g).checkC I.cv x.1.b x.1.cap (a ++ q) p' L' = true) :
    let v := wit L decW x.2; let r := rdF (wit L' decW x.2) (osF g); (grp (q.map x.2)).map decW = r.flatMap (fun z => [z.1.1, z.1.2]) ∧
    ((∀ z ∈ r, rr z.1.1 z.1.2) → ∃ z, App2 I P Hs sg (fun _ _ => true) rr d alg x [.u z (reU I.o P v d g cid m) (huW P v d g cid r)]) := by
  intro v r
  obtain ⟨o, u, e⟩ := hu_ok (q := r) (rr := rr) (relC_sound hL I.real s.1 s.2.1 s.2.2 (hu_nat P d g m cid) c); have f := file_ok hL s c'
  rw [List.map_append, List.map_take, k.2.2, FrameRows.Cfg.ks, n] at e
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := a <;> cases l
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e; have ⟨f1, f⟩ := List.cons.inj f
  exact ⟨f, fun g => ⟨_, one e1 fun _ h => Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 (e2 ▸ h b 1000 (by rw [FrameRows.Cfg.ks, n]; exact .head _)), o⟩, u g (f1.symm.trans (List.cons.inj e).1)⟩⟩⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.re_appU
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.hu_app
