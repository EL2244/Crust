import Validator.ValidatorProofs.Glue
import Authority.ApprovalTables.RoundPoints
/-! What an accepting run gives, item by item, for any claim Q that the seals prove. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open _root_.ByteValidator.Core SealLevels
variable {g : Log}
theorem ac_apx (aty x) : acOf g aty x = (apx g aty x).map (·.ac) := by
  simp [acOf, apx, arnds, aq, ads, Apx.ac, acoin, List.zipIdx, Option.bind_assoc, Option.map_eq_bind]
variable {X : Type} (M : Mods X) (c : Cfg) (fl : Files X) (Q : (Str → Prop) → Item → Prop)
def Proves : Prop := ∀ l, ListOk fl.tb.nco l → (M.ver fl l).Safe (fun z Us => ∀ i ∈ l, Q (Spelled 3 (z.Holds (mkV M) (z.cols Us))) i) []
/-- The last clause of SealLevels.frame, at step0. -/
def Fine (g : Log) : Prop := Bij (gr g) ∧ ∀ (x : {l // ListOk fl.tb.nco l}) (sid : Lab) s r, (step0 _ fl.fd fl.aty).Ev (gr g) x sid →
  (M.ver fl x.1).verify g sid.1 s = some r → ∀ i ∈ x.1, Q (Spelled 3 (r.1.Holds (mkV M) (r.1.cols (r.2.1.map (found g))))) i
def Oc.show (T : Tables) (o : Oc) : Octet := o.pub (places (o.an 6)) (T.co6 o.six)
/-- i is the item of group j of o. -/
structure IsItem (g : Log) (o : Oc) (j : ℕ) (i : Item) : Prop where
  st : i.st = o.xs[j]!.cut
  ok : i.Ok fl.tb.nco ∧ i.st.pid = c.pid ∧ i.st.K = fl.tb.K ∧ i.st.g % 8 = j
  co : (i.oct fl.tb).ctx = fl.tb.co6 o.six ∧ (i.oct fl.tb).places = places (o.an 6)
  dg : ∀ k < 7, (((o.show fl.tb).pts.getD k []).drop 64).take 60 = (((i.oct fl.tb).pts.getD k []).drop 64).take 60
  ac : i.pair → ∃ a, apx g fl.aty o.xs[j]! = some a ∧ a.ac = i.ac
def Got (g : Log) (ys : List Mined) (R : Report) : Prop := ∃ os : List Oc, R.octets = os.map (·.show fl.tb) ∧
  (∀ o ∈ os, (∃ st no, octet g st no = some o) ∧ (∀ x ∈ o.xs, ∃ y ∈ ys, x ∈ y.st) ∧ ∀ i < 7, fl.tb.okA i (o.an i)) ∧
  (∀ y ∈ ys, ∀ x ∈ y.st, ∃ o ∈ os, x ∈ o.xs) ∧ ∀ o ∈ os, ∀ j < o.xs.length, ∃ z ∈ R.seals, ∃ i, IsItem c fl g o j i ∧
    ∀ Q, Fine M fl Q g → ∃ S : Str → Prop, Q S i ∧ ∀ s, S s → Spelled 3 (z.Read (mkV M) g) s
variable {M c fl}
theorem itemsShow {st no o u} (h : octet g st no = some o) (e : itemsOf c fl g o = some u) : u.1 = o.show fl.tb ∧ (∀ i < 7, fl.tb.okA i (o.an i)) ∧
    ∀ j < o.xs.length, ∃ i ∈ u.2, i.Ok fl.tb.nco → IsItem c fl g o j i := by
  obtain ⟨-, a, z, d⟩ := octet_ok h
  obtain ⟨co, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨l, e2, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨k1, k2, k3⟩ := Tables.coins7 (a ▸ e1)
  have k2 : co.take fl.tb.n6 = fl.tb.co6 o.six := (congrArg (·.getD []) k2).symm
  refine ⟨by rw [k2, k3]; rfl, fun i v => ⟨z i v, k1 i v⟩, fun j v => ?_⟩
  obtain ⟨i, m, y⟩ := f2l (mapO e2) _ (List.getElem_mem v)
  rw [← getElem!_pos o.xs j v, mkItem] at y
  split at y <;> [skip; cases y]
  obtain ⟨-, p1, p2⟩ := ‹_ ∧ _›
  obtain ⟨ac, q, rfl⟩ := Option.map_eq_some_iff.1 y
  refine ⟨_, m, fun f => ⟨rfl, ⟨f, p1, p2, (d j v).1⟩, ⟨k2, k3⟩, fun i w => ((d j v).2 i w).trans ?_, fun p => ?_⟩⟩
  · simp [Item.oct, w, Stmt.cut, sl, List.take_take]
  · rw [if_pos (show o.xs[j]!.g < o.xs[j]!.R from of_decide_eq_true p), ac_apx] at q
    exact Option.map_eq_some_iff.1 q
theorem sealFine {its z r} (h : sealV M fl g its z = .ok r) : ∀ n ∈ z.1, its[n]!.Ok fl.tb.nco ∧ ∀ Q, Fine M fl Q g →
    ∃ S : Str → Prop, Q S its[n]! ∧ ∀ s, S s → Spelled 3 (r.1.Read (mkV M) g) s := by
  simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨-, ok, _, e, ⟨y, rs, _⟩, v, rt, t, rfl⟩ := h
  obtain ⟨k, rfl, e'⟩ := step0_of ⟨_, ok⟩ e
  intro n m
  have m := List.mem_map_of_mem (f := (its[·]!)) m
  rw [← (List.filter_append_perm (·.pair) _).mem_iff] at m
  obtain ⟨rs, rfl⟩ := List.head?_eq_some_iff.1 t
  exact ⟨ok.1 _ m, fun Q F => ⟨_, F.2 _ k _ _ e' v _ m, fun s x a w => read_of (z := {y with root := rt}) F.1 (x a w)⟩⟩
theorem proofsGot {k r} (h : proofs M c fl g k = .ok r) : Got M c fl g k.ys r.1 := by
  simp only [proofs, bind_ok, orE_ok, pure_ok, test_ok] at h
  obtain ⟨os, e1, u, e2, -, cv, zs, e3, rfl⟩ := h
  replace e1 := mapO e1
  replace e2 := mapO e2
  have a : ∀ o ∈ os.flatten, ∃ y ∈ k.ys, (∃ no, octet g y.st no = some o) ∧ ∀ x ∈ o.xs, x ∈ y.st := fun o m => by
    obtain ⟨l, m, w⟩ := List.mem_flatten.1 m
    exact (f2r e1 l m).imp fun y v => ⟨v.1, (octets_ok v.2).1 o w⟩
  refine ⟨os.flatten, ?_, fun o m => ?_, fun y m x w => ?_, fun o m j v => ?_⟩
  · generalize os.flatten = l at e2 a
    clear cv e3
    induction e2 with
    | nil => rfl
    | cons x _ ih =>
      obtain ⟨_, -, ⟨_, t⟩, -⟩ := a _ (.head _)
      exact congrArg₂ _ (itemsShow t x).1 (ih fun o m => a o (.tail _ m))
  · obtain ⟨y, w, ⟨no, t⟩, b⟩ := a o m
    obtain ⟨_, -, x⟩ := f2l e2 o m
    exact ⟨⟨_, _, t⟩, fun x v => ⟨y, w, b x v⟩, (itemsShow t x).2.1⟩
  · obtain ⟨l, v, t⟩ := f2l e1 y m
    exact ((octets_ok t).2 x w).imp fun o z => ⟨List.mem_flatten.2 ⟨l, v, z.1⟩, z.2⟩
  · obtain ⟨_, -, ⟨_, t⟩, -⟩ := a o m
    obtain ⟨q, w, x⟩ := f2l e2 o m
    obtain ⟨i, b, s⟩ := (itemsShow t x).2.2 j v
    obtain ⟨n, l, rfl⟩ := List.getElem_of_mem (List.mem_flatMap.2 ⟨q, w, b⟩)
    obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 (List.mem_mergeSort.1 (cv ▸ List.mem_range.2 l))
    obtain ⟨r, r1, r2⟩ := f2l (mapE e3) z z1
    obtain ⟨f, y⟩ := sealFine r2 n z2
    rw [getElem!_pos _ n l] at f y
    exact ⟨_, List.mem_map_of_mem r1, _, s f, y⟩
theorem Got.app {ys ys' R R'} : Got M c fl g ys R → Got M c fl g ys' R' → Got M c fl g (ys ++ ys') ⟨R'.seals ++ R.seals, R'.octets ++ R.octets⟩ := by
  rintro ⟨o', b1, b2, b3, b4⟩ ⟨o, a1, a2, a3, a4⟩
  refine ⟨o ++ o', by simp only [a1, b1, List.map_append], ?_⟩
  simp only [List.forall_mem_append]
  exact ⟨⟨fun o m => (a2 o m).imp_right (.imp_left fun h x w => (h x w).imp fun _ => .imp_left (List.mem_append_right _)),
      fun o m => (b2 o m).imp_right (.imp_left fun h x w => (h x w).imp fun _ => .imp_left (List.mem_append_left _))⟩,
    ⟨fun y m x w => (b3 y m x w).imp fun _ => .imp_left (List.mem_append_right _), fun y m x w => (a3 y m x w).imp fun _ => .imp_left (List.mem_append_left _)⟩,
    fun o m j w => (a4 o m j w).imp fun _ => .imp_left (List.mem_append_left _), fun o m j w => (b4 o m j w).imp fun _ => .imp_left (List.mem_append_right _)⟩
theorem foldRun : ∀ {bs : List Str} {v v' : VS}, bs.foldlM (VS.step M c fl g) v = .ok v' → ∃ ks, LS.run c fl.net g v.s bs = some (v'.s, ks) ∧
    ∀ ys, Got M c fl g ys v.R → Got M c fl g (ys ++ ks.flatMap (·.ys)) v'.R
  | [], _, _, h => pure_ok.1 h ▸ ⟨_, rfl, fun _ x => (List.append_nil _).symm ▸ x⟩
  | b :: bs, v, _, h => by
    simp only [List.foldlM_cons, VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
    obtain ⟨_, ⟨q, e, m, -, r, p, -, -, rfl⟩, t⟩ := h
    obtain ⟨ks, t, k⟩ := foldRun t
    refine ⟨q.2 :: ks, by rw [LS.run, e]; exact congrArg (Option.map _) t, fun ys x => ?_⟩
    rw [List.flatMap_cons, ← List.append_assoc]; exact k _ (x.app (proofsGot p))
/-- **An accepting run.** The approvals shown are those of all seats. -/
theorem run_items {r bs R} (e : (mkV M).run c fl r g bs = some R) : M.ok c fl r ∧ ∃ s ks, ledgerV c fl.net g bs = some (s, ks) ∧
    Got M c fl g (ks.flatMap (·.ys)) R ∧ ∀ a, a ∈ appsOf c fl g bs ↔ ∃ y ∈ ks.flatMap (·.ys), ∃ x ∈ y.st, x.g < x.R ∧ apx g fl.aty x = some a := by
  obtain ⟨v', e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e0
  rw [VS.init] at e1
  split at e1 <;> [skip; cases e1]
  obtain ⟨s0, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨ks, t, k⟩ := foldRun (M := M) (c := c) (fl := fl) (g := g) (bs := bs) (v := ⟨s0, .init, ⟨[], []⟩, []⟩) (v' := v') (by
    revert e2; cases bs.foldlM (VS.step M c fl g) _ <;> rintro ⟨⟩; rfl)
  have t : ledgerV c fl.net g bs = some (v'.s, ks) := by rw [ledgerV, e3]; exact t
  refine ⟨‹_›, _, ks, t, k [] ⟨[], rfl, nofun, nofun, nofun⟩, fun a => ?_⟩
  rw [appsOf, t, Option.map_some, Option.getD_some, List.mem_filterMap, seats]
  generalize ks.flatMap (·.ys) = ys
  simp only [List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  exact ⟨fun ⟨x, ⟨⟨y, a, b⟩, d⟩, f⟩ => ⟨y, a, x, b, d, f⟩, fun ⟨y, a, x, b, d, f⟩ => ⟨x, ⟨⟨y, a, b⟩, d⟩, f⟩⟩
/-- The invariant of the log that gives Fine (SealLevels.frame at step0). -/
theorem fine {Q} (s : Proves M fl Q) : ∃ I : ℕ → Log → Prop, I 0 (fun _ => none) ∧ (∀ n g, I n g → I (n + 1) g) ∧
    (∀ n g p, I n g → g p = none → (U Ans).P (fun a => ¬ I (n + 1) (@Function.update _ _ (fun _ _ => propDecidable _) g p (some a))) ≤
      1 / 2 ^ 133 + (4 * n + 3) / 2 ^ 256) ∧ ∀ n g, I n g → Fine M fl Q g :=
  SealLevels.frame (step0 fl.tb.nco fl.fd fl.aty) (fun x => M.ver fl x.1) fun x => s x.1 x.2
end ByteValidator
#print axioms ByteValidator.run_items
