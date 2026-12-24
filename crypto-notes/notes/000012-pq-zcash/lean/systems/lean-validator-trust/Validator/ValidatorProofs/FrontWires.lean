import Validator.ValidatorProofs.Base
import Validator.ValidatorParts.Front
/-! The front: values of wires; moving weights keeps the weighed sum. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.SealFront
theorem lsum_eq {α : Type} (l : List α) (f : α → F) : lsum l f = (l.map f).sum := by
  rw [lsum, List.sum_eq_foldl, List.foldl_map]
theorem aa (a : F) : a + a = 0 := CharTwo.add_self_eq_zero a
theorem sum_range_list (n) (f : ℕ → F) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl
theorem lcongr {α : Type} {l : List α} {f g : α → F} (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by rw [List.map_congr_left h]
theorem pass_spec {α : Type} (f : Array α → Wire → α) (W : Array Wire) : (pass W f).size = W.size ∧ ∀ i < W.size, ∃ a : Array α, a.size = i ∧
    (pass W f)[i]? = some (f a W[i]!) ∧ ∀ j, a[j]? = if j < i then (pass W f)[j]? else none := by
  refine Array.foldl_induction (fun k (p : Array α) => p.size = k ∧ ∀ i < k, ∃ a : Array α, a.size = i ∧ p[i]? = some (f a W[i]!) ∧
    ∀ j, a[j]? = if j < i then p[j]? else none) ⟨rfl, nofun⟩ fun k p ⟨s, h⟩ => ⟨by simp [s], fun i l => ?_⟩
  have e : ∀ j < k.1, ∀ y, (p.push y)[j]? = p[j]? := fun j l y => by rw [Array.getElem?_push, if_neg (by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
  · obtain ⟨a, x, y, z⟩ := h i l
    exact ⟨a, x, (e i l _).trans y, fun j => by rw [z]; split; exacts [(e j (by omega) _).symm, rfl]⟩
  · refine ⟨p, s, by rw [Array.getElem?_push, if_pos s.symm]; simp, fun j => ?_⟩
    split; exacts [(e j ‹_› _).symm, Array.getElem?_eq_none (by omega)]
def En (o : V) (X : ℕ → F) : F := ∑ w ∈ range o.size, o[w]! * X w
/-- From o to o' the weighed sum grows by d. -/
def Mv (m : ℕ) (X : ℕ → F) (o o' : V) (d : F) : Prop := o.size = m → o'.size = m ∧ En o' X = En o X + d
section
variable {m : ℕ} {X : ℕ → F} {o o' o'' : V} {d d' : F}
theorem Mv.refl : Mv m X o o 0 := fun h => ⟨h, (add_zero _).symm⟩
theorem Mv.trans (h : Mv m X o o' d) (k : Mv m X o' o'' d') : Mv m X o o'' (d + d') := fun s =>
  ⟨(k (h s).1).1, by rw [(k (h s).1).2, (h s).2, add_assoc]⟩
theorem Mv.congr (h : Mv m X o o' d) (e : d' = d) : Mv m X o o' d' := e ▸ h
theorem Mv.acc (out : ∀ i, m ≤ i → X i = 0) (o i c) : Mv m X o (acc o i c) (c * X i) := fun s => by
  have z : (SealFront.acc o i c).size = o.size := Array.size_modify
  refine ⟨z.trans s, ?_⟩
  rw [En, z, sum_congr rfl (g := fun w => o[w]! * X w + if i = w then c * X i else 0) fun w l => ?_, sum_add_distrib, sum_ite_eq, En]
  · split; exacts [rfl, by rw [out i (by simp_all), mul_zero]]
  · have := mem_range.1 l
    rw [getElem!_pos _ _ (z ▸ this), getElem!_pos o _ this]
    simp only [SealFront.acc, Array.getElem_modify]
    split
    · subst i; ring
    · rw [add_zero]
theorem Mv.fold {α : Type} {f : V → α → V} {d : α → F} : ∀ {l : List α}, (∀ o, ∀ z ∈ l, Mv m X o (f o z) (d z)) → ∀ o, Mv m X o (l.foldl f o) (l.map d).sum
  | [], _, _ => .refl
  | z :: _, h, o => (h o z (.head _)).trans (Mv.fold (fun o y k => h o y (.tail _ k)) _)
theorem En_zero (n X) : En (.replicate n 0) X = 0 := sum_eq_zero fun w l => by
  rw [getElem!_pos (Array.replicate n (0 : F)) w (mem_range.1 l), Array.getElem_replicate, zero_mul]
end
def rhs (q : Wire) (e : F) (X : ℕ → F) : F :=
  q.kc * e + (q.xs.map X).sum + (q.ls.map fun u => u.2 * X u.1).sum + (q.ps.map fun u => X u.1 * X u.2).sum
def Reads (q : Wire) (p : ℕ → Prop) : Prop := (∀ u ∈ q.xs, p u) ∧ (∀ u ∈ q.ls, p u.1) ∧ ∀ u ∈ q.ps, p u.1 ∧ p u.2
theorem Reads.mono {q p p'} (h : Reads q p) (k : ∀ u, p u → p' u) : Reads q p' :=
  ⟨fun u m => k _ (h.1 u m), fun u m => k _ (h.2.1 u m), fun u m => (h.2.2 u m).imp (k _) (k _)⟩
theorem rhs_congr {q e X X'} (h : Reads q fun u => X u = X' u) : rhs q e X = rhs q e X' := by
  rw [rhs, rhs, lcongr h.1, lcongr (l := q.ls) fun u m => by rw [h.2.1 u m], lcongr (l := q.ps) fun u m => by rw [(h.2.2 u m).1, (h.2.2 u m).2]]
namespace Prog
variable (G : Prog) (x : ℕ → ℕ → F) (w : ℕ → F)
def view (z : ℕ × List ℕ × List ℕ) : F := viewOf ((G.P.img z.1)[·]!) x z.2.1 z.2.2
/-- The values of all wires on a record. -/
def X (i : ℕ) : F := let a := G.P.vals G.fw x w
  if i < G.n then a[i]! else if i = G.n then 1 else if i < G.b then (G.vw i).elim 0 (G.view x) else G.pr[i - G.b]?.elim 0 fun u => a[u.1]! * a[u.2]!
structure Wf : Prop where
  ops : ∀ i < G.n, Reads G.P.W[i]! (· < i) ∧ ∀ z ∈ G.P.W[i]!.ps.zipIdx G.p0[i]!, G.pr[z.2]? = some z.1
  pr : ∀ u ∈ G.pr, u.1 < G.n ∧ u.2 < G.n
  ln : ∀ i, ∀ z ∈ G.vw i, ∀ l ∈ z.2.1 ++ z.2.2, l = NOL ∨ l / 50 < G.P.ncall
  az : ∀ j < G.P.az.size, G.P.az[j]! < G.n ∧ if G.P.one j then ∀ u ∈ G.P.W[G.P.az[j]!]!.ps, G.P.W[u.1]!.t = 5 ∧ G.free[u.2]! ∨
    G.P.W[u.2]!.t = 5 ∧ G.free[u.1]! else G.free[G.P.az[j]!]!
variable {G}
theorem wf_of (h : G.wf) : G.Wf := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, Array.all_eq_true_iff_forall_mem,
    Option.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  refine ⟨fun i l => ⟨⟨(a i l).1.1, (a i l).1.2, fun u m => ?_⟩, fun z m => ((a i l).2 z m).2⟩, b, fun i z m => c i ?_ z m, fun j l => ⟨(d j l).1, ?_⟩⟩
  · rw [← List.zipIdx_map_fst G.p0[i]! G.P.W[i]!.ps] at m
    obtain ⟨z, y, rfl⟩ := List.mem_map.1 m
    exact ((a i l).2 z y).1
  · by_contra n
    rw [vw, if_neg (by unfold Prog.b at n; omega), if_neg fun y => n y.2] at m; cases m
  · have := (d j l).2
    split_ifs at this ⊢
    exacts [by simpa using this, this]
theorem lt_n {i} (h : G.P.W[i]!.t ≠ 0) : i < G.n := by_contra fun n => h (by rw [getElem!_neg G.P.W i n]; rfl)
theorem X_lt {i} (h : i < G.n) : G.X x w i = (G.P.vals G.fw x w)[i]! := if_pos h
theorem X_n : G.X x w G.n = 1 := (if_neg (lt_irrefl _)).trans (if_pos rfl)
theorem X_ev {i} (h : i < G.n) : ∃ a : V, a.size = i ∧ G.X x w i = G.P.ev G.fw x w a G.P.W[i]! ∧ ∀ j < i, a[j]! = G.X x w j := by
  obtain ⟨a, s, e, p⟩ := (pass_spec (G.P.ev G.fw x w) G.P.W).2 i h
  exact ⟨a, s, by rw [X_lt _ _ h, getElem!_def]; erw [e], fun j l => by rw [X_lt _ _ (l.trans h), getElem!_def, p, if_pos l, getElem!_def]; rfl⟩
theorem X_view {i z} (h : G.vw i = some z) : G.X x w i = G.view x z := by
  by_cases l : i < G.n
  · obtain ⟨a, -, e, -⟩ := X_ev x w l
    rw [vw, if_pos l] at h; dsimp only at h
    split_ifs at h with t; cases h
    exact e.trans (if_pos t)
  · have := h
    rw [vw, if_neg l] at this; split_ifs at this with t
    rw [X, if_neg l, if_neg t.1.ne', if_pos t.2, h]; rfl
theorem X_pub {i} (h : 2 ≤ G.P.W[i]!.t) : G.X x w i = w (PFile.key G.fw i G.P.W[i]!) := by
  obtain ⟨a, s, e, -⟩ := X_ev x w (lt_n (G := G) (i := i) (by omega))
  rw [e, PFile.ev, if_neg (by omega), if_neg (by omega), s]
variable (k : G.Wf)
include k
theorem X_sum {i} (h : G.P.W[i]!.t = 1) : G.X x w i = rhs G.P.W[i]! 1 (G.X x w) := by
  have l := lt_n (G := G) (i := i) (by omega)
  obtain ⟨a, -, e, p⟩ := X_ev x w l
  rw [e, PFile.ev, if_neg (by omega), if_pos h, ← rhs_congr ((k.ops i l).1.mono p), rhs, mul_one, lsum_eq, lsum_eq, lsum_eq]
theorem X_free {w w' : ℕ → F} (h : ∀ j, j % 2 = 0 → w j = w' j) (i : ℕ) : G.free[i]! → G.X x w i = G.X x w' i := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  intro f
  obtain ⟨s, t⟩ := pass_spec (fun a q => q.t != 5 && q.xs.all (a[·]!) && q.ls.all (a[·.1]!) && q.ps.all fun u => a[u.1]! && a[u.2]!) G.P.W
  have l : i < G.n := by_contra fun n => by rw [getElem!_neg G.free i (fun y => n (y.trans_eq s))] at f; cases f
  obtain ⟨a, -, e, p⟩ := t i l
  have q : ∀ u, a[u]! = true → G.X x w u = G.X x w' u := fun u y => by
    rw [getElem!_def, p] at y
    split_ifs at y with z
    exacts [ih u z (by rw [getElem!_def]; exact y), nomatch y]
  rw [getElem!_def] at f; erw [e] at f
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at f
  rcases t0 : G.P.W[i]!.t with _ | _ | t
  · have : G.vw i = some _ := (if_pos l).trans (if_pos t0)
    rw [X_view _ _ this, X_view _ _ this]
  · rw [X_sum _ _ k t0, X_sum _ _ k t0]
    exact rhs_congr (Reads.mono ⟨f.1.1.2, f.1.2, f.2⟩ q)
  · rw [X_pub _ _ (by omega), X_pub _ _ (by omega)]
    exact h _ (by rw [PFile.key, if_neg f.1.1.1]; split <;> omega)
theorem X_alias {wo : Option (Array V)} (h : ∀ a ∈ wo, w = word a) (i : ℕ) :
    G.X x w i = ((G.alias wo).at i).2 * G.X x w ((G.alias wo).at i).1 := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  unfold Prog.alias at ih ⊢
  generalize hf : (fun (a : Array (ℕ × F)) (q : Wire) => _) = f at ih ⊢
  obtain ⟨s, t⟩ := pass_spec f G.P.W
  simp only [Al.at, Array.getD_eq_getD_getElem?] at ih ⊢
  by_cases l : i < G.P.W.size
  swap
  · rw [Array.getElem?_eq_none (by omega)]; exact (one_mul _).symm
  obtain ⟨a, rfl, e, p⟩ := t i l
  have q : ∀ u, G.X x w u = (Al.at a u).2 * G.X x w (Al.at a u).1 := fun u => by
    rw [Al.at, Array.getD_eq_getD_getElem?, p]; split; exacts [ih u ‹_›, (one_mul _).symm]
  have c : ∀ u, ((Al.at a u).1 == G.n) = true → G.X x w u = (Al.at a u).2 := fun u y => by rw [q u, eq_of_beq y, X_n, mul_one]
  rw [e, Option.getD_some, ← hf]
  dsimp only
  split_ifs with t0 t1 t2 t3
  · exact (one_mul _).symm
  · cases wo
    exacts [(one_mul _).symm, by rw [X_pub _ _ (by omega), h _ rfl]; exact ((congrArg _ (X_n _ _)).trans (mul_one _)).symm]
  · simp only [Bool.and_eq_true, List.all_eq_true] at t2
    rw [X_n, mul_one, X_sum _ _ k (not_not.1 t1), rhs_congr (Reads.mono ⟨t2.1.1, t2.1.2, t2.2⟩ c), rhs, mul_one, lsum_eq, lsum_eq, lsum_eq]
  · exact (one_mul _).symm
  · have r := X_sum x w k (not_not.1 t1)
    rw [rhs, not_not.1 t3] at r
    split
    · next u e1 e2 e3 => rw [r, e1, e2, e3, mul_assoc, ← q]; simp
    · next u e1 e2 e3 =>
      split_ifs with y z
      · rw [r, e1, e2, e3, mul_assoc, ← q, ← c _ y]; simp
      · rw [r, e1, e2, e3, mul_right_comm, ← q, ← c _ z]; simp
      · exact (one_mul _).symm
    · exact (one_mul _).symm
omit k
variable (G) in
/-- What the moves use; it holds on a record and on 0. -/
structure Sat (al : Al) (X : ℕ → F) : Prop where
  sum : ∀ i, G.P.W[i]!.t = 1 → X i = rhs G.P.W[i]! (X G.n) X
  al : ∀ u, X u = (al.at u).2 * X (al.at u).1
  pr : ∀ j, ∀ u ∈ G.pr[j]?, X (G.b + j) = X u.1 * X u.2
  one : ∀ u, X G.n * X u = X u
  out : ∀ i, G.size ≤ i → X i = 0
theorem sat0 (al) : G.Sat al 0 := ⟨fun _ _ => by simp [rhs, List.map_const', show (0 : ℕ → F) = fun _ => 0 from rfl], by simp, by simp, by simp, by simp⟩
theorem sat (k : G.Wf) {wo : Option (Array V)} (h : ∀ a ∈ wo, w = word a) : G.Sat (G.alias wo) (G.X x w) := by
  have e : ∀ j, G.X x w (G.b + j) = _ := fun j => (if_neg (by unfold b; omega)).trans ((if_neg (by unfold b; omega)).trans (if_neg (by omega)))
  refine ⟨fun i t => (X_n x w).symm ▸ X_sum x w k t, X_alias x w k h, fun j u m => ?_, fun u => by rw [X_n, one_mul], fun i l => ?_⟩
  · have := k.pr u (Array.mem_of_getElem? m)
    rw [e, Nat.add_sub_cancel_left, m, X_lt _ _ this.1, X_lt _ _ this.2]; rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans l)
    rw [e, Array.getElem?_eq_none (by unfold size at l; omega)]; rfl
def Bv (t : List (ℕ × F)) (X : ℕ → F) : F := (t.map fun z => z.2 * X z.1).sum
def Tv (T : Tk) (X : ℕ → F) : F := ∑ j ∈ range T.size, X T[j]!.1 * Bv T[j]!.2 X
variable {al : Al} {X : ℕ → F} (s : G.Sat al X)
include s
theorem Sat.add (o u c) : Mv G.size X o (G.add al o u c) (c * X u) := by
  unfold Prog.add; dsimp only; split
  exacts [(Mv.acc s.out _ _ _).congr (by rw [s.al u, ‹(al.at u).1 = _›, mul_assoc]), Mv.acc s.out _ _ _]
theorem Sat.expand (k : G.Wf) (o i) : Mv G.size X o (G.expand al o i) 0 := by
  unfold Prog.expand; dsimp only
  split_ifs with t
  · exact .refl
  have c : ∀ {u} v, (al.at u).1 = G.n → X u * X v = (al.at u).2 * X v := fun v e => by rw [s.al, e, mul_assoc, s.one]
  refine (((((Mv.acc s.out _ _ _).trans (Mv.acc s.out _ _ _)).trans (Mv.fold (fun o' z _ => s.add o' z o[i]!) _)).trans
    (Mv.fold (fun o' (z : ℕ × F) _ => s.add o' z.1 (o[i]! * z.2)) _)).trans
    (Mv.fold (d := fun z : (ℕ × ℕ) × ℕ => o[i]! * (X z.1.1 * X z.1.2)) (fun o' z m => ?_) _)).congr ?_
  · split_ifs with y z
    exacts [(s.add _ _ _).congr (by rw [c _ y, mul_assoc]), (s.add _ _ _).congr (by rw [mul_comm (X _), c _ z, mul_assoc]),
      (Mv.acc s.out _ _ _).congr (by rw [s.pr _ _ ((k.ops i (lt_n (by omega))).2 _ m)])]
  · rw [s.sum i (not_not.1 t), rhs, ← List.zipIdx_map_fst G.p0[i]! G.P.W[i]!.ps, List.map_map, List.zipIdx_map_fst]
    simp only [mul_assoc, List.sum_map_mul_left, Function.comp_def, ← mul_add, add_assoc]
    rw [← add_assoc, ← add_assoc, ← add_assoc, add_assoc (_ * _), add_assoc (_ * _), add_assoc (List.sum _), aa, mul_zero]
theorem Sat.take1 (c) : ∀ l o t, Mv G.size X o (G.take1 al c l o t).1 (X c * (Bv t X + Bv (G.take1 al c l o t).2 X))
  | [], _, _ => Mv.refl.congr (by rw [Prog.take1, aa, mul_zero])
  | z :: l, o, t => by
    rw [Prog.take1]
    by_cases y : (al.at (if z.2 then G.pr[z.1]!.2 else G.pr[z.1]!.1)).1 = c
    swap
    · rw [if_neg y]; exact Sat.take1 c l o t
    rw [if_pos y]
    refine fun n => ((Mv.acc s.out _ _ _).trans (Sat.take1 c l _ _)).congr ?_ n
    have : o[G.b + z.1]! * X (G.b + z.1) = X c * (o[G.b + z.1]! * (al.at (if z.2 then G.pr[z.1]!.2 else G.pr[z.1]!.1)).2 *
        X (if z.2 then G.pr[z.1]!.1 else G.pr[z.1]!.2)) := by
      by_cases l : z.1 < G.pr.size
      · rw [s.pr z.1 _ (Array.getElem?_eq_getElem l), ← getElem!_pos G.pr _ l, ← y, mul_comm (X (Al.at _ _).1), mul_right_comm, mul_assoc o[_]!, ← s.al]
        split <;> ring
      · rw [get_ge (by unfold size at n; omega)]; ring
    rw [this, ← mul_add, ← add_assoc]
    congr 2
    rw [Bv, Bv, List.map_cons, List.sum_cons, ← add_assoc, aa, zero_add]
theorem Sat.take : ∀ l o t, Mv G.size X o (G.take al l o t).1 (Tv t X + Tv (G.take al l o t).2 X)
  | [], _, _ => Mv.refl.congr (aa _)
  | e :: l, o, t => ((s.take1 e.c e.ts o []).trans (Sat.take l _ _)).congr (by
    rw [← add_assoc, Prog.take]
    congr 1
    have : ∀ z, Tv (t.push z) X = Tv t X + X z.1 * Bv z.2 X := fun z => by
      rw [Tv, Array.size_push, sum_range_succ, sum_congr rfl fun j m => by
        rw [getElem!_def (t.push _), Array.getElem?_push, if_neg (mem_range.1 m).ne, ← getElem!_def]]
      simp [Tv]
    rw [this, show Bv [] X = 0 from rfl, zero_add, add_left_comm, aa, add_zero])
omit s
theorem give_mv {m} (out : ∀ i, m ≤ i → X i = 0) (A B off T o) :
    Mv m X o (give A B off T o) (∑ j ∈ range T.size, (A[off + j]! * X T[j]!.1 + B[off + j]! * Bv T[j]!.2 X)) :=
  (Mv.fold (l := List.range T.size) (fun o j _ => (Mv.acc out o T[j]!.1 A[off + j]!).trans ((Mv.fold (l := T[j]!.2)
    (fun o z _ => Mv.acc out o z.1 (B[off + j]! * z.2)) _).congr (d' := B[off + j]! * Bv T[j]!.2 X) (by
    simp only [Bv, mul_assoc, List.sum_map_mul_left]))) o :)
end Prog
end ByteValidator.SealFront
