import TowerProofs.KeccakSchedule
import TowerProofs.ReferencePcs
/-! The stages of the Keccak verifier's generator follow the stages of RK. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier.Vk
open IP IndexMaps Cx
attribute [local irreducible] instFintypeQ
theorem mod_get {α} (a : Array (List α)) (j i) (x : α) (h : i < a.size) : (a.modify j (x :: ·))[i]! = if j = i then x :: a[i]! else a[i]! := by
  simp [h, Array.getElem_modify]
theorem fold_mod {α β} (f : α → Q) (ix : β → ℕ) (v : β → α) : ∀ (l : List β) (a : Array (List α)), let b := l.foldl (fun a t => a.modify (ix t) (v t :: ·)) a
    b.size = a.size ∧ ∀ i < a.size, (b[i]!.map f).sum = (a[i]!.map f).sum + (l.map fun t => if ix t = i then f (v t) else 0).sum ∧ ((∀ t ∈ l, ix t ≠ i) → b[i]! = a[i]!)
  | [], _ => by simp
  | t :: l, a => by
    have := fold_mod f ix v l (a.modify (ix t) (v t :: ·))
    simp only [Array.size_modify] at this
    refine ⟨this.1, fun i h => ⟨(this.2 i h).1.trans ?_, fun n => ((this.2 i h).2 fun u m => n u (by simp [m])).trans (by rw [mod_get _ _ _ _ h, if_neg (n t (by simp))])⟩⟩
    rw [mod_get _ _ _ _ h, List.map_cons, List.sum_cons]; split_ifs <;> simp <;> ring
theorem rounds_eq {Msg Cell ζ σ} (π : Cell → Option ζ) (a) (st : List ζ → σ → Msg → ζ → σ) : ∀ n rs s, IP.rounds π a st n rs s = roundsL 0 π (fun _ => a) st n rs s
  | 0, _, _ => rfl
  | n + 1, _, _ => by simp only [IP.rounds, roundsL, rounds_eq π a st n]; rfl
variable {k : Vk} {Msg Cell γ : Type} [Fintype Cell] (C : Cx Msg Cell)
/-- the state holds the weights w; pulled wires are frozen; w0 = weights of the fx rows -/
def Inv (k : Vk) (w0 : ℕ → Q) (P : ℕ → Prop) (s : St) (w : ℕ → Q) : Prop := (s.1.size = k.P.w.size ∧ s.2.size = k.P.w.size) ∧ (∀ i, w (k.P.w.size + i) = w0 i) ∧
  ∀ i < k.P.w.size, w i = (s.1[i]!.map C.D).sum + C.SS s.2[i]! ∧ (P i → (∃ x, s.1[i]! = [x]) ∧ s.2[i]! = [])
variable {C}
theorem fin_D {w0 P s w i} (x : Inv C k w0 P s w) (l : i < k.P.w.size) : C.D (fin s i).1 = w i := by simp [fin, cm, (x.2.2 i l).1, SS, add_comm]
theorem hv (A B : Tm) : ∀ (n e) (xs : LV), 0 < e → e ≤ 2 ^ n → xs.length = (halves n e).length →
    let w := ((halves n e).zip xs).foldr (fun (e, x) (w : LV × LV) => (w.1 ++ (w.1.take (e / 2)).map (· * x), w.2.map (· * x) ++ w.2.take (e / 2))) ([A], [B])
    (w.1.length = e ∧ w.2.length = e) ∧ ∀ F, ∑ i ∈ range e, C.D (g w.1 i) * F i = C.D A * ha (C.dl xs) (fun y => (ent (halves n e) y).elim 0 F) 0 ∧
      ∑ i ∈ range e, C.D (g w.2 i) * F i = C.D B * hb (C.dl xs) (fun y => (ent (halves n e) y).elim 0 F) 0
  | 0, e, xs, a, b, l => by obtain rfl : e = 1 := by omega
                            obtain rfl : xs = [] := by simpa [halves] using l
                            simp [halves, ent, ha, hb, dl, g]
  | n + 1, e, xs, a, b, l => by
    rw [halves] at l ⊢; split_ifs at l ⊢ with h
    swap
    · obtain rfl : e = 1 := by omega
      obtain rfl : xs = [] := by simpa using l
      simp [ent, ha, hb, dl, g]
    obtain _ | ⟨x, xs⟩ := xs; · simp at l
    obtain ⟨⟨l1, l2⟩, ih⟩ := hv A B n ((e + 1) / 2) xs (by omega) (by omega) (by simpa using l)
    simp only [List.zip_cons_cons, List.foldr_cons]
    generalize List.foldr _ _ _ = w at l1 l2 ih
    refine ⟨by simp [l1, l2]; omega, fun F => ?_⟩
    have q : ∀ i, (2 * i + 1) / 2 = i := fun i => by omega
    have hf' : ∀ a b : Q, hf a b (fun y => (ent (e :: halves n ((e + 1) / 2)) y).elim 0 F) = fun y => (ent (halves n ((e + 1) / 2)) y).elim 0 fun i => a * F i + if i < e / 2 then b * F ((e + 1) / 2 + i) else 0 := fun a b => funext fun y => by
      simp only [hf, ent, q, Nat.mul_div_cancel_left _ two_pos]; cases ent (halves n ((e + 1) / 2)) y <;> simp; split_ifs <;> simp
    simp only [ha, hb, dl, List.map_cons, List.foldl_cons, hf'] at ih ⊢
    rw [← (ih _).1, ← (ih _).2, show range e = range ((e + 1) / 2 + e / 2) by congr 1; omega, sum_range_add, sum_range_add]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_filter, show (range ((e + 1) / 2)).filter (· < e / 2) = range (e / 2) by ext; simp; omega]
    constructor <;> refine congrArg₂ _ (sum_congr rfl fun i m => ?_) (sum_congr rfl fun i m => ?_) <;> have m := mem_range.mp m <;> have m' : i < (e + 1) / 2 := by omega
    all_goals simp [g, List.getElem?_append, l1, l2, m, m', mul_assoc]
variable (h : k.Sched)
include h
theorem pull_sem {w0 l u} : ∀ r dn a (vs : LV) s, k.PullOk l dn r → Inv C k w0 (fun i => k.Pl l i ∨ i ∈ dn) s a.2 → C.D (sum vs) = u + a.1 →
    let o := r.foldl (fun (r : LV × St) i => let (o, a, b) := fin r.2 i
      match k.P.w[i]? with | some (KeccakPrograms.Wire.sum c ls _) => (.sc c o :: r.1, ls.foldl (fun a t => a.modify t.2 ((if t.1 = 1 then o else .sc t.1 o) :: ·)) a, b) | _ => (r.1, a, b)) (vs, s)
    Inv C k w0 (fun i => k.Pl l i ∨ i ∈ r.reverse ++ dn) o.2 (k.pullQ r a).2 ∧ C.D (sum o.1) = u + (k.pullQ r a).1
  | [], _, _, _, _, _, x, y => ⟨x, y⟩
  | i :: r, dn, a, vs, s, ⟨⟨o, p, d⟩, ⟨c, ls, ps, e, t, _⟩, z⟩, x, y => by
    have li := lt_size h o; have fd := fin_D x li
    obtain ⟨f1, f2⟩ := fold_mod C.D (·.2) (fun t : Q × ℕ => if t.1 = 1 then (fin s i).1 else .sc t.1 (fin s i).1) ls (fin s i).2.1
    have sz : (fin s i).2.1.size = k.P.w.size := by simp [fin, x.1.1]
    simp only [pullQ, List.foldl_cons, e, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine pull_sem r (i :: dn) _ _ _ z ⟨⟨f1.trans sz, by simp [fin, x.1.2]⟩, fun j => ?_, fun j m => ?_⟩ (by simp only [D_sum, List.map_cons, List.sum_cons] at y ⊢; rw [y, D_sc, fd]; ring)
    · dsimp only; rw [List.sum_eq_zero fun _ m => by obtain ⟨y, b, rfl⟩ := List.mem_map.mp m; exact if_neg fun q : y.2 = _ => by have := lt_size h (t y b).1; omega, add_zero, x.2.1]
    have g1 : (fin s i).2.1[j]! = (if j = i then [(fin s i).1] else s.1[j]!) ∧ (fin s i).2.2[j]! = if j = i then [] else s.2[j]! := by
      by_cases q : j = i <;> simp [fin, q, x.1.1, x.1.2, m, li, Ne.symm]
    have := f2 j (sz ▸ m)
    refine ⟨?_, fun n => ?_⟩ <;> dsimp only
    · rw [this.1, g1.1, g1.2, List.map_congr_left (l := ls) (f := fun t => if t.2 = j then C.D (if t.1 = 1 then (fin s i).1 else .sc t.1 (fin s i).1) else 0) (g := fun t => if t.2 = j then t.1 * a.2 i else 0) fun t _ => by split_ifs with _ q <;> simp [fd, *]]
      split_ifs with q
      · simp [q, fd, SS]
      · rw [(x.2.2 j m).1]; ring
    · rw [this.2 fun y b q => n.elim (fun n => (t y b).2.1 (q ▸ n)) fun n => (t y b).2.2 (q ▸ n), g1.1, g1.2]
      split_ifs with q; exacts [⟨⟨_, rfl⟩, rfl⟩, (x.2.2 j m).2 (n.imp_right fun n => (List.mem_cons.mp n).resolve_left q)]
theorem pull_D {w0 l v s w} (m : l ≤ k.DM) (x : Inv C k w0 (k.Pl l) s w) : Inv C k w0 (fun i => k.Pl l i ∨ i ∈ (k.cov l 0).toList) (k.pull l v s).2 (k.pullQ (k.cov l 0).toList (0, w)).2 ∧
    C.D (k.pull l v s).1 = C.D v + (k.pullQ (k.cov l 0).toList (0, w)).1 := by
  have := pull_sem (C := C) h (u := C.D v) _ [] (0, w) [v] s (h.pull l m) (by simpa using x) (by simp)
  simp only [pull, cm, ← Array.foldl_toList, List.append_nil, List.mem_reverse, D_dot, List.map_nil, List.sum_nil, zero_add] at this ⊢
  exact this
theorem open_sem {w0 l} {p : ℕ → Q} (m : l < k.DM) : ∀ (L : List ((Tm × Tm) × ℕ)) s w, (∀ x ∈ L, x.2 < (k.cov (l + 1) 1).size) → Inv C k w0 (k.Pl l) s w → (∀ i, k.Pl l i → w i = p i) →
    Inv C k w0 (k.Pl l) (L.foldl (fun s (x, e) => let a := s.1.modify (k.cov (l + 1) 1)[e]! (x.1 :: ·)
      (a, (List.range' (k.cov (l + 1) 2)[e]! ((k.cov (l + 1) 2)[e + 1]! - (k.cov (l + 1) 2)[e]!)).foldl (fun b j => b.modify (k.cov (l + 1) 3)[j]! ((x.2, a[(k.cov (l + 1) 4)[j]!]!.getLastD 0) :: ·)) s.2)) s)
      fun t => w t + (L.map fun x => C.D x.1.1 * (if (k.cov (l + 1) 1)[x.2]! = t then 1 else 0) + C.D x.1.2 * ((k.terms (l + 1) x.2).map fun q => if q.1 = t then p q.2 else 0).sum).sum
  | [], _, _, _, x, _ => by simpa using x
  | ((a, b), e) :: L, s, w, o, x, y => by
    have t := (h.trm l m).2 e (o _ List.mem_cons_self)
    have z : ∀ i, (i ∈ k.ord → k.Pl l i) → C.D a * (if (k.cov (l + 1) 1)[e]! = i then 1 else 0) + C.D b * ((k.terms (l + 1) e).map fun q => if q.1 = i then p q.2 else 0).sum = 0 := fun i n => by
      rw [if_neg fun q : (k.cov (l + 1) 1)[e]! = i => t.1.2 (by subst q; exact n t.1.1), List.sum_eq_zero fun _ m => by
        obtain ⟨y, b, rfl⟩ := List.mem_map.mp m; exact if_neg fun q : y.1 = i => (t.2 y b).1.2 (by subst q; exact n (t.2 y b).1.1)]; simp
    obtain ⟨f1, f2⟩ := fold_mod (fun x : Tm × Tm => C.D x.1 * C.D x.2) (·.1) (fun q : ℕ × ℕ => (b, (s.1.modify (k.cov (l + 1) 1)[e]! (a :: ·))[q.2]!.getLastD 0)) (k.terms (l + 1) e) s.2
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc (w _)]
    nth_rw 1 [terms] at f1 f2; nth_rw 3 [terms] at f2; simp only [List.foldl_map] at f1 f2
    refine open_sem m L _ _ (fun x m => o x (by simp [m])) ⟨⟨by simp [x.1.1], f1.trans x.1.2⟩, fun i => ?_, fun j n => ⟨?_, fun q => ?_⟩⟩ fun i n => ?_ <;> try dsimp only
    · rw [add_assoc, z _ fun q => absurd (lt_size h q) (by omega), add_zero, x.2.1]
    · rw [SS, (f2 j (x.1.2 ▸ n)).1, mod_get _ _ _ _ (x.1.1 ▸ n), (x.2.2 j n).1, SS, ← List.sum_map_mul_left, List.map_congr_left (l := k.terms (l + 1) e) (f := fun t => if t.1 = j then C.D b * C.D ((s.1.modify (k.cov (l + 1) 1)[e]! (a :: ·))[t.2]!.getLastD 0) else 0)
        (g := fun q => C.D b * if q.1 = j then p q.2 else 0) fun q u => by
          have v := (t.2 q u).2; have lt := lt_size h v.1
          obtain ⟨⟨c, e1⟩, e2⟩ := (x.2.2 _ lt).2 v.2
          rw [mod_get _ _ _ _ (x.1.1 ▸ lt), if_neg (c := (k.cov (l + 1) 1)[e]! = q.2) fun r => t.1.2 (by rw [r]; exact v.2), ← y _ v.2, (x.2.2 _ lt).1, e1, e2]; split_ifs <;> simp [SS]]
      split_ifs <;> simp <;> ring
    · rw [(f2 j (x.1.2 ▸ n)).2 fun u v r => (t.2 u v).1.2 (by rw [r]; exact q), mod_get _ _ _ _ (x.1.1 ▸ n), if_neg fun r : (k.cov (l + 1) 1)[e]! = j => t.1.2 (by rw [r]; exact q)]; exact (x.2.2 j n).2 q
    · rw [add_assoc, z _ fun _ => n, add_zero, y i n]
omit h in
/-- coins in the order of the rounds -/
def prm (C : Cx Msg Cell) (n : ℕ) (r : LV) : List Q := (R (n + 3)).map fun i => C.D (g r (if i < n then n - 1 - i else i))
theorem stages_tr {w0} : ∀ n ≤ k.DM, ∀ (x : LV × Tm × St) w, x.1.length = k.f.gg + 3 → Inv C k w0 (k.Pl n) x.2.2 w →
    C.Tr γ (rep (fun i => k.stage (k.DM - i)) n (k.DM - n) x) (stages C.dK (C.c.src k.f.X) ((R n).map fun i => k.stg (n - i)) (prm C k.f.gg x.1) w (C.D x.2.1))
      fun a b => a.1.length = k.f.gg + 3 ∧ b.1 = prm C k.f.gg a.1 ∧ b.2.2 = C.D a.2.1 ∧ Inv C k w0 (k.Pl 0) a.2.2 b.2.1
  | 0, _, _, _, l, x => tr_ret ⟨l, rfl, rfl, x⟩
  | n + 1, m, x, w, l, y => by
    obtain ⟨p1, p2⟩ := pull_D h (v := x.2.1) m y
    obtain ⟨s, t⟩ := h.trm n m
    have pl : (fun u => k.Pl (n + 1) u ∨ u ∈ (k.cov (n + 1) 0).toList) = k.Pl n := funext fun u => propext ⟨fun x => x.elim (fun ⟨j, x, y⟩ => ⟨j, by simp at x ⊢; omega, y⟩) fun y => ⟨_, by simp; omega, y⟩,
      fun ⟨j, x, y⟩ => if e : j = n + 1 then .inr (e ▸ y) else .inl ⟨j, by simp at x ⊢; omega, y⟩⟩
    rw [pl] at p1
    rw [R, List.range_succ_eq_map, List.map_cons, List.map_map, show (fun i => k.stg (n + 1 - i)) ∘ Nat.succ = fun i => k.stg (n - i) by funext; simp, rep, stages,
      show k.DM - (k.DM - (n + 1)) = n + 1 by omega, show k.DM - (n + 1) + 1 = k.DM - n by omega, show (prm C k.f.gg x.1).length = k.f.gg + 3 by simp [prm, R]]
    simp only [stage, if_neg s.1.ne', G.assoc, G.pure_bind, dv, rounds_eq, Nat.sub_zero]
    refine (tr_rep (I := fun i (a : LV × Tm) b => (a.1.length = k.f.gg + 3 ∧ b.1.length = i ∧ b.2 = C.D a.2) ∧ ∀ j < k.f.gg + 3, (prm C k.f.gg a.1).getD j 0 = (if j < i then b.1 else prm C k.f.gg x.1).getD j 0)
      (fun i a b z => ?_) _ 0 _ [] _ ⟨⟨l, rfl, p2.symm⟩, fun _ _ => rfl⟩).bind fun a b z => ?_
    · refine tr_snd (n := 2) fun u _ => tr_ch fun r => tr_ret ⟨⟨by simp [z.1.1], by simp [z.1.2.1], ?_⟩, fun j o => ?_⟩
      · have : (prm C k.f.gg x.1).getD i 0 = C.D (g a.1 (if i < k.f.gg then k.f.gg - 1 - i else i)) := by
          by_cases o : i < k.f.gg + 3
          · have := z.2 i o; rw [if_neg (lt_irrefl _)] at this; rw [← this]; simp [prm, R, o]
          · rw [if_neg (by omega), g, List.getD_eq_default _ _ (by simp [prm, R]; omega), List.getD_eq_default _ _ (by omega)]; rfl
        simp only [dK_enc, z.1.2.1, z.1.2.2, this]; simp; ring
      · have := z.2 j o; have l1 := z.1.1; have l2 := z.1.2.1
        simp only [prm, R, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range o, Option.map_some, Option.getD_some] at this ⊢
        by_cases e : j = i
        · subst e; rw [if_pos (Nat.lt_succ_self _), List.getD_append_right _ _ _ _ l2.le, g, List.getD_eq_getElem?_getD, List.getElem?_set_self (by split_ifs <;> omega)]; simp [l2]
        · rw [g, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by split_ifs <;> omega), ← List.getD_eq_getElem?_getD, ← g, this]
          split_ifs <;> first | rfl | omega | exact (List.getD_append _ _ _ _ (by omega)).symm
    have eb : b.1 = prm C k.f.gg a.1 := List.ext_getElem (by simp [prm, R, z.1.2.1]) fun j u v => by
      have o : j < k.f.gg + 3 := by simpa [prm, R] using v
      have := z.2 j o; rw [if_pos (by omega), List.getD_eq_getElem _ _ u, List.getD_eq_getElem _ _ v] at this; exact this.symm
    refine (tr_rep (I := C.RR) (by rintro i a _ ⟨rfl, l⟩; exact tr_snd (n := 2) fun m _ => tr_ch fun r => tr_ret (rr_step l (by simp only [dK_enc]; simp; ring))) _ 0 _ [] _ ⟨z.1.2.2 ▸ rfl, rfl⟩).bind ?_
    rintro u _ ⟨rfl, lu⟩
    refine tr_snd (n := 1) fun A _ => tr_ch fun r => tr_nz fun nz => ?_
    have pr : C.D (prod 1 u.1) = (C.dl u.1).prod := by simp [dl]
    rw [check, if_pos (pr ▸ nz), eb, dK_enc]
    obtain ⟨⟨l1, l2⟩, hh⟩ := hv (C := C) (r * .div 1 (prod 1 u.1)) (g A 0 * .div 1 (prod 1 u.1)) 40 _ u.1 s.1 s.2 (by simpa using lu)
    generalize List.foldr _ _ _ = W at l1 l2 hh ⊢
    have := stages_tr n (by omega) (a.1, .div 1 (prod 1 u.1) * dot [(r, g A 0)] u.2, _) _ z.1.1 (open_sem h m (W.1.zip W.2).zipIdx _ _ (fun x m => by
      have := List.snd_lt_of_mem_zipIdx m; simpa [l1, l2] using this) p1 fun _ _ => rfl)
    convert this using 2
    · rfl
    · funext t
      have dv : ∀ a, C.D (a * .div 1 (prod 1 u.1)) = C.D a / (C.dl u.1).prod := fun a => by rw [D_mul, div_eq_mul_inv, ← pr]; exact congrArg _ (one_mul _)
      simp only [Stage.next, stg, ← dv, ← (hh _).1, ← (hh _).2, ← sum_add_distrib]
      rw [WeightExact.zi_sum (0, 0) fun (x : Tm × Tm) e => C.D x.1 * (if (k.cov (n + 1) 1)[e]! = t then 1 else 0) + C.D x.2 * ((k.terms (n + 1) e).map fun q => if q.1 = t then (k.pullQ (k.cov (n + 1) 0).toList (0, w)).2 q.2 else 0).sum]
      exact congrArg _ (sum_congr (by simp [l1, l2]) fun i m => by have : i < (k.cov (n + 1) 1).size := by simpa [l1, l2] using m
                                                                   simp [g, l1, l2, this])
    · dsimp only; rw [D_mul, div_eq_mul_inv, ← pr, mul_comm]; exact congrArg₂ _ (one_mul _).symm (by simp [add_comm])
#print axioms stages_tr
end TowerProofs.ReferenceVerifier.Vk
