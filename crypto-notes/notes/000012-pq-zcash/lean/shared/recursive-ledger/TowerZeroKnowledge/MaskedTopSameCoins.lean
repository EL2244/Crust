import TowerZeroKnowledge.MaskedTopCompleteness
/-! Two honest runs on the same coins: equal tags and coin data; which words agree when. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Cell : Type} [Field K] [Fintype K] [CharP K 2] {s : Src K Cell}
def TS (L : List ℕ) (E1 E2 : Prop) (x y : List (Tg K)) : Prop := x.map (·.1) = y.map (·.1) ∧ x.filterMap (·.1) = L ∧
  (E1 → x.filter (·.1.isSome) = y.filter (·.1.isSome)) ∧ (E2 → x.filter (·.1.isNone) = y.filter (·.1.isNone))
variable {L L' : List ℕ} {E1 E2 F1 F2 : Prop} {x y x' y' : List (Tg K)}
theorem TS.nil : TS (K := K) [] E1 E2 [] [] := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem TS.app (a : TS L E1 E2 x y) (b : TS L' E1 E2 x' y') : TS (L ++ L') E1 E2 (x ++ x') (y ++ y') :=
  ⟨by rw [List.map_append, List.map_append, a.1, b.1], by rw [List.filterMap_append, a.2.1, b.2.1], fun e => by rw [List.filter_append, List.filter_append, a.2.2.1 e, b.2.2.1 e],
    fun e => by rw [List.filter_append, List.filter_append, a.2.2.2 e, b.2.2.2 e]⟩
theorem TS.mono (a : TS L E1 E2 x y) (e1 : F1 → E1) (e2 : F2 → E2 := by exact fun _ => trivial) : TS L F1 F2 x y := ⟨a.1, a.2.1, fun e => a.2.2.1 (e1 e), fun e => a.2.2.2 (e2 e)⟩
theorem TS.pdw {k w} {t t' : ℕ → K} (e : E1 → t = t') : TS (List.range' k w) E1 E2 (pdw k w t) (pdw k w t') :=
  ⟨by simp [TowerProofs.pdw], by simp [TowerProofs.pdw, List.filterMap_map, List.range'_eq_map_range, Function.comp_def], fun z => by rw [e z], fun _ => by simp [TowerProofs.pdw, List.filter_map, Function.comp_def]⟩
theorem TS.pdEq {k w} {t t' : ℕ → K} (e : E1 → t = t') : TS (List.range' k w) E1 E2 (TowerProofs.pdw k w t ++ []) (TowerProofs.pdw k w t' ++ []) := by simpa using TS.pdw e
theorem TS.clw {w} {t t' : ℕ → K} (e : E2 → ∀ i < w, t i = t' i) : TS [] E1 E2 (clw w t) (clw w t') :=
  ⟨by simp [TowerProofs.clw], by simp [TowerProofs.clw], fun _ => by simp [TowerProofs.clw, List.filter_map, Function.comp_def], fun z => congrArg _ (List.map_congr_left fun i m => by rw [e z i (List.mem_range.mp m)])⟩
theorem TS.len (a : TS L E1 E2 x y) : x.length = y.length := by simpa using congrArg List.length a.1
theorem rT_sy {π : Cell → Option K} {D w ix k N T T' u u'} (h : ∀ rs, TS [] True E2 (u rs) (u' rs)) : Sy (rT π D w ix k N T u) (rT π D w ix k N T' u') fun x y a b => a = b ∧ a.length = N ∧
    TS (List.range' k (w * N)) (∀ m rs, rs.length ≤ N → T m rs = T' m rs) E2 x y := by
  suffices ∀ m rs, rs.length + m = N → Sy (rq π _ m rs) (rq π _ m rs) fun x y a b => a = b ∧ a.length = N ∧ TS (List.range' (k + w * rs.length) (w * m)) (∀ m rs, rs.length ≤ N → T m rs = T' m rs) E2 x y from this N [] (by simp)
  intro m; induction m with
  | zero => exact fun rs e => .ret ⟨rfl, e, .nil⟩
  | succ m ih =>
    intro rs e
    have t := (TS.pdw (E1 := ∀ m rs, rs.length ≤ N → T m rs = T' m rs) (E2 := E2) (k := k + w * rs.length) (w := w) (t := fun i => cof D (fun x => T (N - 1 - rs.length) (rs ++ [x])) (ix i))
      (t' := fun i => cof D (fun x => T' (N - 1 - rs.length) (rs ++ [x])) (ix i)) fun z => by rw [funext fun x => z _ (rs ++ [x]) (by simp; omega)]).app ((h rs).mono (fun _ => trivial) id)
    refine .send t.len (.chal fun r => (ih _ (by simp; omega)).mono fun _ _ _ _ z => ⟨z.1, z.2.1, ?_⟩)
    have := t.app z.2.2
    rwa [List.append_nil, List.length_append, List.length_singleton, mul_add, mul_one, ← add_assoc, List.range'_append_1, add_comm w, ← Nat.mul_succ] at this
theorem rT_sy0 {π : Cell → Option K} {D w ix k N T T'} (e : E1 → T = T') : Sy (rT π D w ix k N T fun _ => []) (rT π D w ix k N T' fun _ => []) fun x y a b => a = b ∧ a.length = N ∧
    TS (List.range' k (w * N)) E1 True x y := (rT_sy fun _ => .nil).mono fun _ _ _ _ z => ⟨z.1, z.2.1, z.2.2.mono fun a _ _ _ => by rw [e a]⟩
def tT (kt kp : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, j => List.range' (kt k) (2 * j) ++ (List.range' (kp k) 2 ++ tT kt kp k (j + 1))
theorem qtree_sy {kt kp} {F F' : ℕ → K} : ∀ k c, Sy (qtree s kt kp F k c) (qtree s kt kp F' k c) fun x y a b => a = b ∧ TS (tT kt kp k c.length) (F = F') True x y
  | 0, _ => .ret ⟨rfl, .nil⟩
  | k + 1, c => (rT_sy0 (E1 := F = F') (by rintro rfl; rfl)).bind (by
      rintro _ _ r _ _ ⟨rfl, l, t⟩
      exact .send (by simp [pdw]) (.chal fun _ => (qtree_sy k _).mono fun _ _ _ _ z => ⟨z.1, t.app ((TS.pdEq (by rintro rfl; rfl)).app (by simpa [l] using z.2))⟩))
theorem push_nil {ι : Type} {I : Finset ι} {co : ι → K} {pl J} (h : ∀ x, pl x ≠ some J) : push I co pl J = 0 := by unfold push; exact sum_eq_zero fun x _ => if_neg (h x)
variable {nJ : ℕ} {W W' : T2 K}
namespace Sys
variable {Y : Sys K} {ni fi}
/-- the calls of the two tables agree -/
def WE (Y : Sys K) (fi : ℕ → ℕ × ℕ × ℕ) (nJ : ℕ) (W W' : T2 K) : Prop := ∀ l I, Y.wv nJ W l (fi I).1 (fi I).2.1 (fi I).2.2 = Y.wv nJ W' l (fi I).1 (fi I).2.1 (fi I).2.2
theorem low_eq (e : Y.WE fi nJ W W') : (∀ l k, fT ni fi (Y.form nJ W l k (Y.low nJ W l)) = fT ni fi (Y.form nJ W' l k (Y.low nJ W' l))) ∧ (∀ r l, pf fi r (Y.wv nJ W l) = pf fi r (Y.wv nJ W' l)) ∧
    (∀ r l, pf fi r (Y.low nJ W l) = pf fi r (Y.low nJ W' l)) ∧ (∀ l, fT ni fi (Y.low nJ W l) = fT ni fi (Y.low nJ W' l)) ∧ ∀ l, fT ni fi (Y.outs (Y.low nJ W l)) = fT ni fi (Y.outs (Y.low nJ W' l)) := by
  have k : ∀ l I, Y.low nJ W l (fi I).1 (fi I).2.1 (fi I).2.2 = Y.low nJ W' l (fi I).1 (fi I).2.1 (fi I).2.2 := fun l I => by
    induction l with | zero => rfl | succ l ih => funext x; simp only [low, form, ih, e l I]
  exact ⟨fun l _ => funext fun _ => by simp only [fT, form, k, e l], fun _ l => funext fun _ => by simp only [pf, e l], fun _ _ => funext fun _ => by simp only [pf, k],
    fun _ => funext fun _ => by simp only [fT, k], fun _ => funext fun _ => by simp only [fT, outs, k]⟩
def tF (ni k : ℕ) : List ℕ := List.range' k (2 * (ni + 13)) ++ (List.range' (k + 2 * (ni + 13)) 3 ++ [])
def tL (Y : Sys K) (ni : ℕ) (kl : ℕ → ℕ) : ℕ → List ℕ
  | 0 => tF ni (kl 0) ++ (List.range' (kl 0 + 2 * ni + 29) (2 * Y.ns 0) ++ [])
  | l + 1 => let k := kl (l + 1) + 2 * ni + 29
    tF ni (kl (l + 1)) ++ (List.range' k 1 ++ (List.range' (k + 1) (2 * 13) ++ (List.range' (k + 27) 1 ++ (List.range' (k + 28) (2 * Y.ns (l + 1)) ++ (tL Y ni kl l ++ [])))))
theorem qfront_sy {k l c} : Sy (Y.qfront s ni fi nJ W k l c) (Y.qfront s ni fi nJ W' k l c) fun x y a b => a = b ∧ TS (tF ni k) (Y.WE fi nJ W W') True x y :=
  Sy.bind (rT_sy0 (E1 := Y.WE fi nJ W W') fun e => by simp only [low_eq (ni := ni) e]) (by
    rintro _ _ r _ _ ⟨rfl, -, t⟩
    exact .send (by simp [pdw]) (.chal fun _ => .ret ⟨rfl, t.app ((TS.pdEq fun e => by simp only [low_eq (ni := ni) e]).app .nil)⟩))
theorem qslot_sy {k l a} : Sy (Y.qslot s ni fi nJ W k l a) (Y.qslot s ni fi nJ W' k l a) fun x y a b => (a = b ∧ ∀ J, (∀ l I n, Y.pl l (fi I).1 (fi I).2.1 (fi I).2.2 n ≠ some J) → a.w J = 0) ∧
    TS (List.range' k (2 * Y.ns l)) (Y.WE fi nJ W W') True x y :=
  Sy.bind (rT_sy0 (E1 := Y.WE fi nJ W W') fun e => by simp only [low_eq (ni := ni) e]) (by
    rintro _ _ r _ _ ⟨rfl, -, t⟩; exact .ret ⟨⟨rfl, fun J h => push_nil fun _ => h _ _ _⟩, by simpa using t⟩)
theorem qlayers_sy {kl} : ∀ l c, Sy (Y.qlayers s ni fi nJ W kl l c) (Y.qlayers s ni fi nJ W' kl l c) fun x y a b => (a = b ∧ ∀ j J, (∀ l I n, Y.pl l (fi I).1 (fi I).2.1 (fi I).2.2 n ≠ some J) → (a j).w J = 0) ∧
    TS (Y.tL ni kl l) (Y.WE fi nJ W W') True x y
  | 0, _ => qfront_sy.bind (by rintro _ _ a _ _ ⟨rfl, t⟩; exact qslot_sy.bind fun _ _ _ _ _ z => .ret ⟨⟨by rw [z.1.1], fun _ => z.1.2⟩, t.app (z.2.app .nil)⟩)
  | l + 1, _ => by
    rw [qlayers, qlayers]
    refine qfront_sy.bind ?_
    rintro _ _ a _ _ ⟨rfl, t⟩
    refine .send (by simp [pdw]) (Sy.bind (rT_sy0 (E1 := Y.WE fi nJ W W') fun e => by simp only [low_eq (ni := ni) e]) ?_)
    rintro _ _ q _ _ ⟨rfl, -, u⟩
    exact .send (by simp [pdw]) (qslot_sy.bind fun _ _ _ _ _ z => (qlayers_sy l _).bind fun _ _ _ _ _ w => .ret ⟨⟨by rw [z.1.1, w.1.1], fun j => by beta_reduce; split_ifs; exacts [z.1.2, w.1.2 j]⟩,
      t.app ((TS.pdEq fun e => by simp only [low_eq (ni := ni) e]).app (u.app ((TS.pdEq fun e => by simp only [low_eq (ni := ni) e]).app (z.2.app (w.2.app .nil)))))⟩)
end Sys
theorem Slot.qpost_sy {P : Slot K} {x T0 w0 w1 o0 o1 κ κ' b} : Sy (P.qpost s x nJ W T0 w0 w1 o0 o1 κ b) (P.qpost s x nJ W' T0 w0 w1 o0 o1 κ' b) fun u v a c =>
    (a = c ∧ T0 a.2.1 ∧ a.2.1.length = P.n ∧ a.2.2.length = P.ln ∧ ∀ J, (∀ j c, P.pl j c ≠ some J) → a.1.1.w J = 0) ∧ TS (List.range' 4 (3 * P.ln + (3 * P.n + (2 + 2 * P.no)))) (P.env x nJ W = P.env x nJ W' ∧ κ = κ')
      (∀ i < 2, mle a.2.1 (P.val (P.fenv x nJ W a.2.2) i) = mle a.2.1 (P.val (P.fenv x nJ W' a.2.2) i)) u v := by
  have f : P.env x nJ W = P.env x nJ W' ∧ κ = κ' → P.fenv x nJ W = P.fenv x nJ W' := fun e => by unfold fenv; rw [e.1]
  refine Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [e]) ?_
  rintro _ _ rp _ _ ⟨rfl, l, t⟩
  refine Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [f e, e]) ?_
  rintro _ _ r _ _ ⟨rfl, l', t'⟩
  refine .check fun g => .send (by simp [pdw, clw]) (.chal fun _ => Sy.bind (rT_sy0 (E1 := P.env x nJ W = P.env x nJ W' ∧ κ = κ') fun e => by simp only [f e]) ?_)
  rintro _ _ c _ _ ⟨rfl, -, u⟩
  refine .ret ⟨⟨rfl, g, l', l, fun J h => push_nil fun _ => h _ _⟩, ?_⟩
  rw [← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1, show 4 + 3 * P.ln + 3 * P.n - 2 + 2 = 4 + 3 * P.ln + 3 * P.n by omega, List.append_nil, List.append_nil]
  exact (t.mono id).app ((t'.mono id).app (((TS.clw id).app (TS.pdw fun e => by simp only [f e])).app (u.mono id)))
theorem qbatch_sy {t : Split K} {k np} {P : ℕ → Pair K} {B B' : ℕ → ℕ → K} : Sy (qbatch s t k np nJ P B) (qbatch s t k np nJ P B') fun u v a c =>
    (a = c ∧ ∀ i, (∀ k, (P k).w (i / 64) = 0) → a.1 i = 0 ∧ a.2 i = 0) ∧ TS (List.range' k (22 + np)) (∀ k J u, (P k).w J = 0 ∨ B (t.ug u + 64 * J) = B' (t.ug u + 64 * J)) (∀ c < 32, sW nJ a.2 B c = sW nJ a.2 B' c) u v := by
  have f : (∀ k J u, (P k).w J = 0 ∨ B (t.ug u + 64 * J) = B' (t.ug u + 64 * J)) → ∀ k, Sf nJ (fun J u => B (t.ug u + 64 * J) (t.uc u)) (P k).w = Sf nJ (fun J u => B' (t.ug u + 64 * J) (t.uc u)) (P k).w :=
    fun e k => funext fun u => sum_congr rfl fun J _ => by rcases e k J u with y | y <;> simp [y]
  refine .chal fun _ => Sy.bind (rT_sy0 (E1 := ∀ k J u, (P k).w J = 0 ∨ B (t.ug u + 64 * J) = B' (t.ug u + 64 * J)) fun e => by simp only [f e]) ?_
  rintro _ _ r _ _ ⟨rfl, -, u⟩
  refine .send (by simp [pdw]) (.chal fun _ => .send (by simp [clw]) (.chal fun _ => .ret ⟨⟨rfl, fun i h => by simp [h]⟩, ?_⟩))
  rw [← List.range'_append_1, ← List.append_nil (List.range' (k + 22) np)]
  exact (u.mono id).app ((TS.pdEq fun e => by simp only [f e]).app ((TS.clw id).app .nil))
theorem TS.eq {e e' : ℕ → K} : ∀ {x y : List (Tg K)}, x.map (·.1) = y.map (·.1) → (x.filter (·.1.isSome)).map (ap e) = (y.filter (·.1.isSome)).map (ap e') → x.filter (·.1.isNone) = y.filter (·.1.isNone) →
    x.map (ap e) = y.map (ap e')
  | [], [], _, _, _ => rfl
  | (none, a) :: x, (none, b) :: y, h, p, c => by simp at h p c; simp [ap, c.1, TS.eq h (by simpa using p) c.2]
  | (some i, a) :: x, (some j, b) :: y, h, p, c => by simp at h p c; simp [p.1, TS.eq h.2 (by simpa using p.2) c]
  | (none, _) :: _, (some _, _) :: _, h, _, _ | (some _, _) :: _, (none, _) :: _, h, _, _ | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
/-- the padded words as sent: true word plus pad -/
theorem pads_get (e : ℕ → K) : ∀ (x : List (Tg K)), ((x.filter (·.1.isSome)).map (ap e)) = List.zipWith (fun a i => a.2 + e i) (x.filter (·.1.isSome)) (x.filterMap (·.1))
  | [] => rfl
  | (none, a) :: x => by simpa using pads_get e x
  | (some i, a) :: x => by simpa [ap] using pads_get e x
end TowerProofs
