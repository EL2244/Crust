import Acceptance.AcceptanceProofs.JoinWords
import Acceptance.AcceptanceProofs.TreeMachine
import Acceptance.AcceptanceProofs.Calls
import Acceptance.AcceptanceProofs.Top
/-! Sizes and kinds of the terms under sid; one seal. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
namespace Tm
def sz : Tm → ℕ
  | raw _ => 0
  | call _ _ _ _ a b c => a.sz + (b.sz + (c.sz + 1))
def Kd : Tm → Prop
  | raw _ => True
  | call k _ _ _ a b c => k % 256 ≠ 2 ∧ a.Kd ∧ b.Kd ∧ c.Kd
theorem reach : ∀ (t : Tm) g, t.Kd → Reach (fun p => Sg p ∧ ¬ Sr p) (fun h => ∃ y, t.eval h = some y ∧ y.length = 32) t.sz g 0
  | raw _, _, _ => .here ⟨_, rfl, SealLevels.fit_len _ _⟩
  | call k t j i a b c, g, u => (a.reach g u.2.1).sure (fun _ => id) le_rfl fun _ _ ⟨x, e1, _⟩ => (b.reach _ u.2.2.1).sure (fun _ => id) le_rfl fun _ l2 ⟨y, e2, _⟩ =>
    (c.reach _ u.2.2.2).sure (fun _ => id) le_rfl fun _ l3 ⟨z, e3, _⟩ => .ask (SealLevels.gp k t j 0 i x (y ++ z)) ⟨by unfold Sg; exact lt_irrefl _, fun v => u.1 (congrArg Fin.val v.2)⟩ le_rfl
      fun h w l4 e4 => .here ⟨_, by
        rw [eval, (Sq.tm a).mono (l2.1.trans (l3.1.trans l4.1)) e1, (Sq.tm b).mono (l3.1.trans l4.1) e2, (Sq.tm c).mono l4.1 e3]
        exact congrArg (Option.map _) e4, CallFormat.lab_len w⟩
def Ok (l : List Tm) (n : ℕ) : Prop := (∀ t ∈ l, t.Kd) ∧ (l.map sz).sum ≤ n
variable {k : ℕ} (u : k % 256 ≠ 2)
include u
theorem leaves_ok : ∀ i l n, Ok l n → Ok (leaves k i l) (n + l.length) ∧ (leaves k i l).length ≤ l.length
  | _, [], _, h => ⟨h, le_rfl⟩
  | _, [_], _, h | _, [_, _], _, h => by simp_all [Ok, leaves, Kd, sz, nil]; try omega
  | i, a :: b :: c :: l, n, h => by
    have := leaves_ok (i + 1) l _ ⟨fun t m => h.1 t (by simp [m]), le_rfl⟩
    simp_all [Ok, leaves, Kd, sz]; omega
theorem up_ok (ht) : ∀ i l n, Ok l n → Ok (up k ht i l) (n + (l.length + 1) / 2) ∧ (up k ht i l).length = (l.length + 1) / 2
  | _, [], _, h => ⟨h, rfl⟩
  | _, [_], _, h => by simp_all [Ok, up, Kd, sz, nil]
  | i, a :: b :: l, n, h => by
    have := up_ok ht (i + 1) l _ ⟨fun t m => h.1 t (by simp [m]), le_rfl⟩
    simp_all [Ok, up, Kd, sz, nil]; omega
theorem top_ok : ∀ f ht l n, Ok l n → Ok [top k f ht l] (n + 3 * l.length + 1)
  | _, _, [], _, _ => by simp [Ok, top, Kd, sz, nil, u]
  | _, _, [_], _, h => by rw [top]; exact h.imp_right (·.trans (by omega))
  | 0, _, _ :: _ :: _, _, _ => by simp [Ok, top, Kd, sz, nil]
  | f + 1, ht, a :: b :: l, n, h => by
    obtain ⟨x, y⟩ := up_ok u ht 0 _ n h
    rw [top]
    exacts [(top_ok f _ _ _ x).imp_right (·.trans (by rw [y]; simp only [List.length_cons]; omega)), nofun, nofun]
theorem tree_ok {l n} (h : Ok l n) : Ok [tree k l] (n + 4 * l.length + 1) :=
  have x := leaves_ok u 0 l n h; (top_ok u _ _ _ _ x.1).imp_right (·.trans (by have := x.2; omega))
omit u in
theorem chunks_ok : ∀ n s, Ok (chunks n s) 0 ∧ (chunks n s).length = n
  | 0, _ => ⟨⟨nofun, le_rfl⟩, rfl⟩
  | n + 1, s => by have := chunks_ok n (s.drop 32); simp_all [Ok, chunks, Kd, sz]
theorem bytes_ok (s) : (bytes k s).Kd ∧ (bytes k s).sz ≤ s.length + 5 := by
  obtain ⟨a, b⟩ := tree_ok u (chunks_ok ((s.length + 31) / 32) s).1
  rw [(chunks_ok _ _).2] at b
  exact ⟨a _ (.head _), by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bytes] at b ⊢; omega⟩
omit u
theorem sid_ok {n fd aty e i} (h : ListOk n [i]) (p : i.pair) (a : aty.length = 32) (l : n i.st.step ≤ 2 ^ 20) : (sid fd aty e [i]).Kd ∧ (sid fd aty e [i]).sz ≤ 2 ^ 33 := by
  obtain ⟨⟨f, -, x1, x2, x3⟩, -⟩ := List.forall_mem_cons.1 h.1
  have x4 := (h.2.2.2 i.st.recs (.head _)).1
  have x5 := Stmt.head_len f
  have s := f.2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at s
  have b1 := bytes_ok (k := 118) (by decide) (shape e [i] [i.st.recs])
  have b2 := bytes_ok (k := 86) (by decide) (zero 32 ++ i.st.recs.flatten)
  have b3 := bytes_ok (k := 38) (by decide) (i.st.head ++ i.st.stub ++ i.co)
  have b4 := bytes_ok (k := 70) (by decide) (aty ++ i.st.m ++ le 4 i.st.g ++ i.st.as ++ i.ac)
  have b5 := bytes_ok (k := 166) (by decide) (zero 33)
  have b6 : (shape e [i] [i.st.recs]).length = 560 := by simp [shape, zf]
  simp only [List.length_append, zero_len, le_len, p, if_true, b6] at x2 x3 b1 b2 b3 b4 b5
  refine ⟨?_, ?_⟩ <;> simp only [sid, show tabsOf [i] = [i.st.recs] from rfl, tree, leaves, top, up, item, p, if_true, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.replicate, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, Kd, sz, nil]
  exacts [by simp only [b1, b2, b3, b4, b5, and_true]; decide, by omega]
end Tm
variable {M : Mods Lib} {c : Cfg} {fl : Files Lib} {nf : Nets Lib} {g : Log}
theorem all_one {α : Type} {f : α → Bool} {i} (h : f i) : (([i].map fun i => Task.spawn fun _ => f i).map Task.get).all id := (Bool.and_true _).trans h
theorem seal_one {i : Item} {sl sid r} (p : i.pair) (z : i.st.step = 0) (lo : ListOk fl.nco [i]) (s : (Tm.sid fl.fd fl.aty (M.entry fl [i]) [i]).eval g = some sid)
    (v : (M.ver fl [i]).verify g sid sl = some r) (t : r.1.trees.length ≤ r.2.1.length) : sealV M fl g #[i] ([0], sl) = .ok ({r.1 with roots := r.2.1}, r.2.2) := by
  simp only [sealV, bind_ok, orE_ok, pure_ok, test_ok, List.map_cons, List.map_nil, show #[i][0]! = i from rfl, show sortL [i] = [i] by simp [sortL, split, p, z]]
  exact ⟨(), lo, sid, s, r, v, (), t, rfl⟩
theorem mid_pad : mid padIn 3 = .replicate 25 0 := bitsE.injective (((kp.In 3).injective ((In_mid _ _).trans (bitsE.apply_symm_apply _))).trans
  (funext fun n => by revert n; decide +kernel))
end ByteValidator
