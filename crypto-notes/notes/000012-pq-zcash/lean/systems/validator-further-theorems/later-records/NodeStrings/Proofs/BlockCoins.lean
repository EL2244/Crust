import NodeStrings.Proofs.StringCuts
import ClearCoins.Proofs.SameColumns
import ClearCoins.Proofs.ClearSideTests
/-! The coin map after a block. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open LedgerBytes ClearSideFacts ExecLedger
variable {α σ τ : Type}
theorem for_fold {f : α → σ → Except String (ForInStep σ)} (φ : σ → τ) (w : τ → α → τ) (h : ∀ a s, Ends (fun r => ∃ s', r = .yield s' ∧ φ s' = w (φ s) a) (f a s)) :
    ∀ (l : List α) s, Ends (φ · = l.foldl w (φ s)) (forIn l s f)
  | [], _ => .pure rfl
  | a :: l, s => by
    rw [List.forIn_cons]
    refine .bind fun r e x y => ?_
    obtain ⟨s', rfl, u⟩ := h a s r e
    rw [for_fold φ w h l s' x y, u]; rfl
def ins (m : Str) (y r : ℕ) (C : Std.ExtHashMap Str (ℕ × ℕ × Str)) (o : (ℕ × Str) × ℕ) := C.insert (m ++ le 2 o.2 ++ le 4 y) (o.1.1, r, o.1.2)
def put (m : Str) (y r : ℕ) (l : List Str) (C) := (l.map fun x => (val (x.take 8), x.drop 20)).zipIdx.foldl (ins m y r) C
theorem mvM_eq {r C y} (u : Move) : mvM r C (y, u) = put ((H (u.calls.headD [])).take 32) (if u.ids.length = 0 then y else 0) (r (y, u)) u.out (u.ids.foldl .erase C) := by
  simp only [mvM, put, Move.coins, List.zipIdx_map, List.foldl_map, List.length_eq_zero_iff]
  nth_rw 2 [← List.zipIdx_map_fst 0 u.out]
  rw [List.zip_map', List.foldl_map]; rfl
theorem ck (w) : ∀ n s, (chunks w n s).length = n ∧ ∀ x ∈ chunks w n s, x.length ≤ w
  | 0, _ => ⟨rfl, nofun⟩
  | n + 1, _ => (ck w n _).imp (congrArg (· + 1)) (List.forall_mem_cons.2 ⟨List.length_take_le .., ·⟩)
def form1 (y : ℕ) (C) (z : Mined × Ext) := put (z.1.st.headD default).m (if z.1.ids.length = 0 then y else 0) 0 (outs z) (z.1.ids.foldl .erase C)
attribute [local irreducible] H RefusalTests.slh tq name in
theorem more_put (c net g ru s s') (m : MS) (b) (k : Blk) : let c0 := k.cols.getD 0 []; let nc := ((leb 0 5).run' [c0]).getD 0; let a := (lebE 5 nc).length; let cb := sub c0 a (52 * nc)
    Ends (fun m' => c0.length = a + 52 * nc + (lebE 5 k.ms.length).length + 83 * k.ms.length ∧ m'.coins = put (tq 3 cb) (val (b.take 4)) (s.len + ru.r[4]!) (chunks 52 nc cb)
      ((k.ys.zip k.xs).foldl (form1 (val (b.take 4))) m.coins)) (more c net ru g s s' m b k) := by
  unfold more
  dsimp only
  refine .bind fun _ _ => .bind fun _ y => .bind fun _ _ => .bind fun _ _ => .bind fun _ u => .bind fun r e => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ =>
    .bind fun _ o => .bind fun t v => ?_
  rw [(of_decide_eq_true (need_ok y)).1]
  suffices w : _ by repeat' first | exact .pure ⟨(of_decide_eq_true (need_ok u)).2.2.1, w⟩ | exact .throw | refine .bind fun _ _ => ?_ | split
  replace e := for_fold (·.2.2.2.2.2.1) (form1 (s.len + 1)) (fun z s' => by
    refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun l o => when3 fun _ => .bind fun _ _ => when1 fun _ =>
      .bind fun s1 e1 => when2 fun _ => .bind fun s2 e2 => .bind fun _ _ => .pure ⟨_, rfl, ?_⟩
    cases coins_eq o
    replace e1 := for_fold (·.1) (·.erase ·.1) (fun a s => by
      generalize tq 2 _ = A
      split
      exacts [.bind fun _ _ => .bind fun _ x => .pure ⟨_, rfl, rfl⟩, .bind nofun]) _ _ _ e1
    rw [← List.foldl_map (f := Prod.fst), List.map_fst_zip (ck ..).1.ge] at e1
    exact (for_fold (·.1) (ins (z.1.st.headD default).m (if z.1.ids.length = 0 then s.len + 1 else 0) 0) (fun a s => .bind fun _ _ => .pure ⟨_, rfl, rfl⟩) _ _ _ e2).trans
      (congrArg (List.foldl _ · _) e1)) _ _ _ e
  cases coins_eq o
  generalize tq 3 _ = x at v ⊢
  exact (for_fold id (ins x (s.len + 1) (s.len + ru.r[4]!)) (fun a s => .bind fun _ _ => .pure ⟨_, rfl, rfl⟩) _ _ _ v).trans (congrArg (List.foldl _ · _) e)
attribute [local irreducible] H frame put in
theorem more_coins {c net g ru s s' b k} {m m' : MS} (h : s.step c net g b = some (s', k)) (e : more c net ru g s s' m b k = .ok m') :
    ∃ l ∈ cols b >>= (moves c b s.len).run', (∀ u ∈ l.2, ∀ x ∈ u.2.out, x.length ≤ 52) ∧
      m'.coins = l.2.foldl (mvM fun u => if u.2.calls.length = 1 then s.len + ru.r[4]! else 0) m.coins := by
  obtain ⟨u, e⟩ := more_put _ _ _ _ _ _ _ _ _ _ e
  obtain ⟨tx, ms, c1, c2, -, c4⟩ := colsI _ _ _ _ _ _ _ h u
  refine ⟨_, c1, ?_⟩
  rw [e, ← List.map_snd_zip c2.ge, List.map_append, List.forall_mem_append, List.foldl_append, List.map_map, List.forall_mem_map, List.foldl_map, List.foldl_map, List.foldl_cons, mvM_eq]
  refine and_assoc.2 (and_left_comm.1 ⟨List.forall_mem_singleton.2 ((ck ..).2), and_comm.1 (.imp_left (congrArg (put _ _ _ _)) ?_)⟩)
  clear e u c1 c2
  generalize m.coins = C, k.ys.zip _ = l, tx.zip ms = l' at *
  induction c4 generalizing C with
  | nil => exact ⟨rfl, nofun⟩
  | cons p _ i =>
    obtain ⟨⟨-, -, p, -⟩, -, -, -, q⟩ := p
    refine ⟨(i _).1.trans ?_, List.forall_mem_cons.2 ⟨by rw [Function.comp, q]; exact (ck ..).2, (i C).2⟩⟩
    rw [List.foldl_cons, Function.comp, mvM_eq, q, form1, ← p]; rfl
end ByteValidator.NodeStrings
