import NodeStrings.Proofs.StringShape
/-! Records and places in the node's strings. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open ExecLedger LedgerBytes
variable {c : Cfg} {net : Net} {g : Log} {ch ch' : Chain}
/-- Closed files are the records of their names. -/
def Recs (c : Cfg) (a : Array FS) (ch : Chain) : Prop := ∀ e F, a[e]? = some F → ∀ f, f < e → F.recs.getD f [] = record f ((ch.file c f).map val).mergeSort
theorem recs_step {s ys b s' k} (I : Inv c g s ch ys) (h : s.step c net g b = some (s', k)) (a : ch.add c b = some ch') (R : Recs c s.files ch) : Recs c s'.files ch' := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨fl, hf, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨l, hv, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  clear h
  have ft : ∀ f ∈ fs, f.t = s.len := (show zs.map (·.f) = fs from (mines_ok I hz).1) ▸ List.forall_mem_map.2 fun y m => ((mines_ok I hz).2 y m).1.2.trans I.len.symm
  have fi : ∀ f, ch'.file c f = ch.file c f ++ if c.era s.len = f then fs.flatMap (·.filed c) else [] := fun f => by
    cases a.symm.trans (add_of hc hu hv ch I.len.symm)
    simp only [Chain.file, List.filter_append, List.flatMap_append]
    split
    exacts [by rw [List.filter_eq_self (l := fs) |>.2 fun m u => by simp [*]], by rw [List.filter_eq_nil_iff (l := fs) |>.2 fun m u => by simp [*]]; rfl]
  have sz := I.files.1
  rw [← I.len] at sz
  have old : Recs c s.files ch' := fun e F x f u => by
    have := (Array.getElem?_eq_some_iff.1 x).1
    rw [fi, if_neg (by omega), List.append_nil]; exact R e F x f u
  show Recs c fl ch'
  rw [shut] at hf
  split_ifs at hf with w
  · obtain ⟨G, y, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨F0, z, y⟩ := B.1 y; obtain ⟨_, -, y⟩ := B.1 y; obtain ⟨_, -, y⟩ := B.1 y
    rw [Array.back?_eq_getElem?, show s.files.size - 1 = c.era s.len by omega] at z
    have n := (I.files.2 _ _ z).len
    intro e F x f u
    rw [Array.getElem?_push] at x
    split_ifs at x with v
    · cases x
      rw [(add_eq y).1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show f < c.era s.len + 1 by omega) with q | rfl
      · rw [List.getD_append _ _ _ _ (n ▸ q)]; exact old _ _ z f q
      · rw [List.getD_append_right _ _ _ _ n.le, n, Nat.sub_self, fi, if_pos rfl, List.reverse_cons, List.flatten_concat, I.cur, I.len]; rfl
    · exact old e F x f u
  · cases hf; exact old
theorem recs_run (ok : c.Ok) : ∀ (bs) {s ch ys s' ks}, Inv c g s ch ys → Recs c s.files ch → LS.run c net g s bs = some (s', ks) →
    bs.foldlM (Chain.add c) ch = some ch' → Recs c s'.files ch'
  | [], _, _, _, _, _, _, R, h, e => by cases h; cases e; exact R
  | b :: bs, _, _, _, _, _, I, R, h, e => by
    obtain ⟨⟨_, _⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨_, _⟩, u, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨_, x, -, y, -⟩ := ExecLedger.step_ok ok I a
    rw [List.foldlM_cons, x] at e
    exact recs_run ok bs y (recs_step I a x R) u e
theorem files_fold {a0 : Array FS} {F0} (b : a0.back? = some F0) : ∀ (N : List Str) {a}, N.foldrM (fileD g) a0 = some a →
    a.size = a0.size + N.length ∧ ∃ F, a.back? = some F ∧ F.recs = F0.recs ++ N.reverse.map (·.drop 53)
  | [], _, h => by cases h; exact ⟨rfl, _, b, by simp⟩
  | e :: N, _, h => by
    obtain ⟨_, u, h⟩ := Option.bind_eq_some_iff.1 (List.foldrM_cons.symm.trans h)
    obtain ⟨s, F, x, y⟩ := files_fold b N u
    obtain ⟨G, z, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [x] at z
    exact ⟨by simp [s, Nat.add_assoc], G, Array.back?_push, by rw [(add_eq z).1, y]; simp [dat]⟩
/-- The strings of kind 5, oldest first, hold the records. -/
theorem recs_of {bs s ks} {N : List Str} (h : ledgerV c net g bs = some (s, ks)) (p : parse c bs = some ch) (u : (files0 c g).bind (N.foldrM (fileD g)) = some s.files) :
    N.length = min (c.era ch.len) 1023 ∧ ∀ e, e < min (c.era ch.len) 1023 →
      (N.reverse.getD e []).drop 53 = record e ((ch.file c e).map val).mergeSort := by
  obtain ⟨-, _, q, -, I, -⟩ := all_ok h
  cases q.symm.trans p
  obtain ⟨s0, a, b⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ok, J⟩ := init_ok a
  have z : s0.files.size = 1 := J.files.1.trans (by simp [Cfg.era])
  have R := recs_run ok bs J (fun e F x f u => by have := (Array.getElem?_eq_some_iff.1 x).1; omega) b p
  rw [show files0 c g = some s0.files by
    simp only [LS.init, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at a; obtain ⟨-, -, _, a, rfl⟩ := a; exact a] at u
  have y := Array.getElem?_eq_getElem (xs := s0.files) (i := s0.files.size - 1) (by omega)
  obtain ⟨n, F, x, r⟩ := files_fold (Array.back?_eq_getElem?.trans y) N u
  have l := (J.files.2 _ _ y).len
  have sz := I.files.1
  refine ⟨by omega, fun e w => ?_⟩
  rw [← R _ F (Array.back?_eq_getElem?.symm.trans x) e (by omega), r, List.getD_append_right _ _ _ _ (by omega), l, show s0.files.size - 1 = 0 by omega]
  exact (List.getD_map _ [] (List.drop 53)).symm
theorem rec_eq (f) : let x := (ch.file c f).length / 3 / 2 ^ 19 + 1; let t := tn 25 (H ∘ ch.flc c f)
    (record f ((ch.file c f).map val).mergeSort).take (137 + 64 * x) = le 4 f ++ [1, 19] ++ le 2 x ++ zero 64 ++ t 28 0 ++ (List.range x).flatMap (t 19) := by
  intro x t
  have u : ∀ n ≤ 28, ups 25 (padT.getD · []) (fls (((ch.file c f).map val).mergeSort.length / 3 + 1) (0 :: ((ch.file c f).map val).mergeSort)) n =
      (List.range ((ch.file c f).length / 3 / 2 ^ n + 1)).map (t n) := fun n l => List.ext_getElem (by rw [ups_size _ _ (fls_size ..)]; simp) fun i _ _ => by
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem, ups_get _ n fun h l => by rw [padT_get (by omega), padT_get (by omega), padN]]
    exact congrArg (tn 25 · n i) (funext fun j => by rw [padT_get (by omega)]; exact fls_get _ _ j (by simp; omega))
  have w : ∀ n i, (t (n + 1) i).length = 64 := fun _ _ => H_len _
  have z : ∀ (p : ℕ → Str) l a n, (List.range n).foldl (fun x h => up 25 (a + h) (p (a + h)) x) (ups 25 p l a) = ups 25 p l (a + n) := fun p l a n => by
    induction n with | zero => rfl | succ _ i => rw [List.range_succ, List.foldl_concat, i]; rfl
  simp only [record]
  rw [z (padT.getD · []), u (19 + 9) le_rfl, u 19 (by decide)]
  clear_value t
  as_aux_lemma =>
    rw [List.range_succ_eq_map (n := _ / 2 ^ (19 + 9)), List.map_cons, List.flatten_cons, zf, ← List.append_assoc (zero 64),
      List.append_assoc (_ ++ t _ 0), List.take_left' (i := 128) (by simp [w 27, zero]), List.take_of_length_le (by simp [w 27, w 18, zero, Function.comp_def, x]; omega)]
    simp only [List.length_map, List.length_range, List.flatMap_def, List.append_assoc, x]
theorem flat_at {w} (r : Str) : ∀ (l : List Str) i, (∀ y ∈ l, y.length = w) → i < l.length → ((l.flatten ++ r).drop (w * i)).take w = l.getD i []
  | a :: l, 0, h, _ => by rw [List.flatten_cons, List.append_assoc]; exact List.take_left' (h a (.head _))
  | a :: l, i + 1, h, u => by
    rw [List.flatten_cons, List.append_assoc, show w * (i + 1) = a.length + w * i by rw [h a (.head _)]; ring, List.drop_length_add_append]
    exact flat_at r l i (fun y m => h y (.tail _ m)) (Nat.lt_of_succ_lt_succ u)
theorem edge_at {lf} : ∀ {fr h t} j, Edge lf h t fr → j < fr.length → t.testBit j → fr.getD j [] = tn 23 lf (h + j) (t / 2 ^ j - 1)
  | _ :: _, _, _, 0, e, _, b => by simpa using e.1 (by simpa using b)
  | _ :: _, h, t, j + 1, e, l, b => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.add_assoc, Nat.add_right_comm]
    exact edge_at j e.2 (Nat.lt_of_succ_lt_succ l) (Nat.testBit_succ .. ▸ b)
end ByteValidator.NodeStrings
