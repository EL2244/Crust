import Validator.ValidatorProofs.ClearSide
import Validator.ValidatorProofs.Led
/-! The finder's public list is short, and so are the claims that it needs. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
namespace ExecLedger
theorem fiber {α : Type} (k w : α → ℕ) (n) : ∀ l : List α, ∑ t ∈ range n, ((l.filter (k · = t)).map w).sum ≤ (l.map w).sum
  | [] => by simp
  | a :: l => by
    have : ∀ t, (((a :: l).filter (k · = t)).map w).sum = (if k a = t then w a else 0) + ((l.filter (k · = t)).map w).sum := fun t => by
      by_cases h : k a = t <;> simp [h]
    have := fiber k w n l
    simp only [*, sum_add_distrib, sum_ite_eq, List.map_cons, List.sum_cons]
    split_ifs <;> omega
theorem len_flat {α β : Type} {l : List α} {f : α → List β} {w : α → ℕ} (h : ∀ a ∈ l, (f a).length ≤ w a) : (l.flatMap f).length ≤ (l.map w).sum :=
  List.length_flatMap.trans_le (List.sum_le_sum h)
theorem len_const {α β : Type} {l : List α} {f : α → List β} {w : ℕ} (h : ∀ a ∈ l, (f a).length ≤ w) : (l.flatMap f).length ≤ l.length * w :=
  (len_flat h).trans_eq (by simp)
def nd (t : ℕ) (lf : ℕ → Str) (d p : ℕ) : Str := two t (d + 1) (tn t lf d (2 * p)) (tn t lf d (2 * p + 1))
theorem nd_eq {t lf lf' d p p'} (h : ∀ i < 2 ^ (d + 1), lf (p * 2 ^ (d + 1) + i) = lf' (p' * 2 ^ (d + 1) + i)) : nd t lf d p = nd t lf' d p' := by
  have e : ∀ p i, (2 * p + 1) * 2 ^ d + i = p * 2 ^ (d + 1) + (2 ^ d + i) ∧ 2 * p * 2 ^ d + i = p * 2 ^ (d + 1) + i := fun p i => ⟨by ring, by ring⟩
  rw [nd, nd, tn_shift d (2 * p) (2 * p') fun i l => by rw [(e _ _).2, (e _ _).2]; exact h i (by omega),
    tn_shift d (2 * p + 1) (2 * p' + 1) fun i l => by rw [(e _ _).1, (e _ _).1]; exact h _ (by omega)]
variable {c : Cfg} {ch : Chain} {ys}
def spots (c : Cfg) (ch : Chain) : List ℕ := (List.range ch.len).flatMap fun t => (List.range (ch.born c t).length).map (t * 2 ^ 15 + ·)
theorem tree_mem {l} (h : l ≤ ch.len) (d p) : nd 23 (ch.leaf c l) d p = nd 23 (fun _ => zero 64) d 0 ∨ p = l * 2 ^ 15 / 2 ^ (d + 1) ∨
    ∃ q ∈ spots c ch, nd 23 (ch.leaf c ch.len) d (q / 2 ^ (d + 1)) = nd 23 (ch.leaf c l) d p := by
  refine or_iff_not_imp_left.2 fun n => or_iff_not_imp_left.2 fun m => ?_
  obtain ⟨i, u, v⟩ : ∃ i < 2 ^ (d + 1), ch.leaf c l (p * 2 ^ (d + 1) + i) ≠ zero 64 := by_contra fun x => n (nd_eq (by simpa using x))
  have k : ∀ l q, ch.leaf c l q = if q / 2 ^ 15 < l then ((ch.born c (q / 2 ^ 15)).map (wd · (c.era (q / 2 ^ 15)))).getD (q % 2 ^ 15) (zero 64) else zero 64 :=
    fun l q => (congrArg _ (Nat.div_add_mod' q _).symm).trans (leaf_at _ _ (Nat.mod_lt _ (by omega)))
  have dv : ∀ i < 2 ^ (d + 1), (p * 2 ^ (d + 1) + i) / 2 ^ (d + 1) = p := fun i u => by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt u]; rfl
  rw [k] at v
  split_ifs at v with w
  · have lt : p < l * 2 ^ 15 / 2 ^ (d + 1) := lt_of_le_of_ne ((dv i u).symm.trans_le (Nat.div_le_div_right (by omega))) m
    refine ⟨p * 2 ^ (d + 1) + i, List.mem_flatMap.2 ⟨_, List.mem_range.2 (w.trans_le h), List.mem_map.2 ⟨_, List.mem_range.2 (by_contra fun x =>
      v (List.getD_eq_default _ _ (by simpa using x))), Nat.div_add_mod' _ _⟩⟩, (dv i u).symm ▸ nd_eq fun j x => ?_⟩
    have : p * 2 ^ (d + 1) + j < l * 2 ^ 15 := Nat.lt_of_div_lt_div ((dv j x).trans_lt lt)
    rw [k, k, if_pos (by omega), if_pos (by omega)]
  · exact absurd rfl v
theorem file_mem (V : Valid c ch ys) (f j) : ∃ f' < 1024, ∃ j' < (ch.file c f').length + 2, ch.flc c f j = ch.flc c f' j' ∧
    ∀ d, nd 25 (H ∘ ch.flc c f) d j = nd 25 (H ∘ ch.flc c f') d j' := by
  have z : ∀ f, 1023 ≤ f → ch.file c f = [] := fun f l => by
    rw [Chain.file, (List.filter_eq_nil_iff (l := ch.forms)).2 fun x m => by have := (V.each x m).1.time; simp; omega]; rfl
  have e : ch.flc c f = ch.flc c (min f 1023) := funext fun j => by
    rcases le_total f 1023 with h | h
    exacts [by rw [min_eq_left h], by simp only [Chain.flc, Chain.key, min_eq_right h, z f h, z 1023 le_rfl]]
  rw [e]
  generalize h : min f 1023 = f'
  refine ⟨f', by omega, min j ((ch.file c f').length + 1), by omega, ?_⟩
  rcases le_total j ((ch.file c f').length + 1) with u | u
  · rw [min_eq_left u]; exact ⟨rfl, fun _ => rfl⟩
  · have k : ∀ j, (ch.file c f').length < j → ch.key c f' j = le 32 (2 ^ 256 - 1) := fun j l => by rw [Chain.key, List.getD_eq_default _ _ (by simp; omega)]
    rw [min_eq_right u]
    exact ⟨by simp (disch := omega) only [Chain.flc, k], fun d => by simp (disch := omega) only [nd, pad_eq]⟩
theorem pub_list (V : Valid c ch ys) (cl : List Note) : ∃ L : List Str, L.length ≤ 105 * (ch.mints.length + (ch.forms.map (·.n)).sum) +
    (ch.moves.flatMap (·.2.calls)).length + 2 ^ 13 * (cl.length + 6) ∧ ∀ s, ch.Pub c cl s → s ∈ L := by
  let A := (List.range 40).flatMap fun d => nd 23 (fun _ => zero 64) d 0 :: (ch.forms.map (fun x => nd 23 (ch.leaf c x.l) d (x.l * 2 ^ 15 / 2 ^ (d + 1))) ++
    (spots c ch).map fun q => nd 23 (ch.leaf c ch.len) d (q / 2 ^ (d + 1)))
  let B := (List.range 1024).flatMap fun f => (List.range ((ch.file c f).length + 2)).flatMap fun j => ch.flc c f j :: (List.range 19).map (nd 25 (H ∘ ch.flc c f) · j)
  let C := ch.mints.flatMap fun m => [m.alc, m.call c]
  let D := ch.forms.flatMap fun x => (List.range (x.n / 2 + 1)).flatMap fun g => [x.Ac, x.alc g, cmc c [] ((H (x.alc g)).take 32) 1 0,
    dmc c (zero 32) (c.ix x.l), two 12 0 (H (dmc c (zero 32) (c.ix x.l))) []]
  let E := cl.flatMap fun o => (List.range 1024).flatMap fun f => [o.nkc c, o.pkc c, o.owc c, o.call c, o.yc c f, two 12 0 (H (o.yc c f)) []]
  have ok := fun x m => (V.each x m).1
  refine ⟨A ++ B ++ C ++ D ++ ch.moves.flatMap (·.2.calls) ++ E, ?_, fun s h => ?_⟩
  · have s : (spots c ch).length ≤ ch.mints.length + (ch.forms.map (·.n)).sum := by
      refine (len_flat (w := fun t => ((ch.mints.filter (·.t + c.delay = t)).map fun _ => 1).sum + ((ch.forms.filter (·.t = t)).map (·.n)).sum) fun t _ => ?_).trans ?_
      · simp only [List.length_map, List.length_range, Chain.born, List.length_append]
        exact add_le_add (by simp) (len_flat fun x m => (ok x (List.mem_filter.1 m).1).len.2.1.le)
      · rw [sum_range, sum_add_distrib]; exact add_le_add ((fiber _ _ _ _).trans_eq (by simp)) (fiber _ _ _ _)
    have n : ch.forms.length ≤ (ch.forms.map (·.n)).sum := by simpa using List.sum_le_sum (f := fun _ => 1) fun x m => (ok x m).nums.2.2.2.1.trans' one_le_two
    have a : A.length ≤ _ := len_const (w := ch.forms.length + (spots c ch).length + 1) fun _ _ => by simp
    have b : B.length ≤ _ := len_flat (w := fun f => (((ch.forms.filter (c.era ·.t = f)).map (·.n)).sum + 2) * 20) fun f _ => (len_const (w := 20) fun _ _ => by simp).trans
      (Nat.mul_le_mul_right _ (List.length_range.trans_le (Nat.add_le_add_right (len_flat fun _ _ => List.length_take_le _ _) 2)))
    have b' : ∑ f ∈ range 1024, ((ch.forms.filter (c.era ·.t = f)).map (·.n)).sum ≤ (ch.forms.map (·.n)).sum := fiber (fun x : Form => c.era x.t) _ _ _
    rw [sum_range, ← sum_mul, sum_add_distrib, sum_const, card_range, smul_eq_mul] at b
    have d : C.length ≤ _ := len_const (w := 2) fun _ _ => le_rfl
    have e : D.length ≤ _ := len_flat (w := fun x => x.n * 5) fun x m => (len_const (w := 5) fun _ _ => le_rfl).trans (by have := (ok x m).nums; simp; omega)
    have f : E.length ≤ _ := len_const (w := 1024 * 6) fun _ _ => (len_const (w := 6) fun _ _ => le_rfl).trans_eq (by rw [List.length_range])
    replace e : _ ≤ (ch.forms.map (·.n)).sum * 5 := e.trans_eq (List.sum_map_mul_right ..)
    simp only [List.length_append, List.length_range] at *
    omega
  · simp only [List.mem_append]
    have r := @List.mem_range; have q := @List.mem_flatMap
    cases h with
    | @tree x d p m l =>
      refine .inl (.inl (.inl (.inl (.inl (q.2 ⟨d, r.2 l, List.mem_cons.2 ((tree_mem ((ok x m).time.1.trans (V.each x m).2.le) d p).imp_right fun u => ?_)⟩)))))
      exact List.mem_append.2 (u.imp (fun e => List.mem_map.2 ⟨x, m, by rw [e]; rfl⟩) List.mem_map.2)
    | @fl f j =>
      obtain ⟨f', a, j', b, e, -⟩ := file_mem V f j
      exact .inl (.inl (.inl (.inl (.inr (q.2 ⟨f', r.2 a, q.2 ⟨j', r.2 b, e ▸ .head _⟩⟩)))))
    | @fn f d j l =>
      obtain ⟨f', a, j', b, -, e⟩ := file_mem V f j
      exact .inl (.inl (.inl (.inl (.inr (q.2 ⟨f', r.2 a, q.2 ⟨j', r.2 b, .tail _ (List.mem_map.2 ⟨d, r.2 l, (e d).symm⟩)⟩⟩)))))
    | mint a b => exact .inl (.inl (.inl (.inr (q.2 ⟨_, a, b⟩))))
    | form a l b => exact .inl (.inl (.inr (q.2 ⟨_, a, q.2 ⟨_, r.2 (Nat.lt_succ_of_le l), b⟩⟩)))
    | move a b => exact .inl (.inr (q.2 ⟨_, a, b⟩))
    | note a l b => exact .inr (q.2 ⟨_, a, q.2 ⟨_, r.2 l, b⟩⟩)
theorem cut_claims (V : Valid c ch ys) {cl : List Note} (fit : ∀ o ∈ cl, o.Fits) (h : ch.Sup c cl ∨ ch.Dbl c cl) : ∃ cl' ⊆ cl,
    cl'.length ≤ ch.mints.length + (ch.forms.map (·.n)).sum + 1 ∧ (ch.Sup c cl' ∨ ch.Dbl c cl' ∨ Pair (·.take 62) (ch.Pub c cl')) := by
  rcases h with h | ⟨o, m, h⟩ | h
  · generalize e : ch.mints.length + (ch.forms.map (·.n)).sum = a
    rcases le_or_gt cl.length a with l | l
    · exact ⟨cl, fun _ => id, by omega, .inl h⟩
    · refine ⟨cl.take (a + 1), List.take_subset _ _, List.length_take_le _ _, .inr (.inr (by_contra fun n => ?_))⟩
      have k : ∀ o ∈ cl.take (a + 1), Has c (ch.Pub c (cl.take (a + 1))) o := fun o m =>
        ⟨fit o (List.mem_of_mem_take m), fun s u => .note (f := 0) m (by omega) (List.mem_of_mem_take (i := 4) u)⟩
      have := (((h.1.sublist (List.take_sublist (a + 1) _)).map_on fun o m o' m' => note_eq (no_of n) (k o m) (k o' m')).subperm
        (l₂ := ch.mints.map (·.cm c) ++ ch.forms.flatMap (·.cms)) (List.forall_mem_map.2 fun o m => by
          obtain ⟨t, -, u, -⟩ := h.2.1 o (List.mem_of_mem_take m)
          exact List.mem_append.2 ((List.mem_append.1 u).imp (List.map_subset _ (List.filter_subset_self _) ·) fun u =>
            (List.mem_flatMap.1 u).elim fun x v => List.mem_flatMap.2 ⟨x, (List.mem_filter.1 v.1).1, v.2⟩))).length_le
      have w : (ch.forms.flatMap (·.cms)).length ≤ (ch.forms.map (·.n)).sum := len_flat fun x m => (V.each x m).1.len.2.1.le
      simp only [List.length_map, List.length_take, List.length_append] at this
      omega
  · exact ⟨[o], by simpa using m, by simp, .inr (.inl (.inl ⟨o, .head _, h⟩))⟩
  · exact ⟨[], nofun, by simp, .inr (.inl (.inr h))⟩
end ExecLedger
/-- The ledger's part of Always. -/
theorem ledgerV_always {c net g bs s ks} (h : ledgerV c net g bs = some (s, ks)) : ∃ ch ∈ parse c bs, (∃ u ∈ ch.purse,
    u + ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ) ≤ ∑ i ∈ range bs.length, (c.br i).sub) ∧
    ∀ cl : List Note, let a := ch.mints.length + (ch.forms.map (·.n)).sum
    (∃ L : List Str, L.length ≤ 105 * a + (ch.moves.flatMap (·.2.calls)).length + 2 ^ 13 * (cl.length + 6) ∧ ∀ s, ch.Pub c cl s → s ∈ L) ∧
    ((∀ o ∈ cl, o.Fits) → ch.Sup c cl ∨ ch.Dbl c cl → ∃ cl' ⊆ cl, cl'.length ≤ a + 1 ∧ (ch.Sup c cl' ∨ ch.Dbl c cl' ∨ Pair (·.take 62) (ch.Pub c cl'))) := by
  obtain ⟨ch, p, b⟩ := ledgerV_backed h
  obtain ⟨_, e, -, v⟩ := (ledgerV_ok _ _ _ _ _ _ h).1
  cases e.symm.trans p
  exact ⟨_, p, b, fun cl => ⟨ExecLedger.pub_list v cl, ExecLedger.cut_claims v⟩⟩
end ByteValidator
#print axioms ByteValidator.ledgerV_always
