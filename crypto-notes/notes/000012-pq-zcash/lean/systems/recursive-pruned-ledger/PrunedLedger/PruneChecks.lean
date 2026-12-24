import PrunedLedger.Pruning
import PrunedLedger.LiftsAnchors
import Ledger.PruningTheorem
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {ch : Chain}
theorem an_congr {c c' : Chain} {k} (e : c.take k = c'.take k) :
    ∀ ℓ ≤ k, ancs T H c ℓ = ancs T H c' ℓ ∧ an T H c ℓ = an T H c' ℓ := by
  have t : ∀ ℓ ≤ k, ancs T H c ℓ = ancs T H c' ℓ → an T H c ℓ = an T H c' ℓ := fun ℓ l a => by
    have := congrArg (List.take ℓ) e; rw [List.take_take, List.take_take, min_eq_left l] at this
    rw [an, an, a, this]
  intro ℓ; induction ℓ with
  | zero => exact fun l => ⟨rfl, t 0 l rfl⟩
  | succ ℓ ih => exact fun l => have a := congrArg₂ (· ++ [·]) (ih (by omega)).1 (ih (by omega)).2; ⟨a, t _ l a⟩
theorem an_app (c' : Chain) {ℓ} (l : ℓ ≤ ch.length) :
    ancs T H (ch ++ c') ℓ = ancs T H ch ℓ ∧ an T H (ch ++ c') ℓ = an T H ch ℓ := an_congr (by simp) ℓ l
theorem ofEp_snoc (as a e) : ofEp T (as ++ [a]) e = ofEp T as e ++ if ep T.P as.length = e then [a] else [] := by
  simp only [ofEp, List.zipIdx_append, List.filter_append, List.map_append]
  by_cases h : ep T.P as.length = e <;> simp [h]
theorem cur_eq {h d} {l : List Nat} (c : l.length ≤ 2 ^ d) : (if l.length < 2 ^ d then
    froot h l.length (front h (d + 1) l).tail else (front h (d + 1) l).headD 0) = tree h d l := by
  rw [front]; split
  · exact froot_front d l ‹_›
  · rw [List.take_of_length_le c]; rfl
theorem prune_step (hT : T.Ok) (b) (hl : ch.length + 1 < 2 ^ T.P.d') :
    summary T H (ch ++ [b]) = step T H (summary T H ch) b := by
  have s : PrunedLedger.summary T.P H (ch ++ [b]) = PrunedLedger.step T.P H (PrunedLedger.summary T.P H ch) b :=
    PrunedLedger.pruned_step (P := T.at 0) (hT.at 0) ch b hl
  obtain ⟨e1, e2, e3, e4⟩ : ep T.P (ch.length + 1) ≤ ch.length / T.P.E ∧ ch.length / T.P.E ≤ (ch.length + 1) / T.P.E ∧
    _ ∧ (ep T.P (ch.length + 1) ≠ ep T.P ch.length → ep T.P (ch.length + 1) = ep T.P ch.length + 1 ∧ _) :=
    ep_step (hT.at 0) ch.length
  have e5 : ch.length / T.P.E ≤ ch.length := Nat.div_le_self _ _
  have as : ancs T H (ch ++ [b]) (ch.length + 1) = ancs T H ch (ch.length + 1) :=
    congrArg₂ (· ++ [·]) (an_app _ le_rfl).1 (an_app _ le_rfl).2
  have cap : ∀ c ℓ e, (ofEp T (ancs T H c ℓ) e).length ≤ 2 ^ (T.lg + 1) := fun c ℓ e => by
    rw [ancs_eq, ofEp_map, List.length_map]; exact ep_cap hT ℓ _
  have new : ep T.P (ch.length + 1) ≠ ep T.P ch.length → ofEp T (ancs T H ch (ch.length + 1)) (ep T.P (ch.length + 1)) = [] :=
    fun t => by
      rw [ancs_eq, ofEp_map, List.filter_eq_nil_iff.2 fun i m => ?_]; rfl
      have : ep T.P i ≤ ep T.P ch.length := Nat.div_le_div_right (by have := List.mem_range.1 m; omega)
      have := e4 t; simp; omega
  have r1 : froot (H .nd) (ch.length + 1) (PrunedLedger.summary T.P H (ch ++ [b])).fr = rt T.P H (ch ++ [b]) := by
    rw [rt, forest, ← froot_front _ _ (by simpa using hl)]; simp [PrunedLedger.summary]
  have r2 : froot (H .hn) (ep T.P (ch.length + 1)) (PrunedLedger.summary T.P H (ch ++ [b])).fh = hist T.P H (ch ++ [b]) := by
    rw [hist, forest, ← froot_front _ _ (by simp [files]; omega)]; simp [PrunedLedger.summary, files]
  rw [s] at r1 r2
  have a2 : ancs T H (ch ++ [b]) (ch.length + 1 + 1) = ancs T H ch (ch.length + 1) ++ [an T H (ch ++ [b]) (ch.length + 1)] :=
    congrArg (· ++ [_]) as
  have c2 := cap (ch ++ [b]) (ch.length + 1 + 1) (ep T.P (ch.length + 1))
  have pw : 2 ^ (T.lg + 1) < 2 ^ (T.lg + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have cu := cur_eq (h := H .spn) (cap ch (ch.length + 1) (ep T.P ch.length))
  have ne : ancs T H ch (ch.length + 1) ≠ [] := by simp [ancs]
  generalize ha : an T H (ch ++ [b]) (ch.length + 1) = a at *
  have ha' := ha
  rw [an, as, span, if_neg ne, List.take_of_length_le (by simp), ← r1, ← r2, spanArgs, ancs_len] at ha'
  rw [a2, ofEp_snoc, ancs_len, if_pos rfl, List.length_append, List.length_singleton] at c2
  have an' : (((List.range (ch.length + 1 + 1)).filter fun ℓ => (ch.length + 1) / T.P.E ≤ ep T.P ℓ + 1).map
        fun ℓ => (ℓ, an T H (ch ++ [b]) ℓ)) = List.filter (fun a => (ch.length + 1) / T.P.E ≤ ep T.P a.1 + 1)
      ((((List.range (ch.length + 1)).filter fun ℓ => ch.length / T.P.E ≤ ep T.P ℓ + 1).map
        fun ℓ => (ℓ, an T H ch ℓ)) ++ [(ch.length + 1, a)]) := by
    rw [List.range_succ (n := ch.length + 1), List.filter_append, List.map_append, List.filter_append,
      List.filter_map, List.filter_filter]
    congr 1
    · rw [List.filter_congr (q := fun ℓ => decide ((ch.length + 1) / T.P.E ≤ ep T.P ℓ + 1)) (l := List.range (ch.length + 1))
        (p := fun a => _ && _) fun l _ => by simp; omega]
      exact List.map_congr_left fun l hl => by
        rw [(an_app _ (by have := List.mem_range.1 (List.mem_filter.1 hl).1; omega)).2]
    · simp only [List.filter_cons, List.filter_nil]; split
      · simp [ha]
      · rfl
  have pl : pool (ch ++ [b]) = pool ch - (b.map fun Y => Y.eff.vb + (Y.fee : Int)).sum := by
    simp [pool, forms_snoc', Function.comp_def]; omega
  simp only [summary, List.length_append, List.length_singleton, s, an', a2, ofEp_snoc, ancs_len, if_true, pl]
  by_cases t : ep T.P (ch.length + 1) = ep T.P ch.length
  · rw [t] at c2
    have p := push_front (h := H .spn) a (T.lg + 2) _ (c2.trans_lt pw)
    have q : ∀ l : List Nat, (if ep T.P ch.length = 0 then 0 else tree (H .spn) (T.lg + 1)
        (l ++ if ep T.P ch.length = ep T.P ch.length - 1 then [a] else [])) =
        if ep T.P ch.length = 0 then 0 else tree (H .spn) (T.lg + 1) l := fun l => by
      split; rfl; rw [if_neg (by omega), List.append_nil]
    simp only [step, PrunedLedger.step, PrunedLedger.summary, t, q, cu, ne_eq, not_true, if_false, if_true] at ha' ⊢
    rw [ha', p]
  · have p := push_front (h := H .spn) a (T.lg + 2) [] (by simp)
    have u := (e4 t).1
    rw [front_nil] at p
    simp only [step, PrunedLedger.step, PrunedLedger.summary, t, cu, ne_eq, not_false_eq_true, if_false, if_true, new t,
      show ep T.P (ch.length + 1) - 1 = ep T.P ch.length by omega, show ep T.P (ch.length + 1) ≠ 0 by omega,
      List.append_nil, tree_nil', List.length_nil] at ha' p ⊢
    rw [ha', p]
theorem look_map (f : Nat → Nat) {ℓ} : ∀ {l : List Nat}, ℓ ∈ l → (l.map fun i => (i, f i)).lookup ℓ = some (f ℓ)
  | i :: l, m => by
    by_cases e : ℓ = i
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, look_map f ((List.mem_cons.1 m).resolve_left e)]
theorem named_congr {a a' b h} (e : ∀ Y ∈ b, Entry T h Y) (c : ∀ Y, N2 T.P h Y → a Y.ℓ = a' Y.ℓ) : named a b = named a' b :=
  List.map_congr_left fun Y m => have m := List.mem_filter.1 m
    c Y ((e Y m.1).resolve_left fun z => of_decide_eq_true m.2 z.1).2.1
theorem prune_check {t} (b) (v : Valid T H t ch) : Valid T H t (ch ++ [b]) ↔ check T t (summary T H ch) b := by
  obtain ⟨v1, v4, v⟩ := v
  have r : (∀ Y ∈ b, Entry T ch.length Y) → (N4 T.P (ch ++ [b]) ↔ run4 (ch.length / T.P.E) (PrunedLedger.summary T.P H ch).F0
      (PrunedLedger.summary T.P H ch).F1 (blockActs (ch.length / T.P.E) b)) := fun n => by
    rw [run4_iff _ (shown T.P ch), N4, shown_snoc', List.pairwise_append, and_iff_right v4]
    · intro f w hf; rw [← mem_F']; simp only [PrunedLedger.summary]; split
      · rw [‹f = _›]
      · split
        · rw [if_neg (by omega), show ch.length / T.P.E - 1 = f by omega]
        · rw [F_late _ (by omega)]
    · intro a ha
      simp only [blockActs, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨Y, hY, p, m, rfl⟩ := ha
      exact ⟨rfl, ((n Y hY).resolve_left fun z => by rw [z.2] at m; cases m).2.1.2.1⟩
  have k : (∀ Y ∈ b, Entry T ch.length Y) → named (an T H (ch ++ [b])) b =
      named (fun ℓ => ((summary T H ch).ans.lookup ℓ).getD 0) b := fun n => named_congr n fun Y c => by
    rw [(an_app _ c.1).2]
    exact (congrArg (·.getD 0) (look_map (an T H ch) (ℓ := Y.ℓ) ((List.mem_filter (p := fun ℓ => decide (ch.length / T.P.E ≤ ep T.P ℓ + 1))).2 ⟨List.mem_range.2 (Nat.lt_succ_of_le c.1),
      decide_eq_true (c.2.1.trans (Nat.succ_le_succ c.2.2))⟩))).symm
  simp only [Valid, List.zipIdx_append, List.forall_mem_append, List.zipIdx_singleton, List.forall_mem_singleton,
    List.length_append, List.length_singleton, Nat.zero_add, List.take_left']
  refine ⟨fun ⟨a1, a2, _, a3, a4, a5⟩ => ⟨a1, a3, a4, k a4 ▸ a5, (r a4).1 a2⟩,
    fun ⟨a1, a3, a4, a5, a2⟩ => ⟨a1, (r a4).2 a2, fun x m => ?_, a3, a4, k a4 ▸ a5⟩⟩
  have l := List.snd_lt_of_mem_zipIdx m
  obtain ⟨c1, c2, c3⟩ := v x m
  refine ⟨c1, c2, ?_⟩
  rwa [List.take_append_of_le_length (by omega), named_congr c2 fun Y c => (an_app _ (by have := c.1; omega)).2]
theorem prune_size (hT : T.Ok) {t r} (v : Valid T H t ch) (m : r ∈ T.rows) (mx : ∀ r' ∈ T.rows, r'.ν ≤ r.ν) :
    let s := summary T H ch; s.F0.length + s.F1.length ≤ (2 * T.P.E - 1) * r.ν ∧ s.ans.length ≤ 2 * T.P.E ∧
      s.fr.length + s.fh.length = 2 * T.P.d' ∧ s.fs.length = T.lg + 2 := by
  obtain ⟨a, b, c⟩ := PrunedLedger.pruned_size (H := H) (hT.par r m) ch fun b hb => by
    obtain ⟨i, hi⟩ := mem_zip 0 hb; exact (v.2.2 _ hi).1.trans (mx _ (hT.row i).1)
  refine ⟨a, ?_, c, front_len ..⟩
  simp only [summary, PrunedLedger.summary, List.length_map] at b ⊢; exact b
end PrunedLedger.M
