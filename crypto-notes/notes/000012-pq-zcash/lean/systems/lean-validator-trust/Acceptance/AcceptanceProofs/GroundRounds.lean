import Acceptance.AcceptanceProofs.GoodAnswers
import Acceptance.AcceptanceProofs.Goes
import Validator.ValidatorProofs.LedgerBytes
/-! Seven ground rounds. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.SealProver
open TapeTheorems _root_.ByteValidator.Core CallFormat Q.Goes Tables
attribute [local irreducible] H msg col good two frame
/-- Last calls of round i. -/
def Lst (i : ℕ) (p : Pt) : Prop := Let 4 p ∧ ¬ p[1]! < 2 ∧ p[127]! = Fin.ofNat 256 (i + 1)
theorem gb_last {h pre d i z} (e : gb h 4 rQ (pre ++ (d ++ (le 3 0 ++ le 1 (i + 1)))) = some z) (l : 16 < pre.length) (u : d.length = 60) :
    Lst i z.1 ∧ (z.1.drop 64).take 60 = d := by
  have t := gb_tail e roles.2.2.2 l (by simp [u])
  obtain ⟨f, r, c, p, v, w⟩ := gb_abs e roles.2.2.2
  refine ⟨⟨v ▸ rfl, v ▸ (show ¬ (f + 2) % 256 < 2 by have := w.wf; omega), ?_⟩, by rw [t, List.take_left' u]⟩
  rw [show z.1[127]! = (z.1.drop 64)[63]! by simp, t]
  simp [u, le]
variable {T : Tables} (x : Stmt) {i : ℕ}
theorem tries (pe : 1 / 2 ^ 21 ≤ (U Ans).P (good T i ·)) (li : i < 7) (y) {pre : Str} (l : 16 < pre.length ∧ pre.length ≤ 512) : ∀ f n g ms, n + f ≤ 2 ^ 32 →
    (∀ p, Lst i p → g p ≠ none → ∃ m < n, (p.drop 64).take 60 = (H (top x i y m)).take 60 ∧ ∃ u ∈ ms, top x i y m = u.c1) →
    (tryQ T x i y pre f n).Goes (fun p => Inn 4 p ∨ Lst i p) (fun u h _ => ∃ m < 2 ^ 32, ∃ a z, let d := (H (top x i y m)).take 60
      u = some (m, d, a) ∧ gb h 4 rQ (pre ++ (d ++ (le 3 0 ++ le 1 (i + 1)))) = some z ∧ h z.1 = some a ∧ good T i a) (8 * f) g ms ((1 - 1 / 2 ^ 21) ^ f)
  | 0, _, _, _, _, _ => Q.Goes.one.le le_rfl (pow_zero _).ge
  | f + 1, n, g, ms, b, inv => by
    have p0 : (0 : ℝ) ≤ 1 - 1 / 2 ^ 21 := by norm_num
    refine (Q.Goes.call (n := 8 * f + 1) (fun _ => .inl) fun h z gr e => ?_).le (by simp; omega) le_rfl
    obtain ⟨u, v⟩ := gb_last e l.1 (by simp)
    have old := fun p (w : Lst i p) (o : h p ≠ none) => inv p w (gr.2 p (fun t => w.2.1 t.2) ▸ o)
    by_cases c : h z.1 = none
    · refine new (.inr u) c (fun a => ind (¬ good T i a) * (1 - 1 / 2 ^ 21) ^ f) ?_ fun a => ?_
      · rw [Law.E_mul', pow_succ' _ f]
        exact mul_le_mul_of_nonneg_right (((U Ans).P_not _).trans_le (sub_le_sub_left pe _)) (pow_nonneg p0 _)
      split_ifs with o
      · exact (here ⟨n, by omega, a, z, rfl, (Sq.gb' ..).mono (h.le_put _ _) e, Log.put_self c a, o⟩).le le_rfl (by simp only [ind_neg (not_not.2 o), zero_mul, le_rfl])
      · refine (tries pe li y l f (n + 1) _ _ (by omega) fun p w t => ?_).le le_rfl (by simp only [ind_pos o, one_mul, le_rfl])
        by_cases q : z.1 = p
        · exact ⟨n, by omega, q ▸ v, _, List.mem_append_right _ (.head _), rfl⟩
        · obtain ⟨m, r, s, k, t, t'⟩ := old p w (by rwa [Log.put_ne q] at t)
          exact ⟨m, by omega, s, k, List.mem_append_left _ t, t'⟩
    · obtain ⟨m, r, s, k, t, t'⟩ := old _ u c
      refine ask (.inr u) fun a _ _ _ => stl ⟨_, _, ⟨_, List.mem_append_right _ (.head _), rfl⟩, ⟨k, List.mem_append_left _ t, t'⟩, fun q => ?_, v.symm.trans s⟩ (pow_nonneg p0 _)
      have := (ExecLedger.two_inj (by unfold shw; omega) (by unfold shw; omega) q).1
      omega
theorem coins_snoc {a w} : ∀ {l k c}, T.coins k l = some c → T.coin (k + l.length) a = some w → T.coins k (l ++ [a]) = some (c ++ w)
  | [], k, c, h, e => by rw [← Option.some.inj h, List.nil_append, coins, show T.coin k a = _ from e]; simp [coins]
  | b :: l, k, c, h, e => by
    obtain ⟨u, v, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, y, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.cons_append, coins, v, coins_snoc y (by rw [← e, List.length_cons]; congr 1; omega), List.append_assoc]; rfl
theorem upto_succ {a w} (l : i < 7) (e : T.coin i a = some w) : upto T (i + 1) = upto T i + w.length := by
  by_cases c : i = 6
  · subst c; rw [← Option.some.inj e, List.length_flatMap]; simp [places_len, upto]; omega
  · rw [coin_len (by omega) e]; interval_cases i <;> simp [upto] at c ⊢ <;> omega
theorem upto_le {j} (l : j ≤ i) : upto T j ≤ upto T i := (List.take_sublist_take_left l).sum_le_sum fun _ _ => Nat.zero_le _
theorem qs_app {s : Str} (t) : ∀ i, 60 * i ≤ s.length → qs (s ++ t) 0 i = qs s 0 i ∧ (qs s 0 i).length = 64 * i
  | 0, _ => ⟨rfl, rfl⟩
  | i + 1, l => by
    have := qs_app (s := s) t i (by omega)
    rw [qs, qs, this.1, qd, qd, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    exact ⟨rfl, by simp [this.2]; omega⟩
theorem c_congr {b b' : GS} (e : b.key = b'.key ∧ b.po = b'.po ∧ b.pc = b'.pc ∧ b.col = b'.col) : ∀ i, (∀ j ≤ i, b.m j = b'.m j) → b.c x i = b'.c x i
  | 0, _ => by unfold GS.c GS.rt GS.cs; simp only [e]
  | i + 1, h => by rw [GS.c, GS.c, c_congr e i fun j l => h j (by omega), GS.ms, GS.ms, h _ le_rfl]
variable (bit : ℕ → ℕ → ℕ → Bool) (po : ℕ)
theorem sh_top {co : Str} (l : co.length = upto T i) (t no) : (gs T x bit po (co ++ t) no).sh x i 3 = top x i (H ((gs T x bit po co fun _ => 0).sh x i 2)) (no i) := by
  have := c_congr x (b := gs T x bit po (co ++ t) no) (b' := gs T x bit po co fun _ => 0) (by simp only [gs, and_self]) i fun j u =>
    congrArg (fun s => msg T x bit (T.cn s) j) (List.take_append_of_le_length (l ▸ upto_le u))
  simp only [GS.sh, this, top]
  simp only [gs]
  rfl
def RI (T : Tables) (i : ℕ) (s : Str × Str × Str × (ℕ → ℕ)) (h : Log) : Prop := (s.1.length = upto T i ∧ s.2.1.length = 60 * i ∧ s.2.2.1.length = 32 ∧ ∀ j, s.2.2.2 j < 2 ^ 32) ∧
  ∃ (a : ℕ → Ans) (rs : List Rnd) (d : List Pt), (∀ t, rnds h (x.ty ++ (x.nx ++ x.nr)) (s.2.1 ++ t) 0 x.deps i = some (rs, s.2.2.1, d)) ∧ rs.map (·.ans) = (List.range i).map a ∧
    T.coins 0 ((List.range i).map a) = some s.1 ∧ ∀ j < i, good T j (a j) ∧ ∀ t u no, no j = s.2.2.2 j → sl (s.2.1 ++ t) (60 * j) 60 = (H ((gs T x bit po (s.1 ++ u) no).sh x j 3)).take 60
attribute [local irreducible] GS.sh gs tryQ
theorem rounds_goes (k : T.Ok) (nO : T.nO ≤ 160) (lx : (x.ty ++ (x.nx ++ x.nr)).length = 96) {g ms} (nw : New (Let 4) g) : ∀ i ≤ 7,
    (rounds T x bit po i).Goes (fun p => Inn 4 p ∨ ∃ j < i, Lst j p) (fun s h _ => RI x bit po T i s h) (i * 2 ^ 27) g ms (i / 2 ^ 8)
  | 0, _ => (here ⟨⟨rfl, rfl, zero_len _, fun _ => Nat.two_pow_pos 32⟩, default, [], _, fun _ => rfl, rfl, rfl, nofun⟩).le le_rfl (by simp)
  | i + 1, li => by
    refine ((rounds_goes k nO lx nw i (by omega)).bind (n' := 2 ^ 27) (ε' := 1 / 2 ^ 8) (fun _ => .imp_right fun ⟨j, l, e⟩ => ⟨j, by omega, e⟩) (by norm_num) ?_).le (by omega)
      (by push_cast; rw [add_div])
    rintro ⟨co, st, lk, no⟩ h ms gr - ⟨⟨l1, l2, l3, l4⟩, a, rs, d, r1, r2, r3, r4⟩
    dsimp only at *
    have q := fun t => qs_app t i l2.ge
    refine ((tries x (good_law k nO li) li _ (by simp only [List.length_append (as := _ ++ _), List.length_append (as := lk), lx, l3, (q []).2]; omega) (2 ^ 24) 0 h ms (by norm_num)
      fun p w o => absurd ((gr.2 p ?_).trans (nw p w.1)) o).bind (n' := 0) (fun _ => .imp_right fun e => ⟨i, by omega, e⟩) le_rfl ?_).le (by norm_num)
      ((add_zero _).trans_le (Reach.few' 21 8))
    · rintro (t | ⟨j, l, t⟩)
      · exact w.2.1 t.2
      · have := congrArg Fin.val (t.2.2.symm.trans w.2.2)
        simp only [Fin.val_ofNat] at this; omega
    rintro _ h' _ gr' - ⟨m, lm, b, z, rfl, e1, e2, e3⟩
    have e4 := e3
    unfold good at e4
    simp only [Bool.and_eq_true] at e4
    obtain ⟨w, e5⟩ := Option.isSome_iff_exists.1 e4.1.2
    have up : (List.range (i + 1)).map (Function.update a i b) = (List.range i).map a ++ [b] := by
      rw [List.range_succ, List.map_append, List.map_congr_left fun j l => Function.update_of_ne (List.mem_range.1 l).ne _ _]; simp
    have ld : ∀ s, ((H s).take 60).length = 60 := by simp
    refine here ⟨⟨by simp [e5, l1, upto_succ li e5], by simp [l2]; omega, lnk_len _, fun j => by dsimp only [Option.elim]; split <;> simp only [*]⟩, Function.update a i b,
      rs ++ [⟨z.1, z.2 ++ d, b⟩], z.1 :: (z.2 ++ d), fun t => ?_, by simp [up, r2], by rw [up, Option.elim_some, e5]; exact coins_snoc r3 (by simpa using e5), fun j l => ?_⟩ <;>
      simp only [Option.elim_some, List.append_assoc st, List.append_assoc co]
    · rw [rnds, (Sq.rnds' ..).mono gr'.1 (r1 _), Option.bind_some, qs, (q _).1, qd, List.drop_left' l2, List.take_left' (ld _), ← List.append_assoc lk, ← List.append_assoc (_ ++ _), e1,
        Option.bind_some, e2, Option.bind_some, if_pos e4.1.1]
    · by_cases c : j = i
      · subst c
        exact ⟨by rwa [Function.update_self], fun t u n o => by rw [sh_top x bit po l1, o, if_pos rfl, sl, List.drop_left' l2, List.take_left' (ld _)]⟩
      · exact ⟨by rw [Function.update_of_ne c]; exact (r4 j (by omega)).1, fun t u n o => (r4 j (by omega)).2 _ _ n (o.trans (if_neg c))⟩
end ByteValidator.SealProver
