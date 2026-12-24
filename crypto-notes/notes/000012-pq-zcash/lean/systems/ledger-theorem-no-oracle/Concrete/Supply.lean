import Concrete.Rules
import Concrete.Grinding
/-! The supply game at row 112 S on TurboSHAKE256. The adversary proves the two honest transactions, then tries the
withdrawal with an empty column, and adds it to the ledger if the verifier skips its test. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512
namespace TapeTheorems.Concrete
open Ledger TurboShake
attribute [local irreducible] TurboShake.hash

theorem bytes_length (n : ℕ) : ∀ x, (bytes n x).length = n := by induction n <;> simp [bytes, *]
theorem words_inj : ∀ l l' : List Word, l.flatMap (fun x => bytes 64 x.val) = l'.flatMap (fun x => bytes 64 x.val) → l = l'
  | [], [], _ => rfl
  | [], _ :: _, e | _ :: _, [], e => by have := congrArg List.length e; simp [bytes_length] at this; try omega
  | x :: l, y :: l', e => by
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [bytes_length, bytes_length])
    have v : ∀ z : Word, value (bytes 64 z.val) = z.val := fun z => value_bytes _ _ (z.2.trans_eq (by norm_num))
    rw [words_inj l l' e2, show x = y from Fin.ext ((v x).symm.trans ((congrArg value e1).trans (v y)))]
abbrev Transcript := Tau Unit Word ℕ Unit
def tcode : Transcript → ℕ
  | .first _ rt ν => 2 * Nat.pair rt ν
  | .next τ _ ν => 2 * Nat.pair (tcode τ) ν + 1

/-- h is TurboSHAKE256. A digest is the hash of the transcript, cut to 53, 53, 53 or 52 bytes. -/
noncomputable def sys : Sys where
  Ty := Unit
  Stmt := L.Tx
  Port := Unit
  Msg := Unit
  Sym := List Word
  Chal := Fin (2 ^ 16) × Fin (2 ^ 100)
  Wit := List Word
  Nonce := ℕ
  Salt := Unit
  Str := List (Fin 256)
  Hash := Word
  Dig := ℕ
  Link := Fin (2 ^ 256)
  iop _ := clear fun X w => Spend X.1 (parse w)
  h := TurboShake.hash
  leaf z := 9 :: z.2.flatMap fun x => bytes 64 x.val
  leaf_inj _ _ e := Prod.ext rfl (words_inj _ _ (List.cons.inj e).2)
  node z := ofNat (16 * Nat.pair z.1 z.2 + 10)
  node_inj a b e := by
    have := Nat.pair_eq_pair.mp (show Nat.pair a.1 a.2 = Nat.pair b.1 b.2 by have := ofNat_inj e; omega)
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  depth _ := 16
  D _ i τ := (TurboShake.hash (ofNat (16 * tcode τ + 11))).val % 2 ^ (8 * if i = 3 then 52 else 53)
  b _ i := if i = 3 then 20 else 16
  K _ _ := 1
  lab _ := none
theorem row (id : sys.Ty) : RowS sys id :=
  ⟨rfl, le_rfl, fun _ => rfl, fun i => by simp only [sys, clear]; split_ifs <;> first | rfl | positivity, fun _ => rfl⟩

/-- The Merkle tree over 2^16 copies of column j. -/
noncomputable def level (j : ℕ) : ℕ → Word
  | 0 => sys.h (sys.leaf ((), col j))
  | d + 1 => sys.h (sys.node (level j d, level j d))
theorem climb_level (j n : ℕ) : ∀ d p, climb sys.h sys.node (level j d) p ((List.range' d n).map (level j)) = level j (d + n) := by
  induction n with
  | zero => intro d p; rfl
  | succ n ih =>
    intro d p
    have := ih (d + 1) (p / 2)
    rw [add_assoc, add_comm 1] at this
    rw [List.range'_succ, ← this]
    exact congrArg (fun z => climb sys.h sys.node (sys.h (sys.node z)) (p / 2) _) (ite_self _)
noncomputable def tau (j : ℕ) (a : Hist sys.Ans) : ℕ → Transcript
  | 0 => .first () (level j 16) (a (4 * j)).1
  | i + 1 => .next (tau j a i) () (a (4 * j + (i + 1))).1
/-- The proof of transaction j, from the nonces and answers of steps 4j to 4j + 3. -/
noncomputable def prf (j : ℕ) (a : Hist sys.Ans) : sys.Proof where
  id := ()
  x := tx j
  d i := sys.D () i (tau j a i)
  ρ i := (a (4 * j + i)).2.2
  lk i := (a (4 * j + i)).2.1
  y := ()
  rt := level j 16
  ν i := (a (4 * j + i)).1
  m _ := ()
  opn _ := ⟨col j, (), (List.range' 0 16).map (level j)⟩
  β := none
theorem prf_τ (j a i) : (prf j a).τ i = tau j a i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (Tau.next · () _) ih
theorem tau_congr {j a a'} (i : ℕ) (h : ∀ k ≤ i, (a (4 * j + k)).1 = (a' (4 * j + k)).1) : tau j a i = tau j a' i := by
  induction i with
  | zero => exact congrArg _ (h 0 le_rfl)
  | succ i ih => simp only [tau, ih fun k hk => h k (by omega), h _ le_rfl]
theorem q_congr {j a a'} (i : ℕ) (h : ∀ k ≤ i, (a (4 * j + k)).1 = (a' (4 * j + k)).1)
    (h' : ∀ k < i, a (4 * j + k) = a' (4 * j + k)) : (prf j a).q i = (prf j a').q i := by
  have ds : ∀ n ≤ i, (prf j a).ds n = (prf j a').ds n := fun n hn => by
    have d : ∀ n ≤ i, (prf j a).d n = (prf j a').d n := fun n hn =>
      congrArg (sys.D () n) (tau_congr n fun k hk => h k (hk.trans hn))
    induction n with
    | zero => exact congrArg (· :: []) (d 0 hn)
    | succ n ih => exact congrArg₂ List.cons (d _ hn) (ih (by omega))
  cases i with
  | zero => exact congrArg (Sys.Query.mk (S := sys) () _ (tx j) · _) (ds 0 le_rfl)
  | succ i => exact congrArg₂ (Sys.Query.mk (S := sys) () _ (tx j)) (ds _ le_rfl) (congrArg (some ·.2.1) (h' i (by omega)))
theorem check (j a) (h : (a (4 * j + 3)).2.2.2 = 0 ∨ Spend (tx j) (parse (col j))) : (prf j a).Check :=
  ⟨fun i _ => congrArg (sys.D () i) (prf_τ j a i).symm, fun p _ => ⟨by simp [prf, sys], climb_level j 16 0 p⟩, h⟩

/-- Step k is round k mod 4 of proof k / 4. -/
noncomputable def mk (k : ℕ) (a : Hist sys.Ans) (n : ℕ) : sys.Query :=
  (prf (k / 4) (Function.update a k (n, (a k).2))).q (k % 4)
theorem mk_local (k a a' n) (h : ∀ j < k, a j = a' j) : mk k a n = mk k a' n := by
  have lt : ∀ i < k % 4, Function.update a k (n, (a k).2) (4 * (k / 4) + i) = Function.update a' k (n, (a' k).2) (4 * (k / 4) + i) :=
    fun i hi => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h _ (by omega)]
  refine q_congr _ (fun i hi => ?_) lt
  rcases hi.lt_or_eq with hi | rfl
  · rw [lt i hi]
  · rw [Nat.div_add_mod]; simp
/-- Twelve steps, with up to 2^26 tries each. -/
noncomputable def adversary : Ends sys.Query sys.Ans (ℕ × Hist sys.Ans) :=
  steps mk (2 ^ 26) 12 0 fun _ => (0, (0 : Fin (2 ^ 256)), (0 : Fin (2 ^ 16) × Fin (2 ^ 100)))
abbrev Run := adversary.1.Run
theorem run (H : Run) : (adversary.2 H).1 ≤ 12 ∧ adversary.1.nq H ≤ 2 ^ 30 ∧ adversary.1.qlog H =
    (List.range (adversary.2 H).1).map fun k => ((prf (k / 4) (adversary.2 H).2).q (k % 4), ((adversary.2 H).2 k).2) := by
  obtain ⟨d, hd, a, e, -, l, n⟩ := steps_run mk (2 ^ 26) mk_local 12 0 _ H
  have e' : adversary.2 H = (d, a) := e.trans (by rw [zero_add])
  rw [e']
  exact ⟨hd, n.trans (by norm_num), l.trans (by simp [mk, List.range_eq_range'])⟩
def Done (H : Run) : Prop := (adversary.2 H).1 = 12
def Lucky (H : Run) : Prop := ((adversary.2 H).2 11).2.2.2 = 0
noncomputable def made (H : Run) : List sys.Proof :=
  (List.range (if Done H then if Lucky H then 3 else 2 else 0)).map (prf · (adversary.2 H).2)
theorem mem_made {H π} (h : π ∈ made H) : ∃ j < 3, π = prf j (adversary.2 H).2 ∧ (j = 2 → Lucky H) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hj
  exact ⟨j, by split_ifs at hj <;> omega, rfl, fun e => by split_ifs at hj <;> first | assumption | omega⟩

/-- The aggregate is the list of bodies, so the reader never fails. -/
noncomputable def game : Game sys adversary.1 where
  fresh H := by
    obtain ⟨h, -, l⟩ := run H
    rw [l, List.map_map]
    refine List.nodup_range.map_on fun k hk k' hk' e => ?_
    rw [List.mem_range] at hk hk'
    have e1 : k % 4 = k' % 4 := by simpa using congrArg Sys.Query.i e
    have e2 : k / 4 = k' / 4 := tx_inj (by omega) (by omega) ((Sys.Proof.q_x _).symm.trans ((congrArg Sys.Query.x e).trans (Sys.Proof.q_x _)))
    omega
  Acc := Done
  Reader _ := True
  Sel H := (made H).toFinset
  check H _ _ π h := by
    obtain ⟨j, hj, rfl, l⟩ := mem_made (List.mem_toFinset.mp h)
    interval_cases j
    exacts [check _ _ (.inr spend0), check _ _ (.inr spend1), check _ _ (.inl (l rfl))]
  derive H d _ π h := by
    obtain ⟨j, hj, rfl, -⟩ := mem_made (List.mem_toFinset.mp h)
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have : i < 4 := List.mem_range.mp hi
    rw [(run H).2.2, show (adversary.2 H).1 = 12 from d]
    refine List.mem_map.mpr ⟨4 * j + i, List.mem_range.mpr (by omega), ?_⟩
    rw [show (4 * j + i) / 4 = j by omega, show (4 * j + i) % 4 = i by omega]; rfl
  firsts H _ _ π h π' h' e := by
    obtain ⟨j, hj, rfl, -⟩ := mem_made (List.mem_toFinset.mp h)
    obtain ⟨j', hj', rfl, -⟩ := mem_made (List.mem_toFinset.mp h')
    rw [tx_inj hj hj' (congrArg (·.2.1) e)]
  label H _ _ π h := by obtain ⟨j, -, rfl, -⟩ := mem_made (List.mem_toFinset.mp h); rfl
noncomputable def supply : Supply game L where
  enc c := ofNat (code c)
  inj := ofNat_inj.comp code_inj
  h_eq _ := rfl
  tx x := x
  wit := parse
  txs H := (made H).map (·.x)
  snaps _ := snaps
  claims _ := claims
  spends := made
  cover _ _ _ := rfl
  rel _ _ _ _ h := h

theorem out {H π} (h : π ∈ game.line.Out H) : π ∈ made H := by
  simp only [Game.line] at h; split_ifs at h; exacts [List.mem_toFinset.mp h, absurd h (notMem_empty _)]
/-- The prover opens each digest in one way: runs that share a fork point share the nonces up to it. -/
theorem bound : Bound game.line := by
  intro s H H' π π' ⟨⟨x, on⟩, h, _, e⟩ ⟨⟨x', on'⟩, h', _, e'⟩
  obtain ⟨j, hj, rfl, -⟩ := mem_made (out h)
  obtain ⟨j', hj', rfl, -⟩ := mem_made (out h')
  obtain ⟨m, hm, eq, en, eo⟩ := steps_meet mk (2 ^ 26) mk_local 12 12 0 _ rfl s H H' x x' on on'
  change game.line.t.qry s = mk m (adversary.2 H).2 ((adversary.2 H).2 m).1 at eq
  change ((adversary.2 H).2 m).1 = ((adversary.2 H').2 m).1 at en
  change ∀ j < m, (adversary.2 H).2 j = (adversary.2 H').2 j at eo
  generalize (adversary.2 H).2 = a, (adversary.2 H').2 = a', game.line.t.qry s = q at *
  obtain rfl := tx_inj hj hj' (Sys.Proof.of_q (e.trans e'.symm)).2.1
  have ei : q.i = m % 4 := by rw [eq]; exact Sys.Proof.q_i _
  have ej : j = m / 4 := tx_inj hj (by omega)
    ((Sys.Proof.q_x _).symm.trans ((congrArg Sys.Query.x (e.trans eq)).trans (Sys.Proof.q_x _)))
  refine ⟨Prod.ext ((prf_τ _ _ _).trans ((tau_congr _ fun k hk => ?_).trans (prf_τ _ _ _).symm))
    (rfl : (none : Option sys.Str) = none), fun _ => (rfl : col j = col j)⟩
  rcases (show 4 * j + k < m ∨ 4 * j + k = m by omega) with c | c
  exacts [congrArg Prod.fst (eo _ c), c ▸ en]
/-- No finder succeeds, so the work factors of the level set hold. -/
theorem work (T : ℝ) (T0 : 0 ≤ T) : game.Work supply.toBreak T (2 ^ 255) fun _ => levelS := by
  refine ⟨fun id i hi => (Toy.never _ (bound.filter (fun _ _ => le_rfl) id i hi)).trans
    (div_nonneg (by positivity) (levelS_pos i).le), (Toy.never _ (unsolved supply bound free (fun _ => rfl)
      (fun _ => rfl) fun H π hπ g hg => ?_)).trans (by positivity)⟩
  obtain ⟨j, hj, rfl, -⟩ := mem_made (out hπ)
  have sub : ∀ w, w = col j ∨ w = [] → (parse w).calls ⊆ [parse (col 0), parse (col 1)].flatMap SpendWit.calls := by
    rw [List.flatMap_cons, List.flatMap_cons]
    rintro w (rfl | rfl)
    · interval_cases j
      exacts [List.subset_append_left _ _, List.subset_append_of_subset_right _ (List.subset_append_left _ _), List.nil_subset _]
    · exact List.nil_subset _
  exact sub _ (clear_dec (fun (X : L.Tx × Unit) w => Spend X.1 (parse w)) (tx j, ()) _ g (col j) hg)

theorem finishes (F : sys.Ans → ℝ) (F0 : ∀ x, 0 ≤ F x) {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ q, c ≤ (sys.oracle.law q).E F) :
    (1 - 1 / 2 ^ 60) * c ≤ game.line.law.E fun H => ind (Done H) * F ((adversary.2 H).2 11).2 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ c0) (steps_mean mk (2 ^ 26) sys.oracle F F0 (g := 1 / 2 ^ 20)
    (by positivity) (by norm_num) c0 (fun q => ?_) hc 11 11 0 _ rfl)
  · have a : (1 - 1 / 2 ^ 20 : ℝ) ^ 2 ^ 26 ≤ 1 / 2 ^ 64 := by
      refine (pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _).trans ?_
      rw [← Real.exp_nat_mul, show ((2 ^ 26 : ℕ) : ℝ) * -(1 / 2 ^ 20) = (64 : ℕ) * -1 by norm_num, Real.exp_nat_mul, ← one_div_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) _
    generalize (1 - 1 / 2 ^ 20 : ℝ) ^ 2 ^ 26 = δ at a
    refine le_trans ?_ (one_add_mul_le_pow (a := -δ) (by linarith [show (1 : ℝ) / 2 ^ 64 ≤ 1 by norm_num]) 12)
    norm_num at *; linarith
  · simp only [Sys.oracle, sys]; split_ifs <;> norm_num

/-- All hypotheses of supply_112 hold, for every T ≥ 2^30. A ledger with an issue and a payment is accepted with
probability at least 1 - 2^-60. Value is created with probability at least 2^-101, and at T = 2^34 the bound is
below 2^-84. -/
theorem supply_instance :
    (∀ H, ∀ π ∈ supply.spends H, π ∈ game.Sel H) ∧ (∀ id, RowS sys id) ∧ (∀ H, adversary.1.nq H ≤ 2 ^ 30) ∧
    (∀ H, game.Reader H) ∧ (∀ T ≥ 0, game.Work supply.toBreak T (2 ^ 255) fun _ => levelS) ∧
    1 - 1 / 2 ^ 60 ≤ game.line.law.P game.Acc ∧
    (∀ H, game.Acc H → [tx 0, tx 1] <+: supply.txs H ∧ Accepted (supply.txs H) (supply.snaps H)) ∧
    1 / 2 ^ 101 ≤ game.line.law.P supply.Sup ∧ game.line.law.P supply.Sup ≤ 1 / 2 ^ 84 := by
  have sel : ∀ H, ∀ π ∈ supply.spends H, π ∈ game.Sel H := fun _ _ h => List.mem_toFinset.mpr h
  have txs : ∀ H, Done H → supply.txs H = if Lucky H then [tx 0, tx 1, tx 2] else [tx 0, tx 1] := fun H d => by
    simp only [supply, made, if_pos d]; split_ifs <;> rfl
  refine ⟨sel, row, fun H => (run H).2.1, fun _ => trivial, work, ?_, fun H d => ?_, ?_, ?_⟩
  · exact (mul_one _).symm.trans_le ((finishes (fun _ => 1) (fun _ => zero_le_one) zero_le_one
      fun _ => (Law.E_const _ _).ge).trans_eq (Law.E_congr _ fun _ => mul_one _))
  · rw [txs H d]; split_ifs
    exacts [⟨⟨_, rfl⟩, accepted.2⟩, ⟨List.prefix_rfl, accepted.1⟩]
  · refine le_trans (by norm_num) ((finishes (fun x => ind (x.2.2 = 0)) (fun _ => ind_nonneg _) (c := 1 / 2 ^ 100)
      (by positivity) fun q => le_of_eq (Eq.symm ?_)).trans (Law.E_mono _ fun H => ?_))
    · exact (sys.P_chal q fun ρ => ρ.2 = 0).trans skip
    · rw [← ind_and]
      refine ind_mono fun ⟨d, l⟩ => ⟨d, ?_⟩
      rw [txs H d, if_pos (show Lucky H from l)]
      exact ⟨accepted.2, claimed.1, claimed.2.2.2.trans_lt (lt_of_lt_of_eq (by norm_num) claimed.2.1.symm)⟩
  · refine (supply_112 supply sel row (by simp [sys]) (Fintype.card_fin _).ge (Q := 2 ^ 30) (T := 2 ^ 34)
      (fun H => (run H).2.1) (by norm_num) (((Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le).trans
        (by positivity)) (work _ (by positivity))).trans (by norm_num)
end TapeTheorems.Concrete
