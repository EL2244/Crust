import Join.CoverBound
import Join.CircuitTable
/-! The bounds on sheaves (octets): the groups on one stub are ONE proof, its value the tuple of all τ_i. Bodies are read at
time T; one fork at the first coin gives all witnesses. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space
variable {S : Sys}
structure Shf (S : Sys) where
  rc : S.Rec
  nv : S.Sl → S.Sl → S.NV
  bd : S.Sl → S.Body
def Shf.r (π : Shf S) (c : S.Sl) : S.Rec := {π.rc with nv := π.nv c}
theorem past_nv (r : S.Rec) (nv i) : ({r with nv := nv} : S.Rec).past i = r.past i := Rec.past_eq fun _ _ => rfl
section
variable (r : S.Rec) (τ : S.T) (f : ℕ → Option S.Sym)
/-- v columns of the part f of the oracle, each under a last coin that is accepted inside f. -/
def Adm (ps : List (ℕ × S.Sym)) : Prop := (ps.map (·.1)).Nodup ∧ ps.length = S.v r.id ∧ ∀ x ∈ ps, f x.1 = some x.2 ∧ ∃ nv ρ,
  x.1 ∈ S.pos r.id ρ ∧ (∀ p ∈ S.pos r.id ρ, f p ≠ none) ∧ S.V (r.pre τ (fun p => (f p).getD default) (S.last r.id)) nv ρ
/-- The first v such columns. -/
noncomputable def cols : List (ℕ × S.Sym) := (((List.range (S.ℓ r.id)).filter fun p => ∃ nv ρ, p ∈ S.pos r.id ρ ∧ (∀ p ∈ S.pos r.id ρ, f p ≠ none) ∧
  S.V (r.pre τ (fun p => (f p).getD default) (S.last r.id)) nv ρ).take (S.v r.id)).map fun p => (p, (f p).getD default)
noncomputable def decA : S.Wit := S.Dec r.id r.hd τ (r.past (S.last r.id)) (r.st (S.last r.id)).cl (cols r τ f)
variable {r f} (ok : S.OK) {b : S.Body}
include ok
theorem V_loc {g g' : ℕ → S.Sym} {nv ρ} (h : ∀ p ∈ S.pos r.id ρ, g p = g' p) (v : S.V (r.pre (b.τ (S.last r.id)) g (S.last r.id)) nv ρ) :
    S.V (r.pre (b.τ (S.last r.id)) g' (S.last r.id)) nv ρ := by
  let r' : S.Rec := ⟨r.id, r.hd, Function.update r.st (S.last r.id) {r.st (S.last r.id) with ρ := ρ}, nv⟩
  have e : r'.past (S.last r.id) = r.past (S.last r.id) := Rec.past_eq fun j l => Function.update_of_ne l.ne _ _
  have := ok.V_local r' b g g'
  simp only [Sys.Accepts, Sys.rpos, Rec.pre, r', Function.update_self] at this e
  rw [e] at this
  exact this h v
/-- ck, from the leaf condition and the covering bound. -/
theorem ck {g : ℕ → S.Sym} {c} (l : S.leaf r.id) (hc : c ∈ S.slots r.id) (nb : S.NoBad r b g c [] (S.last r.id))
    (fg : ∀ p, ∀ x ∈ f p, g p = x) (big : S.ε r.id (S.last r.id) < (S.law r.id (S.last r.id)).P fun ρ =>
      (∀ p ∈ S.pos r.id ρ, f p ≠ none) ∧ ∃ nv, S.V (r.pre (b.τ (S.last r.id)) g (S.last r.id)) nv ρ) :
    S.Rel r.id r.hd b.y (decA r (b.τ (S.last r.id)) f) ∧ Adm r (b.τ (S.last r.id)) f (cols r (b.τ (S.last r.id)) f) := by
  have ag : ∀ {ρ}, (∀ p ∈ S.pos r.id ρ, f p ≠ none) → ∀ p ∈ S.pos r.id ρ, g p = (f p).getD default := fun h p m => by
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.mp (h p m); rw [fg p x e, e]; rfl
  obtain ⟨A, sub, cA⟩ := exists_subset_card_eq (s := {p ∈ range (S.ℓ r.id) | ∃ nv ρ, p ∈ S.pos r.id ρ ∧ (∀ p ∈ S.pos r.id ρ, f p ≠ none) ∧
    S.V (r.pre (b.τ (S.last r.id)) g (S.last r.id)) nv ρ}) (n := S.v r.id) (not_lt.mp fun x => big.not_ge (le_trans (Law.P_mono _
      fun ρ ⟨u, nv, v⟩ p m => mem_filter.mpr ⟨ok.pos_sub _ _ m, nv, ρ, m, u, v⟩) (ok.cov _ _ l x)))
  have ad : Adm r (b.τ (S.last r.id)) f (cols r (b.τ (S.last r.id)) f) := by
    refine ⟨?_, ?_, List.forall_mem_map.mpr fun p m => ?_⟩
    · rw [cols, List.map_map]
      exact (List.map_id _).symm ▸ ((List.nodup_range.filter _).sublist (List.take_sublist _ _))
    · rw [cols, List.length_map, List.length_take, min_eq_left]
      refine cA.ge.trans ((card_le_card fun p m => List.mem_toFinset.mpr ?_).trans (List.toFinset_card_le _))
      obtain ⟨a, nv, ρ, x, u, v⟩ := mem_filter.mp (sub m)
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp a), decide_eq_true ⟨nv, ρ, x, u, V_loc ok (ag u) v⟩⟩
    · obtain ⟨nv, ρ, x, u, v⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take m)).2
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.mp (u p x)
      exact ⟨by simp only [e, Option.getD_some], nv, ρ, x, u, v⟩
  obtain ⟨a1, a2, a3⟩ := id ad
  refine ⟨ok.L r b g c l hc nb (big.trans_le (Law.P_mono _ fun _ => And.right)) _ a1 a2
    ((List.countP_eq_zero.mpr fun x m => ?_).trans_le (Nat.zero_le _)), ad⟩
  obtain ⟨e, nv, ρ, y, u, v⟩ := a3 x m
  simpa using ⟨(fg _ _ e).symm, nv, ρ, V_loc ok (fun p m => (ag u p m).symm) v, y⟩
end
variable (B : Bind S) (M : Main S)
/-- Out H holds sheaves of the types ty, opened at all groups gs that the header names, one per first query. -/
structure Flat where
  gs : S.Ty → S.Hd → Finset S.Sl
  gs_sub : ∀ id hd, gs id hd ⊆ S.slots id
  ty : S.Ty → Prop
  k : B.Kd
  ty_ok : ∀ id, ty id → S.leaf id ∧ B.cls id = k
  Out : M.Run → Shf S → Prop
  out_ok : ∀ H π, Out H π → ¬ M.Clash H ∧ ty π.rc.id ∧ S.Chain (M.L H) π.rc ∧ S.Fresh (M.L H) π.rc ∧
    ∀ c ∈ gs π.rc.id π.rc.hd, S.pick π.rc.id (π.nv c) = c ∧ S.Check (π.r c) (π.bd c)
  one : ∀ H π π', Out H π → Out H π' → π.rc.q 0 = π'.rc.q 0 → π = π'
  Cut : Type
  cut : S.Hash → Cut
  (Win Short : M.Run → Prop)
  brk : M.Run → (Shf S → S.Sl → S.Wit) → List S.Str
  witnessed : ∀ H, M.Open H → Win H → ¬ Short H → ∀ w : Shf S → S.Sl → S.Wit, (∀ π, Out H π → ∀ c ∈ gs π.rc.id π.rc.hd,
    S.Rel π.rc.id π.rc.hd (π.bd c).y (w π c)) → ¬ NoColl (fun a => cut (S.h a)) (brk H w)
namespace Flat
variable {B M} (U : Flat B M)
def At (s : M.Fork) (H : M.Run) (π : Shf S) : Prop :=
  M.On s H ∧ U.Out H π ∧ M.rnd s ≤ S.last π.rc.id ∧ M.t.qry s = (π.rc.q (M.rnd s), none)
noncomputable def vl (π : Shf S) (i : ℕ) (c : S.Sl) : Option S.T := if c ∈ U.gs π.rc.id π.rc.hd then some ((π.bd c).τ i) else none
noncomputable def val (s : M.Fork) (H : M.Run) := (pick (U.At s H)).map (U.vl · (M.rnd s))
noncomputable def pos (s : M.Fork) (H : M.Run) : Finset ℕ := (pick (U.At s H)).elim ∅ (S.rpos ·.rc)
noncomputable def table (s : M.Fork) (u : S.Sl → Option S.T) (p : ℕ) : List M.Run → Option (Shf S)
  | [] => none
  | a :: l => if U.val s a = some u ∧ p ∈ U.pos s a then pick (U.At s a) else table s u p l
noncomputable def tab (s : M.Fork) (u : S.Sl → Option S.T) (l : List M.Run) (c : S.Sl) (p : ℕ) : Option S.Sym := (U.table s u p l).map fun π => (π.bd c).col p
/-- The draws that the extractor reads for π. -/
noncomputable def seen (s : M.Fork) (π : Shf S) (l : List M.Run) := l.take (eReads (U.val s) 1 (U.pos s) (U.vl π 0) (S.rpos π.rc) l)
def First (H : M.Run) (π : Shf S) (s : M.Fork) : Prop := U.At s H π ∧ M.rnd s = 0
section
variable (H : M.Run) (tp : M.Fork → List M.Run)
noncomputable def part (π : Shf S) (c : S.Sl) : ℕ → Option S.Sym :=
  (pick (U.First H π)).elim (fun _ => none) fun s => U.tab s (U.vl π 0) (U.seen s π (tp s)) c
noncomputable def wit (π : Shf S) (c : S.Sl) : S.Wit := decA π.rc ((π.bd c).τ (S.last π.rc.id)) (U.part H tp π c)
/-- The event holds, and every present group has its v columns. -/
def Full : Prop := (M.Open H ∧ U.Win H) ∧ ∀ π, U.Out H π → ∀ c ∈ U.gs π.rc.id π.rc.hd,
  Adm π.rc ((π.bd c).τ (S.last π.rc.id)) (U.part H tp π c) (cols π.rc ((π.bd c).τ (S.last π.rc.id)) (U.part H tp π c))
def Done : Prop := ∀ π s, U.First H π s → filt (U.val s) 1 (U.vl π 0) ∅ (tp s) = .pass ∧
  S.rpos π.rc ⊆ opened (U.val s) (U.pos s) (U.vl π 0) (U.seen s π (tp s))
def Col : Prop := ∃ π s π' c p, U.First H π s ∧ U.table s (U.vl π 0) p (U.seen s π (tp s)) = some π' ∧ (c ∈ U.gs π.rc.id π.rc.hd ∧ p ∈ S.rpos π.rc) ∧ Coll (fun a => U.cut (S.h a))
  (clashH S.h (S.encNode π.rc.id) 0 (S.encLeaf π.rc.id ((π'.bd c).salt p, (π'.bd c).col p))
    (S.encLeaf π.rc.id ((π.bd c).salt p, (π.bd c).col p)) p ((π'.bd c).path p) ((π.bd c).path p))
/-- The finder on witnesses halts with two paths to one place or a pair among the listed calls. -/
def Solved : Prop := U.Done H tp ∧ (U.Col H tp ∨ U.Full H tp ∧ Found (fun a => U.cut (S.h a)) (U.brk H (U.wit H tp)))
/-- The finder on digests: at a fork point the tape's first value differs, and the strings of one group collide. -/
def Dev : Prop := ∃ s π V, U.At s H π ∧ filt (U.val s) 1 (U.vl π (M.rnd s)) ∅ (tp s) = .fail V ∧ ∃ u ∈ V, ∃ c, ∃ τ ∈ u c,
  Found (B.g U.k) (B.all π.rc.id ((π.bd c).τ (M.rnd s)) ++ B.all π.rc.id τ)
noncomputable def dv (s : M.Fork) (H : M.Run) (l : List M.Run) : ℝ := ((U.val s H).elim 0 fun u => fReads (U.val s) 1 u ∅ l : ℕ)
noncomputable def ex (s : M.Fork) (H : M.Run) (l : List M.Run) : ℝ :=
  ind (M.rnd s = 0) * (((U.val s H).elim 0 fun u => eReads (U.val s) 1 (U.pos s) u (U.pos s H) l : ℕ) + ind (U.val s H ≠ none))
def along (f : M.Fork → M.Run → List M.Run → ℝ) : ℝ := ((M.t.log H).map fun e => f e.1 H (tp e.1)).sum
end
variable (M) in
noncomputable def sp : Space M.Run M.Fork := ⟨M.law, M.draw⟩
/-- Budgets and two work factors; time in runs, the decodings of a sheaf counting one. -/
structure Hyp (Q T : ℕ) (Wd Ws : ℝ) : Prop where
  hQ : ∀ H, M.t.nq H ≤ Q
  QT : Q ≤ T
  hT : ∀ s, #(M.flds s) ≤ T
  (Wd0 : 0 < Wd) (Ws0 : 0 < Ws)
  dev : (sp M).MeanU (fun H tp => ind (U.Dev H tp)) ≤ .ofReal (T / Wd) * (sp M).MeanU fun H tp => 1 + along H tp U.dv
  wide : (sp M).MeanU (fun H tp => ind (U.Solved H tp)) ≤ .ofReal (T / Ws) * (sp M).MeanU fun H tp => 2 + along H tp U.ex
noncomputable def eps (id : S.Ty) (i : ℕ) : ℝ := (if i < S.last id then #(S.slots id) else 1) * S.ε id i
noncomputable def charge (T Wd Ws : ℝ) (id : S.Ty) (i : ℕ) : ℝ := eps id i + T / Wd * 1 + T / Ws * (ind (i = 0) * (S.ℓ id + 1))
variable {U} {s : M.Fork} {H H' : M.Run} {π π' : Shf S} {tp tp' : M.Fork → List M.Run}
theorem At.cand (h : U.At s H π) (h' : U.At s H' π') : π.rc.id = π'.rc.id ∧ π.rc.hd = π'.rc.hd ∧ (∀ j < M.rnd s, π.rc.st j = π'.rc.st j) ∧
    π.rc.q (M.rnd s) = π'.rc.q (M.rnd s) ∧ π.rc.q 0 = π'.rc.q 0 ∧ ∀ t, U.First H π t → U.First H' π' t := by
  have e := (Prod.mk.inj (h.2.2.2.symm.trans h'.2.2.2)).1
  obtain ⟨a, b, c, t0, ⟨_, d⟩, f, g, -⟩ := chain_back (U.out_ok _ _ h.2.1).1 (U.out_ok _ _ h'.2.1).1 (U.out_ok _ _ h.2.1).2.2.1
    (U.out_ok _ _ h'.2.1).2.2.1 _ h.2.2.1 s h.1 h'.1 (congrArg Prod.fst h.2.2.2) e
  refine ⟨(Rec.of_q e).1, a, b, e, c, fun t ⟨⟨⟨_, x⟩, _, _, y⟩, z⟩ => ?_⟩
  rw [z] at y
  cases uniq d x (g.trans (congrArg Prod.fst y).symm)
  exact ⟨⟨f, h'.2.1, z.trans_le (Nat.zero_le _), by rw [z, y, c]⟩, z⟩
theorem At.prf (h : U.At s H π) : pick (U.At s H) = some π := pick_eq h fun _ h' => U.one _ _ _ h'.2.1 h.2.1 (h'.cand h).2.2.2.2.1
theorem At.val (h : U.At s H π) : U.val s H = some (U.vl π (M.rnd s)) ∧ U.pos s H = S.rpos π.rc := by
  rw [Flat.val, Flat.pos, h.prf]; exact ⟨rfl, rfl⟩
theorem of_val {u} (h : U.val s H = some u) : ∃ π, U.At s H π ∧ U.vl π (M.rnd s) = u :=
  (Option.map_eq_some_iff.mp h).imp fun _ => And.imp_left pick_mem
theorem node (h : U.Out H π) {i} (l : i ≤ S.last π.rc.id) : ∃ s, (s, (π.rc.st i).lk, (π.rc.st i).ρ) ∈ M.t.log H ∧ U.At s H π ∧ M.rnd s = i := by
  obtain ⟨a, -, b, c, -⟩ := U.out_ok _ _ h
  obtain ⟨s, x, y⟩ := sampled a b c i l
  have : M.rnd s = i := by rw [rnd, y, Rec.q_round]
  exact ⟨s, x, ⟨⟨_, x⟩, h, this ▸ l, this ▸ y⟩, this⟩
theorem vl_eq {i} (e : π.rc.id = π'.rc.id) (e' : π.rc.hd = π'.rc.hd) :
    U.vl π i = U.vl π' i ↔ ∀ c ∈ U.gs π.rc.id π.rc.hd, (π.bd c).τ i = (π'.bd c).τ i := by
  simp only [funext_iff, vl, ← e, ← e']
  exact forall_congr' fun c => by split_ifs with m <;> simp [m]
theorem table_src {u p} : ∀ {l}, U.table s u p l = some π → ∃ H, U.At s H π ∧ U.vl π (M.rnd s) = u ∧ p ∈ S.rpos π.rc
  | a :: l, h => by
    rw [table] at h; split_ifs at h with c
    exacts [⟨a, pick_mem h, Option.some.inj ((At.val (pick_mem h)).1.symm.trans c.1), (At.val (pick_mem h)).2 ▸ c.2⟩, table_src h]
theorem table_app {u p} (l l' : List M.Run) : (U.table s u p l ≠ none ↔ p ∈ opened (U.val s) (U.pos s) u l) ∧
    ∀ π ∈ U.table s u p l, U.table s u p (l ++ l') = some π := by
  induction l with
  | nil => simp [table, opened]
  | cons a l ih =>
    simp only [List.cons_append, table, mem_opened, List.mem_cons, exists_eq_or_imp] at ih ⊢
    split_ifs with c
    exacts [⟨iff_of_true (by obtain ⟨_, x, -⟩ := of_val c.1; rw [x.prf]; nofun) (.inl c), fun _ => id⟩, ⟨by rw [ih.1, or_iff_right c], ih.2⟩]
variable (U) in
/-- The bad coins of π at round i, on the table of the tape l at its first fork point t. -/
def bad (t : M.Fork) (l : List M.Run) (π : Shf S) (i : ℕ) (ρ : S.Chal) : Prop :=
  let pre := fun c => π.rc.pre ((π.bd c).τ i) (fun p => (U.tab t (U.vl π 0) l c p).getD default) i
  let Acc := fun j ρ => S.pos π.rc.id ρ ⊆ opened (U.val t) (U.pos t) (U.vl π 0) (l.take j) ∧ ∀ c ∈ U.gs π.rc.id π.rc.hd, ∃ nv, S.V (pre c) nv ρ
  if i < S.last π.rc.id then ∃ c ∈ U.gs π.rc.id π.rc.hd, S.B (pre c) c [] ρ else ∃ j, (S.law π.rc.id i).P (Acc j) ≤ S.ε π.rc.id i ∧ Acc j ρ
variable (U) in
def BadAt (tp : M.Fork → List M.Run) (s : M.Fork) (a : S.Ans) : Prop := ∃ H π t, U.At s H π ∧ U.First H π t ∧
  U.vl π (M.rnd s) ∈ lst (U.val s) 1 ∅ (tp s) ∧ U.bad t (tp t) π (M.rnd s) a.2
variable (U) in
noncomputable def wt (f : S.Ty → ℕ → ℝ) (s : M.Fork) : ℝ := (pick fun id => ∃ H π, U.At s H π ∧ π.rc.id = id).elim 0 (f · (M.rnd s))
theorem At.wt (h : U.At s H π) (f) : U.wt f s = f π.rc.id (M.rnd s) := by
  rw [Flat.wt, pick_eq (a := π.rc.id) ⟨_, _, h, rfl⟩ fun _ ⟨_, _, x, e⟩ => e ▸ (x.cand h).1]; rfl
theorem le_wt {f : S.Ty → ℕ → ℝ} {x : ℝ} (a : ∀ H π, U.At s H π → x ≤ f π.rc.id (M.rnd s)) (b : (∀ H π, ¬ U.At s H π) → x ≤ 0) : x ≤ U.wt f s := by
  by_cases e : ∃ H π, U.At s H π
  · obtain ⟨H, π, e⟩ := e; rw [e.wt]; exact a _ _ e
  · rw [Flat.wt, pick, dif_neg fun ⟨_, _, _, x, _⟩ => e ⟨_, _, x⟩]; exact b fun _ _ x => e ⟨_, _, x⟩
theorem mean_along (n) {f} {g : S.Ty → ℕ → ℝ} (h : ∀ s, (M.draw s).E (fun H => (M.draw s).Ex n (f s H)) ≤ U.wt g s) (c : ℝ) :
    (sp M).Mean n (fun H tp => c + along H tp f) ≤ c + ∑ s, M.reach s * U.wt g s := by
  rw [Mean_add, Mean_run, Law.E_const]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (Tree.reach_nonneg _ _ s)))
  rw [← M.t.lift_draw S.oracle fun s H => (M.draw s).Ex n (f s H)]
  exact Law.E_congr _ fun H => (Law.E_listSum _ _ _).trans (congrArg _ (List.map_congr_left fun e _ => (sp M).E_un n e.1 _))
theorem along_ge {f} (f0 : ∀ s H l, 0 ≤ f s H l) : 0 ≤ along H tp f ∧ ∀ s, M.On s H → f s H (tp s) ≤ along H tp f :=
  ⟨List.sum_nonneg (List.forall_mem_map.mpr fun _ _ => f0 _ _ _), fun _ ⟨_, m⟩ =>
    List.single_le_sum (List.forall_mem_map.mpr fun _ _ => f0 _ _ _) _ (List.mem_map_of_mem m)⟩
theorem Dev.of {V} (h : U.At s H π) (f : filt (U.val s) 1 (U.vl π (M.rnd s)) ∅ (tp s) = .fail V) : U.Dev H tp := by
  obtain ⟨a, b⟩ := fail_spec _ _ _ _ _ f
  obtain ⟨u, m, n⟩ := exists_mem_ne a (U.vl π (M.rnd s))
  replace m : u ∈ V := by simpa [n] using m
  obtain ⟨H', -, v⟩ := b u m
  obtain ⟨π', h', rfl⟩ := of_val v
  obtain ⟨e1, e2, e3, e4, -⟩ := h.cand h'
  obtain ⟨c, n⟩ := not_forall.mp ((vl_eq e1 e2).not.mp n.symm)
  obtain ⟨g, n⟩ := Classical.not_imp.mp n
  obtain ⟨-, t, -, -, k⟩ := U.out_ok _ _ h.2.1
  obtain ⟨p, k⟩ := k c g
  obtain ⟨p', k'⟩ := (U.out_ok _ _ h'.2.1).2.2.2.2 c (e1 ▸ e2 ▸ g)
  obtain ⟨l, cl⟩ := U.ty_ok _ t
  refine ⟨s, π, V, h, f, _, m, c, _, if_pos (e1 ▸ e2 ▸ g), found_iff.mpr fun nc => n (B.joint _ (some c) _ _ _ (fun j x => ⟨?_, ?_, ?_⟩) (cl ▸ nc))⟩
  · exact ((if_pos l).trans (congrArg _ p) : grp (π.r c) = _) ▸ B.fit_of _ _ k j (x.trans h.2.2.1)
  · exact e1 ▸ ((if_pos (e1 ▸ l)).trans (congrArg _ p') : grp (π'.r c) = _) ▸ B.fit_of _ _ k' j (x.trans h'.2.2.1)
  · refine (k.1 j (x.trans h.2.2.1)).symm.trans (Eq.trans ?_ (e1 ▸ k'.1 j (x.trans h'.2.2.1)))
    exact x.lt_or_eq.elim (fun y => congrArg (·.d) (e3 j y)) fun y => y ▸ (Rec.of_q e4).2.2.1
variable (ok : S.OK)
include ok
theorem bad_small (s) : (S.oracle.law (M.t.qry s)).P (U.BadAt tp s) ≤ U.wt eps s := by
  by_cases e : ∃ a, U.BadAt tp s a
  swap
  · exact ((Law.P_mono _ fun a x => e ⟨a, x⟩).trans (Law.P_false _).le).trans
      (le_wt (fun _ _ _ => mul_nonneg (by positivity) (ok.ε0 _ _)) fun _ => le_rfl)
  obtain ⟨-, H, π, t, h, f, m, -⟩ := e
  have : (S.oracle.law (M.t.qry s)).P (fun a => U.bad t (tp t) π (M.rnd s) a.2) = (S.law π.rc.id (M.rnd s)).P (U.bad t (tp t) π (M.rnd s)) := by
    rw [h.2.2.2]; cases M.rnd s <;> simp only [oracle, Rec.q, Law.P, Law.E_prod, Law.E_const]
  rw [h.wt]
  refine (Law.P_mono _ ?_).trans (this.trans_le ?_)
  · rintro a ⟨H', π', t', h', f', m', b⟩
    obtain ⟨e1, e2, e3, e4, -, e5⟩ := h'.cand h
    obtain ⟨⟨⟨_, x⟩, -, -, y⟩, z⟩ := e5 _ f'
    obtain ⟨⟨⟨_, x'⟩, -, -, y'⟩, z'⟩ := f
    cases uniq x x' (by rw [y, y', z, z'])
    have v := (vl_eq e1 e2).mp (card_le_one.mp (lst_card _ _ _) _ m' _ m)
    have p : ∀ c ∈ U.gs π.rc.id π.rc.hd, ∀ f, π'.rc.pre ((π'.bd c).τ (M.rnd s)) f (M.rnd s) = π.rc.pre ((π.bd c).τ (M.rnd s)) f (M.rnd s) :=
      fun c g f => by rw [Rec.pre, e1, e2, v c (e1 ▸ e2 ▸ g), Rec.past_eq e3, (Rec.of_q e4).2.2.2]; rfl
    simp only [bad, (vl_eq e1 e2).mpr fun c g => Body.τ_zero (v c g), e1, e2] at b ⊢
    simpa +contextual only [p, exists_congr fun c => and_congr_right fun g => (congrArg (S.B · c [] a.2) (p c g _)).to_iff] using b
  unfold bad eps
  by_cases l : M.rnd s < S.last π.rc.id <;> simp only [l, if_true, if_false, Nat.cast_one, one_mul]
  · refine (Law.P_exists _ _ _).trans ((sum_le_card_nsmul _ _ _ fun c _ => ?_).trans ((nsmul_eq_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (U.gs_sub _ _))) (ok.ε0 _ _))))
    have := ok.B_small (π.rc.pre ((π.bd c).τ (M.rnd s)) (fun p => (U.tab t (U.vl π 0) (tp t) c p).getD default) (M.rnd s)) c []
    simp only [Rec.pre, Rec.past_length] at this ⊢; exact this
  · exact chain _ _ (fun i j x ρ y => ⟨y.1.trans (opened_mono _ _ _ _ x), y.2⟩) _ (ok.ε0 _ _)
theorem right (ls : ∀ s π, U.At s H π → filt (U.val s) 1 (U.vl π (M.rnd s)) ∅ (tp s) = .pass) (d : U.Done H tp) (nc : ¬ U.Col H tp)
    (nb : ¬ ∃ e ∈ M.t.log H, U.BadAt tp e.1 e.2) (o : U.Out H π) {c} (g : c ∈ U.gs π.rc.id π.rc.hd) :
    S.Rel π.rc.id π.rc.hd (π.bd c).y (U.wit H tp π c) ∧
    Adm π.rc ((π.bd c).τ (S.last π.rc.id)) (U.part H tp π c) (cols π.rc ((π.bd c).τ (S.last π.rc.id)) (U.part H tp π c)) := by
  obtain ⟨t, m, f⟩ := node o (Nat.zero_le _)
  have nb : ∀ i ≤ S.last π.rc.id, ¬ U.bad t (tp t) π i (π.rc.st i).ρ := fun i l b => by
    obtain ⟨s, x, y, rfl⟩ := node o l
    exact nb ⟨_, x, H, π, t, y, f, (pass_iff _ _ _ _).mp (ls _ _ y), b⟩
  obtain ⟨-, ty, -, -, k⟩ := U.out_ok _ _ o
  have tb := fun p => table_app (U := U) (s := t) (u := U.vl π 0) (p := p) (U.seen t π (tp t))
    ((tp t).drop (eReads (U.val t) 1 (U.pos t) (U.vl π 0) (S.rpos π.rc) (tp t)))
  simp only [seen, List.take_append_drop] at tb
  rw [wit, part, pick_eq (P := U.First H π) f fun t' ⟨⟨⟨_, x⟩, _, _, y⟩, z⟩ => (Prod.mk.inj (uniq x m (by rw [y, f.1.2.2.2, z, f.2]))).1]
  refine ck ok (U.ty_ok _ ty).1 (U.gs_sub _ _ g) (fun i l b => nb i l.le ((if_pos l).mpr ⟨c, g, b⟩))
    (fun p => Option.forall_mem_map.mpr fun x e => by rw [tab, (tb p).2 x e]; rfl) (not_le.mp fun x => nb _ le_rfl
      ((if_neg (lt_irrefl _)).mpr ⟨_, le_trans (Law.P_mono _ fun ρ y => ⟨fun p m =>
        Option.map_eq_none_iff.not.mpr ((tb p).1.mpr (y.1 m)), y.2 c g⟩) x, (d π t f).2, fun c g => ⟨π.nv c, ?_⟩⟩))
  have a := (k c g).2.2.2
  simp only [Sys.Accepts, Rec.pre, Shf.r, past_nv] at a
  refine V_loc ok (fun p m => by_contra fun n => ?_) a
  obtain ⟨π', e⟩ := Option.ne_none_iff_exists'.mp ((tb p).1.mpr ((d π t f).2 m))
  obtain ⟨H', h', v, m'⟩ := table_src e
  obtain ⟨e1, e2, -⟩ := h'.cand f.1
  obtain ⟨x, y⟩ := (k c g).2.2.1 p m
  obtain ⟨x', y'⟩ := ((U.out_ok _ _ h'.2.1).2.2.2.2 c (e1 ▸ e2 ▸ g)).2.2.1 p m'
  simp only [Shf.r, e1] at x y x' y'
  rw [f.2, vl_eq e1 e2] at v
  refine nc ⟨π, t, π', c, p, f, e, ⟨g, m⟩, (clashH_coll _ _ (ok.node_inj _) _ _ _ _ _ _ (fun z => n ?_) (x'.trans x.symm) ?_).imp_right (congrArg _)⟩
  · rw [tab, (tb p).2 _ e]; exact (Prod.mk.inj (ok.leaf_inj _ z)).2.symm
  · rw [y, y', (Tau.first.inj (v c (e1 ▸ e2 ▸ g))).2]
theorem seen_eq {l l'} (f : U.First H π s) (pre : l <+: l') (p : filt (U.val s) 1 (U.vl π 0) ∅ l = .pass)
    (c : S.rpos π.rc ⊆ opened (U.val s) (U.pos s) (U.vl π 0) (U.seen s π l)) : U.seen s π l' = U.seen s π l := by
  obtain ⟨x, rfl⟩ := pre
  obtain ⟨v, q⟩ := f.1.val
  rw [f.2] at v
  unfold seen at c ⊢
  have new : ∀ l j, j < eReads (U.val s) 1 (U.pos s) (U.vl π 0) (S.rpos π.rc) l →
      j < l.length ∧ ¬ S.rpos π.rc ⊆ opened (U.val s) (U.pos s) (U.vl π 0) (l.take j) := fun l j h => by
    rw [← q] at h ⊢
    obtain ⟨a, u, b, -, n⟩ := new_of_lt_eReads _ _ _ _ H v (q ▸ ok.pos_ne _ _) _ _ h
    exact ⟨a, Option.some.inj (b.symm.trans v) ▸ n⟩
  have le := not_lt.mp fun h => lt_irrefl _ (new l _ h).1
  rw [le_antisymm (not_lt.mp fun h => (new _ _ h).2 (by rwa [List.take_append_of_le_length le])) (not_lt.mp fun h => ?_),
    List.take_append_of_le_length le]
  rcases eReads_spec _ _ (U.pos s) _ (S.rpos π.rc) _ ((pass_iff _ _ _ _).mpr (listed_mono _ (List.prefix_append l x) ((pass_iff _ _ _ _).mp p)))
    with a | a
  · exact (new _ _ h).2 (by rwa [← List.take_append_of_le_length (l₂ := x) (h.le.trans le)])
  · rw [List.length_append] at a; omega
theorem Solved.mono (pre : ∀ s, tp s <+: tp' s) (h : U.Solved H tp) : U.Solved H tp' := by
  have e := fun π s f => seen_eq ok f (pre s) (h.1 π s f).1 (h.1 π s f).2
  refine ⟨fun π s f => ⟨(pass_iff _ _ _ _).mpr (listed_mono _ (pre s) ((pass_iff _ _ _ _).mp (h.1 π s f).1)), e π s f ▸ (h.1 π s f).2⟩,
    h.2.imp (fun ⟨π, s, a, b, c, f, x⟩ => ⟨π, s, a, b, c, f, e π s f ▸ x⟩) fun x => ?_⟩
  suffices z : U.part H tp = U.part H tp' by unfold Full wit at x ⊢; exact z ▸ x
  funext π c; unfold part
  cases y : pick (U.First H π)
  exacts [rfl, by rw [Option.elim_some, Option.elim_some, e _ _ (pick_mem y)]]
omit ok in
theorem ge0 : (∀ s H l, 0 ≤ U.dv s H l) ∧ ∀ s H l, 0 ≤ U.ex s H l :=
  ⟨fun _ _ _ => Nat.cast_nonneg _, fun _ _ _ => mul_nonneg (ind_nonneg _) (add_nonneg (Nat.cast_nonneg _) (ind_nonneg _))⟩
theorem costs (n s) : (M.draw s).E (fun H => (M.draw s).Ex n (U.dv s H)) ≤ U.wt (fun _ _ => 1) s ∧
    (M.draw s).E (fun H => (M.draw s).Ex n (U.ex s H)) ≤ U.wt (fun id i => ind (i = 0) * (S.ℓ id + 1)) s := by
  have nv : (∀ H π, ¬ U.At s H π) → ∀ H, U.val s H = none := fun n H =>
    Option.eq_none_iff_forall_ne_some.mpr fun _ e => (of_val e).elim fun _ x => n _ _ x.1
  refine ⟨le_wt (fun _ _ _ => (filter_cost _ _ 1 n).trans_eq Nat.cast_one) fun z => Law.E_le _ fun H => Law.E_le _ fun _ => by simp [dv, nv z],
    le_wt (fun H π a => ?_) fun z => Law.E_le _ fun H => Law.E_le _ fun _ => by simp [ex, nv z, ind]⟩
  unfold ex; simp only [Law.Ex_mul, Law.E_mul, Law.Ex_add, Law.E_add, Law.Ex_const]
  refine mul_le_mul_of_nonneg_left (add_le_add ((cover_cost _ _ 1 _ (S.ℓ π.rc.id) (fun H' => ?_) (fun H' u e => ?_) n).trans_eq (by simp))
    (Law.P_le_one _ _)) (ind_nonneg _)
  · unfold pos; cases y : pick (U.At s H'); exacts [empty_subset _, (a.cand (pick_mem y)).1 ▸ ok.pos_sub _ _]
  · obtain ⟨_, y, -⟩ := of_val e; exact y.val.2 ▸ ok.pos_ne _ _
theorem point {n : ℕ} (n0 : (0 : ℝ) < n) (len : ∀ s, (tp s).length = n) : ind (U.Win H) ≤ ind (U.Short H) + ind (¬ M.Clash H ∧ ¬ M.Read H) +
    ind (M.Clash H) + ind (∃ e ∈ M.t.log H, U.BadAt tp e.1 e.2) + ind (U.Dev H tp) + ind (U.Solved H tp) +
    (0 + along H tp U.dv + (0 + along H tp U.ex)) / n := by
  obtain ⟨a1, a2⟩ := along_ge (H := H) (tp := tp) U.ge0.1
  obtain ⟨b1, b2⟩ := along_ge (H := H) (tp := tp) U.ge0.2
  by_cases z : (n : ℝ) ≤ 0 + along H tp U.dv + (0 + along H tp U.ex)
  · exact (ind_le_one _).trans (le_add_of_nonneg_of_le ((ind_nonneg False).trans (ind_or6 False.elim)) ((one_le_div n0).mpr z))
  refine le_add_of_le_of_nonneg (ind_or6 fun w => by_contra fun x => ?_) (by positivity)
  simp only [not_or] at x
  obtain ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩ := x
  have ls : ∀ s π, U.At s H π → filt (U.val s) 1 (U.vl π (M.rnd s)) ∅ (tp s) = .pass := fun s π a => by
    cases y : filt (U.val s) 1 (U.vl π (M.rnd s)) ∅ (tp s)
    exacts [rfl, absurd (Dev.of a y) x5, by
      have := a2 s a.1; rw [dv, a.val.1, Option.elim_some, undecided_reads _ _ _ _ _ y, len] at this; exact absurd (by linarith) z]
  have d : U.Done H tp := fun π s f => ⟨f.2 ▸ ls s π f.1, (eReads_spec _ _ _ _ _ _ (f.2 ▸ ls s π f.1)).resolve_right fun y => by
    have := b2 s f.1.1
    rw [ex, f.1.val.1, f.1.val.2, f.2, ind_pos rfl, Option.elim_some, y, len, ind_pos (Option.some_ne_none _)] at this
    exact z (by linarith)⟩
  exact x6 ⟨d, or_iff_not_imp_left.mpr fun c => ⟨⟨⟨⟨x3, not_not.mp fun y => x2 ⟨x3, y⟩⟩, w⟩, fun π o _ g => (right ok ls d c x4 o g).2⟩,
    found_iff.mpr (U.witnessed H ⟨x3, not_not.mp fun y => x2 ⟨x3, y⟩⟩ w x1 _ fun π o _ g => (right ok ls d c x4 o g).1)⟩⟩
end Flat
end LoggedLedger
