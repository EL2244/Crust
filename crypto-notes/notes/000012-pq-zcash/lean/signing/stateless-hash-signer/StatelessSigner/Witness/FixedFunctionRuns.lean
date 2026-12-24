import StatelessSigner.Statements
import LedgerRules.PaymentStoryExample
/-! The game of Theorem A has its usual powers, the ledger's signer falls with a bad compression function,
and the premises of the step from theft to forgery can hold together. -/
open Finset BigOperators Classical
namespace HashSigs
namespace Par
variable {Γ Val Out U Seed K P O M R : Type} {π : Par Γ Val Out Val} [Inhabited Γ] [Inhabited Val]
  (F : Fns π Seed K P O M R) (u : U) (o : O) (m m' : M) (junk : P × R × π.Body)
/-- Ask one signature, and offer it for another message. -/
def replay : Forger π U Seed K P O M R Unit :=
  ⟨fun _ _ => .sign u o m, fun _ θ => (u, m', match θ with | [(_, .sig (some σ))] => σ | _ => junk), 1⟩
/-- If the digest ignores the message, one signature makes a forgery; the forger is within the cap 1 and not within 0. -/
theorem replay_wins [Finite Γ] [Fintype O] [Fintype M] (h : ∀ p r vk, F.H8 p r vk m = F.H8 p r vk m') (hm : m ≠ m') :
    let A := replay (Seed := Seed) (K := K) u o m m' junk
    (∀ sd, (F.sign (sd u) o m).isSome → F.Wins A ((), sd)) ∧ MainStatements.Capped A 1 ∧ ¬ MainStatements.Capped A 0 := by
  have a : ∀ (f : MarkingChances.Qry (π.ty U Seed K P O M R Unit) → GAns π Seed P R) q,
      asked (run ((replay u o m m' junk).adv ()) (fun _ => f) (replay (Seed := Seed) (K := K) u o m m' junk).n) q ↔
        q = .sign u o m := fun f q => by simp [replay, run, asked]
  refine ⟨fun sd hs => ?_, fun _ f v => ?_, fun k => ?_⟩
  · obtain ⟨σ, hs⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨?_, by simp [a], fun _ k => by simpa [replay, hm.symm] using (a _ _).1 k⟩
    have := sign_ok _ _ _ _ _ _ _ hs
    simp only [replay, run, Fns.game, hs, Vf, ← h]
    exact this
  · refine (Set.ncard_le_ncard (t := {(o, m)}) (fun x k => ?_) (Set.toFinite _)).trans (by simp)
    have := (a _ _).1 k
    simp only [MarkingChances.Qry.sign.injEq] at this
    exact Prod.ext this.2.1 this.2.2
  · have := k () (fun _ => .sig none) u
    rw [Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at this
    exact Set.eq_empty_iff_forall_notMem.1 this (o, m) ((a _ _).2 rfl)
/-- Corrupt a key, and sign with the seed returned. -/
noncomputable def thief : Forger π U Seed K P O M R Unit :=
  ⟨fun _ _ => .corrupt u, fun _ θ => (u, m, match θ with | [(_, .seed s)] => (F.sign s o m).getD junk | _ => junk), 1⟩
/-- Its signature verifies, and only the rule on corrupted keys denies it the win. -/
theorem thief_signs (sd : U → Seed) (hs : (F.sign (sd u) o m).isSome) : let A := thief F u o m junk
    π.Vf F.Hc F.H8 (F.vk (sd u)) m (A.out () (run (A.adv ()) (fun _ => F.game sd) A.n)).2.2 ∧ ¬ F.Wins A ((), sd) := by
  obtain ⟨σ, hs⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨?_, fun h => h.2.1 ⟨_, .head _⟩⟩
  simp only [thief, run, Fns.game, hs, Option.getD_some]
  exact sign_ok _ _ _ _ _ _ _ hs
/-- The functions in the games of Theorem A are those of the scheme. -/
theorem games_on_scheme {C : Type} (W : π.Wide) (A : Forger π U Seed K P O M R C) (z : Γ) : let Z := setup W F A z
    (Z.B11 = F.B11 ∧ Z.B9 = F.B9 ∧ Z.B12 = F.B12) ∧ (∀ p x, Z.Htop (p, x) = F.H p ⟨π.top, π.ok_top⟩ x) ∧
    (∀ p r vk m, Z.G p r (vk, m) = {s | s.1 ∈ π.sel (F.H8 p r vk m)}) ∧
    (∀ p (T : π.AdF) x, Z.Th p (Z.X.tw T) (x, Z.X.ctr T) = π.tr (F.H p T x)) ∧ (∀ x, Z.emb x = ([x], z)) ∧
    (∀ τ x, Z.domF τ x ↔ ∃ y, x = ([y], z)) ∧
    ∀ (T : π.AdF) x, Z.fits (Z.X.tw T) x → x.1.length = (π.kids T.1).length :=
  ⟨⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl, (setup W F A z).Th_adr, fun _ => rfl, fun _ _ => .rfl,
    fun T x h => by
      rw [h.1, (setup W F A z).X.kids_adr _ _ ((setup W F A z).X.ctr T), (setup W F A z).X.adr_tw, ← π.kidsF_val]
      exact (List.length_map _).symm⟩
end Par

namespace WordVerifier
open TowerField Leaf CompiledCircuits ChainSigSet
/-- A bad compression function: it passes on the first half of a first block, answers y to every last block of
40 bytes, and otherwise passes on its chaining value. -/
def bad (y : L K) : Cf := fun _ lf k p _ =>
  if lf = n64 (64 + 2 ^ 32 * 1) then (p, p) else if lf = n64 (40 + 2 ^ 32 * 10) then (wide.lift y, k) else (k, k)
variable {y : L K} (id : Dg) (path : K)
theorem bad_last {k l n} (h : List.length l = n) (g : 2 ≤ n ∧ n ≤ 7) :
    kh (kL (bad y)) k l = if n = 5 then wide.lift y else k := by
  rw [kh, h, show (n - 1) / 8 = 0 by omega, khN, h]
  obtain ⟨a, b⟩ := g
  interval_cases n <;> rfl
theorem bad_key (s) : keyOf (bad y) (set id) s path = s := by
  rw [keyOf_eq, Par.Fns.vk, Par.vkOf, Graph.tab_eq, isH _ id path _ _ _ par.ok_top]
  generalize par.graph.tab _ _ = V
  refine (bad_last (n := 6) rfl (by omega)).trans ((if_neg (by decide)).trans ?_)
  simp only [ChainSigSet.key, kL, cmpC, bad, if_true, fns, sub, xof, List.map_cons, List.headD_cons]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
theorem bad_signs (hy : par.win y = true) (s o m) : (signOf (bad y) (set id) m s path o).isSome := by
  rw [signOf_eq, Option.isSome_map, Par.Fns.sign, Par.sign, Option.isSome_map, Par.signT]
  split_ifs with h
  · rfl
  refine absurd (fun l => List.find?_isSome.2 ⟨0, ?_, ?_⟩) h
  · show 0 ∈ upto (2 ^ 24)
    rw [upto_def]
    exact List.mem_map.2 ⟨0, List.mem_range'_1.2 ⟨le_rfl, by norm_num⟩, rfl⟩
  · rw [Graph.tab_eq, isH _ id path _ (.dg ..) _ ⟨l.2, Par.al_lt (par.idx_lt _) l.2⟩]
    generalize par.graph.tab _ _ = V
    rw [bad_last (n := 5) rfl (by omega), if_pos rfl]
    exact hy
theorem some_window : ∃ y, par.win y = true := by
  by_contra h
  have := ConcreteParams.density.1
  rw [pr_false (E := fun y => ConcreteParams.win y = true) fun y k => h ⟨v2 y, by
    rw [m_win]; simpa only [ConcreteParams.par] using k⟩] at this
  exact absurd this (not_le.2 (by positivity))
theorem set_ok : (set id).Ok := ⟨by simp [set], by simp [set], by simp [set]⟩
/-- With a bad compression function the public key is the seed, and a forger that asks only for it always wins. -/
theorem ledger_falls {U : Type} (u : U) (m : Dg) : ∃ (c : Cf) (A : Forger U Unit), A.n = 1 ∧
    (∀ x θ, A.adv x θ = .pub u) ∧ ∀ x, Wins c id path A x := by
  obtain ⟨y, hy⟩ := some_window
  choose g hg using fun k => Option.isSome_iff_exists.1 (bad_signs id path hy k 0 m)
  refine ⟨bad y, ⟨fun _ _ => .pub u, fun _ θ => (u, m, match θ with
    | [(_, .key vk _)] => g vk
    | _ => g m), 1⟩, rfl, fun _ _ => rfl, fun x => ?_⟩
  have := (signOf_ok (set_ok id) (hg (x.2 u))).1
  refine ⟨?_, fun ⟨_, k⟩ => ?_, fun _ ⟨_, k⟩ => ?_⟩
  · show verify (bad y) (set id) (keyOf (bad y) (set id) (x.2 u) path) m (g (keyOf (bad y) (set id) (x.2 u) path)) = true
    rwa [bad_key] at this ⊢
  all_goals cases (Prod.mk.inj (List.mem_singleton.1 k)).1

open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.Safe.Demo
theorem rows_exist {W : Type} [DecidableEq W] {o : LedgerRules.Ops W} {P Hs} {F : LedgerRules.Safe.Fam o P Hs} {Ver X} (h : AllTrue F Ver X) :
    ∃ l : List (W × W), AllTrue F (· ∈ l) X :=
  ⟨X.flatMap (Sum.elim (fun x => (x.2.tab o (F.at' x.1)).flatMap fun y =>
      (R o (F.at' x.1) (upH Hs (F.h x.1)) (F.Au x.1) y.1 y.2).getD []) fun _ => []), fun t e a y b =>
    let ⟨l, r, _⟩ := h t e a y b
    ⟨l, r, fun s k => List.mem_flatMap.2 ⟨_, a, List.mem_flatMap.2 ⟨y, b, by rw [r]; exact k⟩⟩⟩⟩
/-- A theft in the small ledger of PaymentStoryExample, whose hash is BLAKE3: a note of a 2-of-3 account is spent,
though no seat approved and fewer than two are corrupt. The signer's compression function is bad, so the signature rows can be met.
All premises of the join hold, its list of calls is clean, and so it yields a forgery. -/
theorem theft_happens : ∃ s, accQ oQ FOneLane = some s ∧ ∃ (c : Cf) (ws : _) (hon : Hon W4) (x : _) (g : _) (B : _)
    (sd : ℕ → Dg) (θ : List (Qry ℕ × Unit)) (own : ℕ → Option ℕ) (tr ho b mx mg e hB hp hk hr few bk : _),
    x.2.t = 2 ∧ x.2.ks.length = 3 ∧ hon.runs = [] ∧
    NC oQ.H (zero oQ) (hdC oQ s.y.1.toHd ++ (B ++ hon.calls 2 FOneLane (JQ s)) ++ (UQ s).flatMap (cl1 2 FOneLane)) ∧
    type_of% (join (net := 1) (chid := .z) (pk := .z) (Kp := QuadByteHash.p12) (a := 2) (c := c) (id := id) (path := path) (ws := ws) (X := UQ s) (B := B) (hon := hon) (J := JQ s) (t := 6)
      (t' := 6) (as := asQ oQ FOneLane s) (y := s.y) (x := x) (g := g) okQuad tr hB ho b mx mg e sd θ own hp hk hr few bk) := by
  obtain ⟨y, hy⟩ := some_window
  obtain ⟨s, e, h, r, p, nc, ⟨g, mg, q, -⟩, -⟩ := few_ex
  obtain ⟨l, tr⟩ := rows_exist r.pre.1
  have row : ∀ k m : Dg, ∃ σ, (stm (set id)).Met (bad y) (k.l ++ m.l) σ := fun k m => by
    have := signOf_ok (set_ok id) (Option.some_get (bad_signs id path hy k 0 m)).symm
    rw [bad_key] at this
    exact ⟨_, verify_met _ this.1 this.2⟩
  choose σ row using row
  let x := (xq oQ s, (RQ oQ).quo oQ)
  let hon' : Hon W4 := ⟨(Demo.hon oQ s).notes, []⟩
  have len : ((RQ oQ).quo oQ).ks.length = 3 := by decide +kernel
  have tr' : AllTrue FOneLane (Row (bad y) id (l.map fun z => (dg z.2, σ (dg z.1) (dg z.2)))) (UQ s) := fun t e a z b =>
    let ⟨k, u, v⟩ := tr t e a z b
    ⟨k, u, fun w i => ⟨_, List.mem_map.2 ⟨w, v w i, rfl⟩, row _ _⟩⟩
  refine ⟨s, e, bad y, _, hon', x, g, BQ oQ FOneLane s, fun i => dg (x.2.ks.getD i (.z, .z)).1,
    (List.range 3).map fun i => (.pub i, ()), fun i => if i < 3 then some i else none, tr',
    ⟨r.pre.2.2.1.1, nofun⟩, h.1.2.2.1.b0, .head _, mg, q, r.pre.2.1, ?hp, ?hk, ?hr, ?few, fun _ => h.1.2.2.1.backed,
    rfl, len, rfl, nc.mono ?_, join (hon := hon') okQuad tr' r.pre.2.1 ⟨r.pre.2.2.1.1, nofun⟩ h.1.2.2.1.b0 (.head _) mg q
      _ _ _ ?hp ?hk ?hr ?few fun _ => h.1.2.2.1.backed⟩
  · intro i u k
    simp only at k
    split_ifs at k with a
    cases k; exact ⟨(), List.mem_map.2 ⟨_, List.mem_range.2 a, rfl⟩⟩
  · intro i u z k a
    simp only at k
    split_ifs at k
    cases k; simp only [bad_key, List.getD_eq_getElem?_getD, a]; rfl
  · rintro u o m - ⟨_, k⟩
    simp at k
  · refine lt_of_eq_of_lt ((congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)) (by omega)
    rintro i ⟨z, a, k | ⟨_, _, ⟨⟩, _⟩⟩
    have := k i (if_pos (len ▸ (List.getElem?_eq_some_iff.1 a).1))
    simp [asked] at this
  · simp only [DF, Hon.calls, hon', List.flatMap_nil, List.append_nil]
    simp only [List.append_subset]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> intro z k <;> simp only [List.mem_append, k, true_or, or_true]
end WordVerifier
end HashSigs
