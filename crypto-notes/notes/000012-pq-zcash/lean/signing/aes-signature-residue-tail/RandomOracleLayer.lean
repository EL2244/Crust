import StateRestoration
/-! The random-oracle layer without a signer, over abstract points: lazy sampling, Col, reading back, Luck. -/
open Finset
namespace AesProofSig

/-- Points with an address and at most one slot of each type; slots point to lower ranks. rnd numbers the
rounds, path leads from a coin point to the one before. -/
structure Fmt (Pt Ad Dg Out : Type) where
  ad : Pt → Ad
  slot : Pt → Ad → Option Dg
  dg : Out → Dg
  rk : Ad → ℕ
  down : ∀ x a h, slot x a = some h → rk a < rk (ad x)
  rnd : Ad → ℕ
  path : Ad → Ad × List Ad

/-- What is read back below a digest. -/
inductive RT (Pt Ad Out : Type)
  | miss
  | node (x : Pt) (o : Out) (ch : Ad → RT Pt Ad Out)
/-- A protocol whose messages are points with what reads back below them, and whose coins are oracle outputs. -/
inductive HP (Msg Out : Type)
  | done (w : Prop)
  | round (next : Msg → Out → HP Msg Out)
/-- An oracle algorithm with at most Q queries (adversary and final verifier together). -/
inductive Alg (Pt Out : Type) : ℕ → Type
  | stop {Q} : Alg Pt Out Q
  | ask {Q} (x : Pt) (k : Out → Alg Pt Out Q) : Alg Pt Out (Q + 1)

variable {Pt Ad Dg Out Msg : Type} [Fintype Out] [DecidableEq Pt] [DecidableEq Ad] [DecidableEq Dg]
open Classical in
/-- Chance that W holds of the final log; new points get uniform outputs, old ones their stored output. -/
noncomputable def Alg.val (W : List (Pt × Out) → Prop) : {Q : ℕ} → Alg Pt Out Q → List (Pt × Out) → ℚ
  | _, .stop, l => if W l then 1 else 0
  | _, .ask x k, l => match l.lookup x with
    | some o => (k o).val W l
    | none => (∑ o, (k o).val W ((x, o) :: l)) / Fintype.card Out
lemma Alg.val_le_one (W) : ∀ {Q} (A : Alg Pt Out Q) l, A.val W l ≤ 1
  | _, .stop, l => by unfold Alg.val; split_ifs <;> norm_num
  | _, .ask x k, l => by
    unfold Alg.val; split
    · exact (k _).val_le_one W l
    · exact div_le_one_of_le₀ ((sum_le_sum fun c _ => (k c).val_le_one W _).trans (by simp)) (by positivity)
lemma Alg.bound {W G : List (Pt × Out) → Prop} {ε δ : ℚ} (h0 : 0 ≤ ε) (h1 : 0 ≤ δ) (hW : ∀ l, G l → ¬ W l)
    (hG : ∀ l x, G l → pr (fun o => ¬ G ((x, o) :: l)) ≤ ε + l.length * δ) :
    ∀ {Q} (A : Alg Pt Out Q) l, G l → A.val W l ≤ Q * ε + (Q * l.length + Q.choose 2) * δ
  | _, .stop, l, g => by unfold Alg.val; rw [if_neg (hW l g)]; positivity
  | _, @Alg.ask _ _ Q x k, l, g => by
    have c : (((Q + 1).choose 2 : ℕ) : ℚ) = Q + Q.choose 2 := by rw [Nat.choose_succ_succ' Q 1]; simp
    have p : (0:ℚ) ≤ l.length * δ := by positivity
    have p' : (0:ℚ) ≤ Q * δ := by positivity
    unfold Alg.val; split
    · refine ((k _).bound h0 h1 hW hG l g).trans ?_
      rw [c]; push_cast; nlinarith
    · have ih : ∀ o, ¬ ¬ G ((x, o) :: l) → (k o).val W ((x, o) :: l) ≤ Q * ε + (Q * (l.length + 1) + Q.choose 2) * δ := fun o ho => by
        have := (k o).bound h0 h1 hW hG _ (not_not.1 ho)
        rwa [List.length_cons, Nat.cast_succ] at this
      refine (avg_le (by positivity) (fun o => (k o).val_le_one W _) ih).trans ?_
      have := hG l x g
      rw [c]; push_cast; linarith

def HP.Doomed (ε : ℚ) : HP Msg Out → Prop
  | .done w => ¬ w
  | .round next => ∀ b, pr (fun o => ¬ (next b o).Doomed ε) ≤ ε
def HP.adv : HP Msg Out → Msg → Out → HP Msg Out
  | .done _, _, _ => .done False
  | .round next, b, o => next b o
lemma HP.adv_pr {ε : ℚ} (h0 : 0 ≤ ε) : ∀ (p : HP Msg Out), p.Doomed ε → ∀ b, pr (fun o => ¬ (p.adv b o).Doomed ε) ≤ ε
  | .done _, _, _ => (pr_false fun _ h => h id).le.trans h0
  | .round _, h, b => h b
/-- Parsers for the messages and readers for the coins of a protocol. A round with one possible coin may
take it as a constant (inr); it then has no coin point, and its message is read with the next one. -/
def Enc (Msg Out : Type) : Proto → Type
  | .done _ => Unit
  | @Proto.round M C _ next => (Msg → Option M) × ((Out → C) ⊕ C) × ∀ m c, Enc Msg Out (next m c)
def Fair : (p : Proto) → Enc Msg Out p → Prop
  | .done _, _ => True
  | @Proto.round _ _ _ next, e => e.2.1.elim (fun f => ∀ P, pr (fun o => P (f o)) ≤ pr P) (fun c0 => ∀ c, c = c0) ∧
      ∀ m c, Fair (next m c) (e.2.2 m c)
def flat : (p : Proto) → Enc Msg Out p → HP Msg Out
  | .done w, _ => .done w
  | @Proto.round _ _ _ next, e => .round fun b o => (e.1 b).elim (.done False) fun m =>
      e.2.1.elim (fun f => flat (next m (f o)) (e.2.2 m (f o))) fun c0 => (flat (next m c0) (e.2.2 m c0)).adv b o
theorem flat_doomed {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε < 1) : ∀ (p : Proto) (e : Enc Msg Out p) (n), Fair p e →
    Doomed p (List.replicate n ε) → (flat p e).Doomed ε
  | .done _, _, _, _, h => by simpa [Doomed, flat, HP.Doomed] using h
  | @Proto.round _ _ _ _, _, 0, _, h => h.elim
  | @Proto.round _ C _ next, (p, r, e), n + 1, f, h => fun b => by
    show pr (fun o => ¬ HP.Doomed ε ((p b).elim (.done False) fun m =>
      r.elim (fun f => flat (next m (f o)) (e m (f o))) fun c0 => (flat (next m c0) (e m c0)).adv b o)) ≤ ε
    rcases p b with _ | m
    · exact (pr_false fun _ h => h id).le.trans h0
    rcases r with r | c0
    · exact (pr_mono fun o a d => a (flat_doomed h0 h1 _ _ n (f.2 _ _) d)).trans
        ((f.1 fun c => ¬ Doomed (next m c) (List.replicate n ε)).trans (h m))
    · refine HP.adv_pr h0 _ (flat_doomed h0 h1 _ _ n (f.2 m c0) (by_contra fun d => ?_)) b
      have : Nonempty C := ⟨c0⟩
      have t := pr_total fun _ : C => ()
      rw [Fintype.sum_unique] at t
      exact absurd (t.ge.trans ((pr_mono fun c _ => f.1 c ▸ d).trans (h m))) (not_le.2 h1)

namespace Fmt
variable (F : Fmt Pt Ad Dg Out)
def find (l : List (Pt × Out)) (a : Ad) (h : Dg) : Option (Pt × Out) := l.find? fun e => F.ad e.1 = a ∧ F.dg e.2 = h
omit [Fintype Out] [DecidableEq Pt] in
lemma find_some {l a h e} (q : F.find l a h = some e) : e ∈ l ∧ F.ad e.1 = a ∧ F.dg e.2 = h :=
  ⟨List.mem_of_find?_eq_some q, by simpa using List.find?_some q⟩
/-- Read back below the slots of x; a missing entry is erased. -/
def back (l : List (Pt × Out)) (x : Pt) (a : Ad) : RT Pt Ad Out :=
  match hs : F.slot x a with
  | none => .miss
  | some h => match hf : F.find l a h with
    | none => .miss
    | some e => .node e.1 e.2 (back l e.1)
termination_by F.rk (F.ad x)
decreasing_by exact (congrArg F.rk (F.find_some hf).2.1).trans_lt (F.down _ _ _ hs)
lemma back_eq (l x a) : F.back l x a = ((F.slot x a).bind (F.find l a)).elim .miss fun e => .node e.1 e.2 (F.back l e.1) := by
  rw [back]; split
  · next h => simp [h]
  · next h => split <;> next h' => simp [h, h']
/-- The new value meets an earlier value or slot of its type. -/
def Col (l : List (Pt × Out)) (x : Pt) (o : Out) : Prop :=
  ∃ e ∈ l, (if F.ad e.1 = F.ad x then some (F.dg e.2) else F.slot e.1 (F.ad x)) = some (F.dg o)
lemma col_pr {δ : ℚ} (h1 : 0 ≤ δ) (hd : ∀ h, pr (fun o => F.dg o = h) ≤ δ) (l x) : pr (F.Col l x) ≤ l.length * δ := by
  classical
  refine (pr_mono fun o ⟨e, a, b⟩ => ⟨e, List.mem_toFinset.2 a, b⟩).trans ((pr_union l.toFinset _ (e := δ) fun e _ => ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast l.toFinset_card_le) h1))
  cases (if F.ad e.1 = F.ad x then some (F.dg e.2) else F.slot e.1 (F.ad x)) with
  | none => exact (pr_false (by simp)).le.trans h1
  | some h => exact (pr_mono fun o q => (Option.some.inj q).symm).trans (hd h)
/-- Without Col, what reads back below an old point, or below the new one, does not change. -/
theorem back_stable {l x o} (nc : ¬ F.Col l x o) (y : Pt) (hy : y = x ∨ ∃ o', (y, o') ∈ l) :
    F.back ((x, o) :: l) y = F.back l y := by
  funext a
  rw [back_eq, back_eq]
  cases hs : F.slot y a with
  | none => rfl
  | some h =>
    have d := F.down _ _ _ hs
    have : F.find ((x, o) :: l) a h = F.find l a h := by
      refine List.find?_cons_of_neg ?_
      simp only [decide_eq_true_eq]
      rintro ⟨rfl, rfl⟩
      rcases hy with rfl | ⟨o', m⟩
      · omega
      · exact nc ⟨_, m, by rw [if_neg fun e : F.ad y = F.ad x => by rw [e] at d; omega]; exact hs⟩
    simp only [Option.bind_some, this]
    cases hf : F.find l a h with
    | none => rfl
    | some e =>
      have := (F.find_some hf).2.1
      simp only [Option.elim_some]
      rw [back_stable nc e.1 (.inr ⟨e.2, (F.find_some hf).1⟩)]
termination_by F.rk (F.ad y)
decreasing_by rw [this]; exact d

def follow (ch : Ad → RT Pt Ad Out) (a : Ad) : List Ad → RT Pt Ad Out
  | [] => ch a
  | b :: bs => match ch a with
    | .miss => .miss
    | .node _ _ ch' => follow ch' b bs
lemma follow_back (l) : ∀ (as : List Ad) x a {y o ch}, follow (F.back l x) a as = .node y o ch → (y, o) ∈ l ∧ ch = F.back l y := by
  have one : ∀ x a {y o ch}, F.back l x a = .node y o ch → (y, o) ∈ l ∧ ch = F.back l y := fun x a y o ch h => by
    rw [back_eq] at h
    cases q : (F.slot x a).bind (F.find l a) with
    | none => simp [q] at h
    | some e =>
      simp only [q, Option.elim_some, RT.node.injEq] at h
      obtain ⟨_, _, q⟩ := Option.bind_eq_some_iff.1 q
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨(F.find_some q).1, rfl⟩
  intro as
  induction as with
  | nil => exact one
  | cons b bs ih =>
    intro x a y o ch h
    unfold follow at h
    split at h
    · simp at h
    · next q => rw [(one _ _ q).2] at h; exact ih _ _ h

variable (start : Pt × (Ad → RT Pt Ad Out) → HP (Pt × (Ad → RT Pt Ad Out)) Out)
/-- The state before the coin of round i: the start state is read off the first coin point (statement and
table); later states follow the chain back. -/
def pre : ℕ → Pt × (Ad → RT Pt Ad Out) → HP (Pt × (Ad → RT Pt Ad Out)) Out
  | 0, b => start b
  | i + 1, b => match follow b.2 (F.path (F.ad b.1)).1 (F.path (F.ad b.1)).2 with
    | .miss => .done False
    | .node y o ch => if F.rnd (F.ad y) = i then (pre i (y, ch)).adv (y, ch) o else .done False
def post (l : List (Pt × Out)) (e : Pt × Out) := (F.pre start (F.rnd (F.ad e.1)) (e.1, F.back l e.1)).adv (e.1, F.back l e.1) e.2
def Uniq (l : List (Pt × Out)) : Prop := ∀ e ∈ l, F.find l (F.ad e.1) (F.dg e.2) = some e

/-- One new point: Luck costs eps, Col costs delta for each older point. -/
lemma rom_step {ε δ : ℚ} (h0 : 0 ≤ ε) (h1 : 0 ≤ δ) (hd : ∀ h, pr (fun o => F.dg o = h) ≤ δ) (hs : ∀ b, (start b).Doomed ε)
    (l x) (g : F.Uniq l ∧ ∀ e ∈ l, (F.post start l e).Doomed ε) :
    pr (fun o => ¬ (F.Uniq ((x, o) :: l) ∧ ∀ e ∈ (x, o) :: l, (F.post start ((x, o) :: l) e).Doomed ε)) ≤ ε + l.length * δ := by
  have pd : (F.pre start (F.rnd (F.ad x)) (x, F.back l x)).Doomed ε := by
    cases F.rnd (F.ad x) with
    | zero => exact hs _
    | succ i =>
      unfold pre; split
      · exact id
      · next y o ch q =>
        obtain ⟨m, rfl⟩ := F.follow_back l _ _ _ q
        split_ifs with r
        · subst r; exact g.2 (y, o) m
        · exact id
  have or : ∀ P R : Out → Prop, pr (fun o => P o ∨ R o) ≤ pr P + pr R := fun P R => by
    simp only [pr_eq_sum, ← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun o _ => ?_) (by positivity)
    by_cases p : P o <;> by_cases r : R o <;> simp [p, r]
  refine (pr_mono fun o ho => ?_).trans ((or (fun o => ¬ ((F.pre start (F.rnd (F.ad x)) (x, F.back l x)).adv (x, F.back l x) o).Doomed ε) (F.Col l x)).trans
    (add_le_add (HP.adv_pr h0 _ pd (x, F.back l x)) (F.col_pr h1 hd l x)))
  by_contra z
  obtain ⟨z1, nc⟩ := not_or.1 z
  refine ho ⟨fun e m => ?_, fun e m => ?_⟩ <;> rcases List.mem_cons.1 m with rfl | m
  · exact List.find?_cons_of_pos (by simp)
  · refine (List.find?_cons_of_neg ?_).trans (g.1 e m)
    simp only [decide_eq_true_eq]
    exact fun q => nc ⟨e, m, by rw [if_pos q.1.symm, q.2]⟩
  · rw [post, F.back_stable nc _ (.inl rfl)]; exact not_not.1 z1
  · rw [post, F.back_stable nc _ (.inr ⟨e.2, m⟩)]; exact g.2 e m

/-- ROM soundness without a signer. If every start state is doomed, then after Q queries, except with
Q eps + C(Q, 2) delta, preimages are unique and no logged coin point ends in a win. -/
theorem rom {ε δ : ℚ} (h0 : 0 ≤ ε) (h1 : 0 ≤ δ) (hd : ∀ h, pr (fun o => F.dg o = h) ≤ δ) (hs : ∀ b, (start b).Doomed ε)
    {Q} (A : Alg Pt Out Q) :
    A.val (fun l => ¬ F.Uniq l ∨ ∃ e ∈ l, ∃ w : Prop, F.post start l e = .done w ∧ w) [] ≤ Q * ε + Q.choose 2 * δ := by
  have := Alg.bound (G := fun l => F.Uniq l ∧ ∀ e ∈ l, (F.post start l e).Doomed ε) h0 h1
    (W := fun l => ¬ F.Uniq l ∨ ∃ e ∈ l, ∃ w : Prop, F.post start l e = .done w ∧ w) ?_ (F.rom_step start h0 h1 hd hs) A [] (by simp [Uniq])
  · simpa using this
  · rintro l ⟨u, d⟩ (h | ⟨e, m, w, q, t⟩)
    · exact h u
    · have := d e m; rw [q] at this; exact this t

/-- A chain of logged calls, each filling a slot of the one before (a verifier's path). -/
def Links (l : List (Pt × Out)) : Pt → List (Pt × Out) → Prop
  | _, [] => True
  | x, e :: es => e ∈ l ∧ F.slot x (F.ad e.1) = some (F.dg e.2) ∧ Links l e.1 es
/-- With unique preimages, the verifier's path is the path that is read: opened leaves are entries of the
table, and the chain it replays is the one read back. -/
theorem links_read {l} (u : F.Uniq l) : ∀ (es : List (Pt × Out)) x e, F.Links l x (e :: es) →
    follow (F.back l x) (F.ad e.1) (es.map fun e => F.ad e.1) =
      .node (es.getLastD e).1 (es.getLastD e).2 (F.back l (es.getLastD e).1)
  | [], x, e, h => by simp [follow, back_eq, h.2.1, u e h.1]
  | e' :: es, x, e, h => by
    have : F.back l x (F.ad e.1) = .node e.1 e.2 (F.back l e.1) := by rw [back_eq]; simp [h.2.1, u e h.1]
    simp only [List.map_cons, follow, this, List.getLastD_cons]
    exact links_read u es e.1 e' h.2.2

/-- The verifier's coin points, newest first: each is linked to the one before along its path. -/
def Chain (l : List (Pt × Out)) : Pt × Out → List (Pt × Out) → Prop
  | e, [] => F.rnd (F.ad e.1) = 0
  | e, e' :: cs => F.rnd (F.ad e.1) = cs.length + 1 ∧ (∃ d ds, F.Links l e.1 (d :: ds) ∧ ds.getLastD d = e' ∧
      F.path (F.ad e.1) = (F.ad d.1, ds.map fun e => F.ad e.1)) ∧ Chain l e' cs
/-- Then the state that is read back is the replay of the chain from the start state of its first point. -/
theorem post_chain {l} (u : F.Uniq l) : ∀ (cs : List (Pt × Out)) e, F.Chain l e cs → F.post start l e =
    (e :: cs).foldr (fun c p => p.adv (c.1, F.back l c.1) c.2) (start ((cs.getLastD e).1, F.back l (cs.getLastD e).1))
  | [], e, h => by rw [post, h]; rfl
  | e' :: cs, e, ⟨r, ⟨d, ds, k, g, p⟩, h⟩ => by
    have r' : F.rnd (F.ad e'.1) = cs.length := by cases cs; exacts [h, h.1]
    rw [List.foldr_cons, List.getLastD_cons, ← post_chain u cs e' h, post, r, pre]
    simp only [p, F.links_read u ds e.1 d k, g, r', if_true, post]
end Fmt

/-- Witness: one round with error 1/2; the hypotheses of rom hold and a one-query log wins. -/
example : let F : Fmt Unit Unit Bool Bool := ⟨id, fun _ _ => none, id, fun _ => 0, by simp, fun _ => 0, fun _ => ((), [])⟩
    let start : Unit × (Unit → RT Unit Unit Bool) → HP (Unit × (Unit → RT Unit Unit Bool)) Bool :=
      fun _ => .round fun _ o => .done (o = true)
    (∀ h, pr (fun o => F.dg o = h) ≤ 1 / 2) ∧ (∀ b, (start b).Doomed (1 / 2)) ∧
      ∃ w : Prop, F.post start [((), true)] ((), true) = .done w ∧ w := by
  have u : ∀ h : Bool, pr (fun o => o = h) ≤ 1 / 2 := fun h => by simpa using (Unif.bij Function.bijective_id h).le
  exact ⟨u, fun _ _ => (pr_mono fun o h => not_not.1 h).trans (u true), _, rfl, rfl⟩
end AesProofSig
#print axioms AesProofSig.Fmt.post_chain
#print axioms AesProofSig.flat_doomed
#print axioms AesProofSig.Fmt.rom
#print axioms AesProofSig.Fmt.links_read
