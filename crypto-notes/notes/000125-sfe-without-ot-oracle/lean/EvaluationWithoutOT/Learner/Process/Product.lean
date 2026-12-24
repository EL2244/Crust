import EvaluationWithoutOT.Learner.Process.Pairing

/-!
# The product property (Lemmas 7.5 and 9.1)

The probability that two views occur together has one factor for the keys and one for each header. The factor of a
header splits between the parties. Either they find different sessions, or they find the same one and Eve's observations
separate them.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs : Type} (E : Setting Addr Req Ans Obs) (M : List Mark) (O₀ : Tables Addr)

/-- The law of any session with the header `H`. -/
def headerLaw (H : Header) : Law (Addr → ℕ) :=
  (resolveWith E.S M (E.knownKeys M) O₀ H).elim (E.S H.κ).sessionLaw fun sk => E.μ.map (session · H.κ sk)

/-- The probability that such a session explains Eve's sights and one party's log. -/
def weight (log : Log Req Ans) (H : Header) : ℝ :=
  (headerLaw E M O₀ H).pr fun x => E.Seen M O₀ H x ∧ E.Explains log H x

namespace Pairing
variable {E M O₀} {P P' : Pairing E M O₀} {O₁ : Tables Addr} {H : Header} {sk : Role → ℕ} {T : Finset Header}

/-! ## The factor of one header -/

variable (P) in
/-- A part that depends on Alice's log, times a part that depends on Bob's. -/
def factor (H : Header) : ℝ :=
  weight E M O₀ (P.log alice) H * weight E M O₀ (P.log bob) H / (headerLaw E M O₀ H).pr (E.Seen M O₀ H)

/-- No cell of a session with a hidden key has been fixed. -/
theorem fresh {K : Set Key} (small : H.κ ≤ E.s) (found : resolveWith E.S M K O₁ H = some sk)
    (hidden : ¬∀ j, ⟨H.κ, j, sk j⟩ ∈ E.knownKeys M) : E.μ.map (session · H.κ sk) = (E.S H.κ).sessionLaw :=
  E.learnable.source.fresh _ (small.trans E.s_le_Y) sk (fun j => (finds_of_resolves found j).1.1)
    ((not_forall.1 hidden).imp fun _ => mt Or.inl)

theorem KeysFit.headerLaw_eq (h : P.KeysFit O₁) (small : H.κ ≤ E.s)
    (found : resolveWith E.S M (E.knownKeys M) O₁ H = some sk) : headerLaw E M O₀ H = E.μ.map (session · H.κ sk) := by
  obtain ⟨sk₀, found₀, st⟩ := h.alike_public.symm.sameStatus found
  rw [headerLaw, found₀, Option.elim_some]
  by_cases all : ∀ j, ⟨H.κ, j, sk j⟩ ∈ E.knownKeys M
  · rw [show sk = sk₀ from funext fun j =>
      h.alike_public.symm.same (finds_of_resolves found j) (finds_of_resolves found₀ j) (all j)]
  · rw [fresh small found all, fresh small found₀ fun all₀ =>
      all fun j => (Set.ext_iff.1 (congrArg Status.known st) j).1 (all₀ j)]

theorem KeysFit.onlyAt (h : P.KeysFit O₁) (found : resolveWith E.S M (E.knownKeys M) O₁ H = some sk) :
    P.OnlyAt O₁ H sk :=
  fun p _ e => Option.some.inj (e.symm.trans (h.finds_public found p))

/-- Eve has noted every word that both parties have presented. -/
theorem noted_of_presented {w : Word} (shared : ∀ p, w ∈ (E.A H.κ).presented (P.dealings H sk p)) :
    Marked M (.noted H w) := by
  have mem (p) : Item.noted H w ∈ E.fine (P.log p) := by
    obtain ⟨c, hc, pre⟩ := shared p
    obtain ⟨e, he, shown, hq, -⟩ := (P.occurs p).fits.query hc
    exact ⟨e, he, .inr ⟨H, shown, c.req, w, hq, pre, rfl⟩⟩
  exact (P.separate _ (mem _) (mem _)).resolve_right (by simp)

/-- If each party has a private key of a session that Eve finds, then she knows that. -/
theorem KeysFit.split (h : P.KeysFit O₁) (found : resolveWith E.S M (E.knownKeys M) O₁ H = some sk)
    (more : ∀ p, (P.dealings H sk p).has ≠ (status E.known M H sk).known) : (status E.known M H sk).split := by
  have owns (p) : ∃ j, owner M (H.key j) = some p := by
    by_contra no
    refine more p (Set.ext fun j => ⟨fun hj => ?_, Or.inl⟩)
    cases own : owner M (H.key j) with
    | none => exact (finds_of_resolves found j).2 own
    | some o =>
      rcases Bool.eq_or_eq_not o p with rfl | rfl
      · exact absurd ⟨j, own⟩ no
      · exact (h.good.separate_other p).known hj (h.owned own (finds_of_resolves found j).1)
  obtain ⟨i, hi⟩ := owns alice
  obtain ⟨j, hj⟩ := owns bob
  cases i <;> cases j
  exacts [absurd (hi.symm.trans hj) (by simp), ⟨_, hi, hj⟩, ⟨_, hj, hi⟩, absurd (hi.symm.trans hj) (by simp)]

/-- In a session that Eve finds, the two parties' answers are independent given what she has seen. -/
theorem KeysFit.separates (h : P.KeysFit O₁) (small : H.κ ≤ E.s)
    (found : resolveWith E.S M (E.knownKeys M) O₁ H = some sk) :
    ((headerLaw E M O₀ H).pr fun x => E.Seen M O₀ H x ∧ E.Explains (P.log alice) H x ∧ E.Explains (P.log bob) H x) *
      (headerLaw E M O₀ H).pr (E.Seen M O₀ H) = weight E M O₀ (P.log alice) H * weight E M O₀ (P.log bob) H := by
  by_cases touched : Touched M H
  swap
  · -- Eve has not even noted the empty word, so one of the parties has made no call.
    obtain ⟨p, hp⟩ := not_forall.1 fun shared => touched ⟨[], .inl (noted_of_presented (P := P) (sk := sk) shared)⟩
    have idle (x) : E.Explains (P.log p) H x := fun c hc => absurd ⟨c, hc, List.nil_prefix⟩ hp
    cases p <;> simp only [weight, idle, true_and, and_true, mul_comm]
  -- Otherwise the analysis of a single session applies.
  have only := h.onlyAt found
  have law := h.headerLaw_eq small found
  have indep : IndepCells (headerLaw E M O₀ H) :=
    law ▸ E.indep.comp (e := Cell.data H.κ sk) fun _ _ e => by cases e; rfl
  refine (E.sound small).separates _ (status E.known M H sk) indep
    (fun hidden => law.trans (fresh small found fun all => hidden (Set.eq_univ_of_forall all))) _ _
    (h.possible only alice) (h.possible only bob) (fun j hj => P.separate.known hj.1 hj.2)
    (fun w hw => noted_of_presented (Bool.forall_bool.2 hw)) (fun ha hb => h.split found (Bool.forall_bool.2 ⟨ha, hb⟩))
    _ (h.isPublic only) fun x y hx hy => ?_
  obtain ⟨sk₀, found₀, st⟩ := h.alike_public.symm.sameStatus found
  rw [← st, hx M (List.suffix_refl M) touched _ found₀, hy M (List.suffix_refl M) touched _ found₀]

theorem pr_explained_of_found (h : P.KeysFit O₁) (small : H.κ ≤ E.s)
    (found : resolveWith E.S M (E.knownKeys M) O₁ H = some sk) : E.μ.pr (P.Explained O₁ H) = P.factor H := by
  have event : E.μ.pr (P.Explained O₁ H) = (headerLaw E M O₀ H).pr fun x =>
      E.Seen M O₀ H x ∧ E.Explains (P.log alice) H x ∧ E.Explains (P.log bob) H x := by
    rw [h.headerLaw_eq small found, Law.pr_map]
    exact E.μ.pr_congr fun O => by rw [h.explained_iff (h.onlyAt found), Bool.forall_bool]
  rw [event, factor]
  rcases eq_or_ne ((headerLaw E M O₀ H).pr (E.Seen M O₀ H)) 0 with zero | pos
  · rw [zero, div_zero]
    exact le_antisymm ((Law.pr_mono _ fun _ => And.left).trans zero.le) (Law.pr_nonneg ..)
  · exact (eq_div_iff pos).2 (h.separates small found)

/-- If Eve does not find the session, then the parties do not find the same one. -/
theorem pr_explained_of_not_found (h : P.KeysFit O₁) (small : H.κ ≤ E.s)
    (lost : resolveWith E.S M (E.knownKeys M) O₁ H = none) : E.μ.pr (P.Explained O₁ H) = P.factor H := by
  have missing {sk : Role → ℕ} (finds : ∀ j, E.Finds M (E.knownKeys M) O₁ (H.key j) (sk j)) : False :=
    absurd (lost.symm.trans (h.alike_public.right.resolves finds)) (by simp)
  let Own (p : Party) (O : Tables Addr) :=
    ∀ sk, resolveWith E.S M (P.has p) O₁ H = some sk → E.Explains (P.log p) H (session O H.κ sk)
  -- Each party's session is fresh.
  have each (p) : E.μ.pr (Own p) = weight E M O₀ (P.log p) H := by
    simp only [weight, h.seen_of_unresolved lost, true_and, headerLaw, h.alike_public.symm.unresolved lost,
      Option.elim_none]
    cases found : resolveWith E.S M (P.has p) O₁ H with
    | none => simp [Own, h.explains_of_unresolved found]
    | some sk =>
      have law := fresh small found fun all => missing fun j => ⟨(finds_of_resolves found j).1, fun _ => all j⟩
      simp [Own, found, ← law]
  -- Alice's event depends on the cells of her session, and Bob's does not.
  rw [factor, Law.pr_eq_one _ (h.seen_of_unresolved lost), div_one, ← each, ← each,
    ← E.indep.pr_and (T := {c | ∃ sk a, c = .data H.κ sk a ∧ resolveWith E.S M (P.has alice) O₁ H = some sk})]
  · exact E.μ.pr_congr fun O => ⟨fun e => ⟨e.2 _, e.2 _⟩, fun e => ⟨by simp [lost], Bool.forall_bool.2 e⟩⟩
  · refine fun x y same => propext (forall₂_congr fun sk found => ?_)
    rw [show session x H.κ sk = session y H.κ sk from funext fun a => same _ ⟨sk, a, rfl, found⟩]
  · refine fun x y same => propext (forall₂_congr fun sk found => ?_)
    refine (congrArg _ (funext fun a => same _ ?_)).to_iff
    rintro ⟨_, _, ⟨⟩, found'⟩
    exact missing fun j => ⟨(finds_of_resolves found j).1,
      fun own => P.separate.known ((finds_of_resolves found' j).2 own) ((finds_of_resolves found j).2 own)⟩

/-! ## All headers -/

variable (P) in
/-- `T` contains every header about which anybody has learned anything. -/
structure Covers (T : Finset Header) : Prop where
  small : ∀ H ∈ T, H.κ ≤ E.s
  touched : ∀ H, Touched M H → H ∈ T
  called : ∀ p H, ∀ c ∈ calls (P.log p) H, H ∈ T

theorem exists_covers (P P' : Pairing E M O₀) (small : ∀ m ∈ M, m.item.Small E.s E.t) :
    ∃ T, P.Covers T ∧ P'.Covers T := by
  classical
  let logs := P.log alice ++ P.log bob ++ P'.log alice ++ P'.log bob
  have asked := (Few.list logs).bind (f := fun e => {H | ∃ shown r, e.query = .ask H shown r})
    fun _ _ => Few.subsingleton fun H ⟨_, _, e⟩ H' ⟨_, _, e'⟩ => (Query.ask.inj (e.symm.trans e')).1
  obtain ⟨T, -, all⟩ := ((few_touched M).union asked).exists_finset
  have covers (Q : Pairing E M O₀) (sub : ∀ p, ∀ e ∈ Q.log p, e ∈ logs) : Q.Covers (T.filter (·.κ ≤ E.s)) :=
    { small := fun _ hH => (Finset.mem_filter.1 hH).2
      touched := fun H hH => Finset.mem_filter.2 ⟨all.subset (.inl hH), hH.small small⟩
      called := fun p H c ⟨e, he, shown, r, hq, _⟩ =>
        Finset.mem_filter.2 ⟨all.subset (.inr ⟨e, sub p e he, shown, r, hq⟩),
          by simpa [hq, Query.κ] using ((Q.occurs p).before e he).allowed.small⟩ }
  refine ⟨_, covers P ?_, covers P' ?_⟩ <;> rintro (_ | _) e he <;> simp [logs, he]

/-- The product formula. -/
theorem Covers.pr_happens (covers : P.Covers T) : E.μ.pr P.Happens = E.μ.pr P.KeysFit * ∏ H ∈ T, P.factor H := by
  by_cases some : ∃ O₁, P.KeysFit O₁
  swap
  · rw [Law.pr_eq_zero _ (not_exists.1 some), zero_mul]
    exact Law.pr_eq_zero _ fun O e => some ⟨O, e.keysFit⟩
  obtain ⟨O₁, h⟩ := some
  have event (O) : P.Happens O ↔ P.KeysFit O ∧ ∀ H ∈ T, P.Explained O₁ H O :=
    (happens_iff h).trans (and_congr_right fun _ => ⟨fun e H _ => e H, fun e H =>
      ⟨fun sk found M' early touched =>
        (e H (covers.touched H (touched_mono early touched))).1 sk found M' early touched,
      fun p sk found c hc => (e H (covers.called p H c hc)).2 p sk found c hc⟩⟩)
  rw [E.μ.pr_congr event, E.indep.pr_and dependsOn_keysFit (dependsOn_all_explained (· ∈ T)),
    E.indep.pr_forall T (fun _ _ => dependsOn_explained) fun _ _ _ _ _ => eq_of_mem_cellsOf]
  refine congrArg _ (Finset.prod_congr rfl fun H hH => ?_)
  cases found : resolveWith E.S M (E.knownKeys M) O₁ H
  exacts [pr_explained_of_not_found h (covers.small H hH) found, pr_explained_of_found h (covers.small H hH) found]

/-! ## Crossing two pairs of logs -/

/-- Alice's log from `P` with Bob's log from `P'`. -/
protected def cross (P P' : Pairing E M O₀) (separate : E.Separate M (P.log alice) (P'.log bob)) : Pairing E M O₀ where
  log p := (cond p P' P).log p
  witness p := (cond p P' P).witness p
  occurs p := (cond p P' P).occurs p
  separate := separate
  clear := P.clear

protected theorem Covers.cross (covers : P.Covers T) (covers' : P'.Covers T) (h) : (P.cross P' h).Covers T :=
  ⟨covers.small, covers.touched, Bool.forall_bool.2 ⟨covers.called alice, covers'.called bob⟩⟩

open Classical in
/-- The crossed logs say what `P'` says about a private key of either Bob, and what `P` says about any other key. -/
theorem keyFits_cross (h) (h' : E.Separate M (P'.log alice) (P.log bob)) (k : Key) (v : ℕ) :
    (P.cross P' h).KeyFits k v ↔
      if k ∉ E.knownKeys M ∧ (k ∈ P.has bob ∨ k ∈ P'.has bob) then P'.KeyFits k v else P.KeyFits k v := by
  have shared : k ∈ P.has alice ∨ k ∈ P'.has alice → k ∈ P.has bob ∨ k ∈ P'.has bob → k ∈ E.knownKeys M := by
    rintro (a | a) (b | b)
    exacts [P.separate.known a b, h.known a b, h'.known a b, P'.separate.known a b]
  have known (hk : k ∈ E.knownKeys M) :
      k ∈ P.has bob ∧ k ∈ P'.has bob ∧ P.witness bob (.gen k) = P'.witness bob (.gen k) :=
    ⟨.inl hk, .inl hk, ((P.occurs bob).sights.gen hk).trans ((P'.occurs bob).sights.gen hk).symm⟩
  simp only [KeyFits, Bool.forall_bool, has, Pairing.cross, Bool.cond_true, Bool.cond_false, alice, bob] at *
  grind

/-- For the keys, crossing is an exchange of Bob's private keys between two independent tables. -/
theorem pr_keysFit_cross (h h') :
    E.μ.pr P.KeysFit * E.μ.pr P'.KeysFit = E.μ.pr (P.cross P' h).KeysFit * E.μ.pr (P'.cross P h').KeysFit := by
  classical
  let T : Set (Cell Addr) := {c | ∃ k, c = .gen k ∧ k ∉ E.knownKeys M ∧ (k ∈ P.has bob ∨ k ∈ P'.has bob)}
  rw [← Law.pr_prod_and, ← Law.pr_prod_and, Law.pr_eq, Law.pr_eq, Law.ex_prod, Law.ex_prod, ← E.indep.ex_swap T]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun y => if_congr ?_ rfl rfl
  simp only [KeysFit, ← forall_and, keyFits_cross h h', keyFits_cross h' h]
  refine forall_congr' fun k => ?_
  have mem : Cell.gen k ∈ T ↔ k ∉ E.knownKeys M ∧ (k ∈ P.has bob ∨ k ∈ P'.has bob) := by simp [T]
  simp only [Set.piecewise, mem, or_comm (a := k ∈ P'.has bob)]
  split_ifs
  exacts [and_comm, .rfl]

/-- **The product property.** -/
theorem pr_happens_cross (P P' : Pairing E M O₀) (small : ∀ m ∈ M, m.item.Small E.s E.t) (h h') :
    E.μ.pr P.Happens * E.μ.pr P'.Happens = E.μ.pr (P.cross P' h).Happens * E.μ.pr (P'.cross P h').Happens := by
  obtain ⟨T, covers, covers'⟩ := exists_covers P P' small
  rw [covers.pr_happens, covers'.pr_happens, (covers.cross covers' h).pr_happens, (covers'.cross covers h').pr_happens,
    mul_mul_mul_comm, mul_mul_mul_comm (E.μ.pr (P.cross P' h).KeysFit), pr_keysFit_cross h h',
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun H _ => by simp only [factor, Pairing.cross, Bool.cond_true, Bool.cond_false]; ring)

end Pairing
end EvaluationWithoutOT.Process
