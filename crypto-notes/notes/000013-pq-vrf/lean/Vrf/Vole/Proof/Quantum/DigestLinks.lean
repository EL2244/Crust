import Vrf.Vole.Proof.Quantum.Gaps
/-! # The prover's digest points as functions of the digests -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
def Pt.isDigest : Pt R X → Prop | .first .. | .second .. | .next .. | .third .. => True | _ => False
/-- A digest as the answer at a point. -/
def Pt.dig : (z : Pt R X) → X.D → Option z.Ans
  | .first .., y | .second .., y | .next .., y | .third .., y => some y
  | .salt .., _ | .coins .., _ | .keyed .., _ | .node .., _ | .leaf .., _ | .label .., _ | .one _, _ | .ask .., _ | .chi _, _
  | .grind .., _ | .delta .., _ => none
/-- The digest that starts a point, and its number. The last digest has the number top. -/
def Pt.after (z : Pt R X) (top : ℕ := R.more + 2) : Option (ℕ × X.D) := match z with
  | .second h .. => some (0, h)
  | .next k h _ => some (R.more - k, h)
  | .third h .. => some (R.more + 1, h)
  | .grind h _ | .delta h _ => some (top, h)
  | _ => none
theorem Pt.after_none {z : Pt R X} {top} : z.after top = none ↔ z.after = none := by cases z <;> simp [Pt.after]
/-- The number of the last digest. -/
def Ending.top (ζ : Ending X) (R : Rel S.K S.Wit S.Pad) : ℕ := match ζ with | .two | .least .. => R.more + 1 | _ => R.more + 2
theorem Ending.top_le (ζ : Ending X) : R.more + 1 ≤ ζ.top R ∧ ζ.top R ≤ R.more + 2 := by cases ζ <;> simp [Ending.top]
def Pt.isAsk : Pt R X → Prop | .one _ | .ask .. | .chi _ => True | _ => False
theorem Pt.dig_equiv {z : Pt R X} (h : z.isDigest) : ∃ e : X.D ≃ z.Ans, ∀ y, z.dig y = some (e y) := by
  cases z <;> first | exact h.elim | exact ⟨.refl _, fun _ => rfl⟩
def Tab.one (g : Tab X R) (h : X.D) : R.Mat × R.Ch := g (.one h)
def Tab.ask (g : Tab X R) (k : ℕ) (h : X.D) : R.Ch := g (.ask (Fin.ofNat _ k) h)
def Tab.chi (g : Tab X R) (h : X.D) : R.NH → S.K := g (.chi h)
theorem Tab.asks {g g' : Tab X R} (h : ∀ z, z.isAsk → g z = g' z) : g.one = g'.one ∧ g.ask = g'.ask ∧ g.chi = g'.chi :=
  ⟨funext fun _ => h (.one _) trivial, funext₂ fun _ _ => h (.ask ..) trivial, funext fun _ => h (.chi _) trivial⟩
/-- What the chain takes. -/
structure Chat (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) where
  (s : R.St) (σ : X.Salt) (f : S.First) (m0 : R.M0) (say : List R.Ch → R.Msg) (u v : S.Tags)
namespace Chat
variable (t : Chat R X) (g : Tab X R) (hs : ℕ → X.D)
def said : ℕ → List (R.Ch × R.Msg)
  | 0 => [((g.one (hs 0)).2, t.say [(g.one (hs 0)).2])]
  | i + 1 => let c := g.ask (R.more - 1 - i) (hs (i + 1)); (c, t.say (c :: (said i).map Prod.fst)) :: said i
def coef (i : ℕ) := Rel.coeffA (R.batch t.s t.m0 (t.said g hs i) (g.chi (hs (i + 1)))) t.u t.v
def line (w : S.Tags) (n : ℕ) := R.lines (g.one (hs 0)).1 w fun k => along (R.quad t.s t.m0 k) t.u.1 t.v.1 n
/-- The point of the call j, where the calls before it gave hs. -/
def link : ℕ → Pt R X
  | 0 => .first (if X.binds then some t.s else none) t.σ t.f t.m0
  | 1 => .second (hs 0) (t.line g hs t.u 1) (t.line g hs t.v 2) (t.say [(g.one (hs 0)).2])
  | i + 2 => if i < R.more then .next (Fin.ofNat _ (R.more - 1 - i)) (hs (i + 1))
      (t.say (g.ask (R.more - 1 - i) (hs (i + 1)) :: (t.said g hs i).map Prod.fst))
    else .third (hs (i + 1)) (fun k => t.coef g hs i (k + 1)) (t.coef g hs i 0)
/-- The table G answers the first n calls by hs. -/
def Gives (G : Tab X R) (n : ℕ) : Prop := ∀ i < n, (t.link g hs i).dig (hs i) = some (G (t.link g hs i))
variable {t g hs} {g' : Tab X R} {hs' : ℕ → X.D}
theorem said_congr (h : ∀ z, z.isAsk → g z = g' z) (i) (e : ∀ j ≤ i, hs j = hs' j) : t.said g hs i = t.said g' hs' i := by
  induction i with
  | zero => simp only [said, e 0 le_rfl, Tab.asks h]
  | succ i ih => simp only [said, ih fun j n => e j (by omega), e (i + 1) le_rfl, Tab.asks h]
theorem link_congr (h : ∀ z, z.isAsk → g z = g' z) (i) (e : ∀ j < i, hs j = hs' j) : t.link g hs i = t.link g' hs' i := by
  match i with
  | 0 => rfl
  | 1 => simp only [link, line, e 0 one_pos, Tab.asks h]
  | i + 2 =>
    simp only [link, coef, said_congr (t := t) h i fun j n => e j (by omega), e (i + 1) (by omega), Tab.asks h]
theorem link_digest (i) : (t.link g hs i).isDigest ∧ digestJ t.σ (t.link g hs i) := by
  match i with
  | 0 => exact ⟨trivial, rfl⟩
  | 1 => exact ⟨trivial, trivial⟩
  | i + 2 => rw [link]; split <;> exact ⟨trivial, trivial⟩
theorem link_after {i top} (n : i < R.more + 2) : (t.link g hs (i + 1)).after top = some (i, hs i) := by
  match i with
  | 0 => rfl
  | i + 1 =>
    rw [link]; split
    · simp only [Pt.after, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; congr 2; omega
    · rw [show i = R.more by omega]; rfl
theorem link_ne {i j} (n : i < j) (m : j < R.more + 3) : t.link g hs i ≠ t.link g hs j := fun e => by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := congrArg (Pt.after · 0) e
  rw [link_after (i := j) (by omega)] at this
  cases i with
  | zero => cases this
  | succ i => rw [link_after (by omega)] at this; injection this with this; injection this; omega
/-- The digests that follow on the table G. -/
theorem Gives.more {G n} (a : t.Gives g hs G n) (m) : ∃ hs', (∀ i < n, hs' i = hs i) ∧ t.Gives g hs' G (n + m) := by
  induction m with
  | zero => exact ⟨hs, fun _ _ => rfl, a⟩
  | succ m ih =>
    obtain ⟨x, e, b⟩ := ih
    obtain ⟨c, hc⟩ := Pt.dig_equiv (link_digest (t := t) (g := g) (hs := x) (n + m)).1
    refine ⟨update x (n + m) (c.symm (G _)), fun i l => (update_of_ne (by omega) ..).trans (e i l), fun i l => ?_⟩
    rw [link_congr (g' := g) (hs' := x) (fun _ _ => rfl) i fun j _ => update_of_ne (by omega) ..]
    by_cases k : i = n + m
    · subst k; rw [update_self, hc, Equiv.apply_symm_apply]
    · rw [update_of_ne k]; exact b i (by omega)
theorem rounds_val (a : t.Gives g hs g (R.more + 2)) (k i) (e : k + i = R.more) :
    val g ((digests R X).rounds k (fun _ => t.say) (hs (i + 1)) (t.said g hs i)) = (hs (R.more + 1), t.said g hs R.more) := by
  induction k generalizing i with
  | zero => rw [← e, Nat.zero_add]; rfl
  | succ k ih =>
    have b := a (i + 2) (by omega)
    rw [link, if_pos (by omega), show R.more - 1 - i = k by omega] at b
    refine Eq.trans ?_ (ih (i + 1) (by omega))
    rw [said, show R.more - 1 - i = k by omega, Option.some.inj b]
    simp only [Chain.rounds, val_bind]
    rfl
theorem talk_val (a : t.Gives g hs g (R.more + 3)) : val g ((digests R X).talk t.s t.σ t.f t.m0 t.say t.u t.v) = (hs (R.more + 2), fun c i =>
    ⟨t.m0, t.line g hs t.u 1, t.say [(g.one (hs 0)).2], fun r => t.say (((t.said g hs R.more).map Prod.fst).drop (R.more - 1 - r)),
      fun k => t.coef g hs R.more (k + 1), c, i⟩) := by
  have a0 : val g ((digests R X).first t.s t.σ t.f t.m0) = hs 0 := (Option.some.inj (a 0 (by omega))).symm
  have a1 : val g ((digests R X).second (hs 0) (t.line g hs t.u 1) (t.line g hs t.v 2) (t.say [(g.one (hs 0)).2])) = hs 1 :=
    (Option.some.inj (a 1 (by omega))).symm
  have b := a (R.more + 2) (by omega)
  rw [link, if_neg (lt_irrefl _)] at b
  have a2 : val g ((digests R X).third (hs (R.more + 1)) (fun k => t.coef g hs R.more (k + 1)) (t.coef g hs R.more 0)) = hs (R.more + 2) :=
    (Option.some.inj b).symm
  have a3 := rounds_val (fun i l => a i (by omega)) R.more 0 rfl
  have o (h) : val g ((digests R X).one h) = g.one h := rfl
  have c (h) : val g ((digests R X).chi h) = g.chi h := rfl
  simp only [line, coef, said, Nat.zero_add] at a1 a2 a3
  simp only [Chain.talk, val_bind, val_pure, o, c, line, coef]
  erw [a0, a1, a3, a2]
  rfl
theorem talk_same (h : ∀ z, z.isAsk → g z = g' z) (a : t.Gives g hs g (R.more + 3)) (b : t.Gives g hs g' (R.more + 3)) :
    val g ((digests R X).talk t.s t.σ t.f t.m0 t.say t.u t.v) = val g' ((digests R X).talk t.s t.σ t.f t.m0 t.say t.u t.v) := by
  rw [talk_val a, talk_val (hs := hs) fun i n => by rw [← link_congr h i fun _ _ => rfl]; exact b i n]
  simp only [line, coef, said_congr (t := t) (hs := hs) h _ fun _ _ => rfl, Tab.asks h]
  rfl
/-- The run up to the last message of the rounds, for each ending. -/
theorem talk_mid (ζ : Ending X) (a : t.Gives g hs g (R.more + 2)) : val g ((ζ.chain R).talk t.s t.σ t.f t.m0 t.say t.u t.v) =
    let A := Rel.coeffA (R.batch t.s t.m0 (t.said g hs R.more) (val g ((ζ.chain R).chi (hs (R.more + 1))))) t.u t.v
    (val g ((ζ.chain R).third (hs (R.more + 1)) (fun k => A (k + 1)) (A 0)), fun c i => ⟨t.m0, t.line g hs t.u 1, t.say [(g.one (hs 0)).2],
      fun r => t.say (((t.said g hs R.more).map Prod.fst).drop (R.more - 1 - r)), fun k => A (k + 1), c, i⟩) := by
  have a0 : val g ((ζ.chain R).first t.s t.σ t.f t.m0) = hs 0 := (Option.some.inj (a 0 (by omega))).symm
  have a1 : val g ((ζ.chain R).second (hs 0) (t.line g hs t.u 1) (t.line g hs t.v 2) (t.say [(g.one (hs 0)).2])) = hs 1 :=
    (Option.some.inj (a 1 (by omega))).symm
  have a3 := (congrArg (val g) (ζ.rounds_eq ..)).trans (rounds_val a R.more 0 rfl)
  have o (h) : val g ((ζ.chain R).one h) = g.one h := rfl
  simp only [line, said, Nat.zero_add] at a1 a3
  simp only [Chain.talk, val_bind, val_pure, o, line]
  erw [a0, a1, a3]
/-- The last digest, and what the run reads. -/
theorem talk_at (ζ : Ending X) (a : t.Gives g hs g (ζ.top R + 1)) :
    (val g ((ζ.chain R).talk t.s t.σ t.f t.m0 t.say t.u t.v)).1 = hs (ζ.top R) ∧ ((∀ z, z.isAsk → g z = g' z) → t.Gives g hs g' (ζ.top R + 1) →
      val g ((ζ.chain R).talk t.s t.σ t.f t.m0 t.say t.u t.v) = val g' ((ζ.chain R).talk t.s t.σ t.f t.m0 t.say t.u t.v)) := by
  have le := ζ.top_le (R := R)
  have last {g : Tab X R} (a : t.Gives g hs g (ζ.top R + 1)) :
      let A := Rel.coeffA (R.batch t.s t.m0 (t.said g hs R.more) (val g ((ζ.chain R).chi (hs (R.more + 1))))) t.u t.v
      val g ((ζ.chain R).third (hs (R.more + 1)) (fun k => A (k + 1)) (A 0)) = hs (ζ.top R) := by
    cases ζ
    case two | least => exact rfl
    all_goals
      have b := a (R.more + 2) (Nat.lt_succ_self _)
      rw [link, if_neg (lt_irrefl _)] at b
      exact (Option.some.inj b).symm
  refine ⟨by rw [talk_mid ζ fun i l => a i (by omega)]; exact last a, fun h b => ?_⟩
  have b' : t.Gives g' hs g' (ζ.top R + 1) := fun i n => by rw [← link_congr h i fun _ _ => rfl]; exact b i n
  have c (x) : val g ((ζ.chain R).chi x) = val g' ((ζ.chain R).chi x) := by cases ζ <;> first | exact h (.chi _) trivial | rfl
  rw [talk_mid ζ fun i l => a i (by omega), talk_mid ζ fun i l => b' i (by omega)]
  refine Prod.ext ((last a).trans (last b').symm) ?_
  simp only [line, said_congr (t := t) (hs := hs) h _ fun _ _ => rfl, Tab.asks h]
  erw [c]

/-! ## Writing the digests -/
/-- The digest y at the point z₀. -/
def oneOv (z₀ : Pt R X) (y : X.D) : Ov X R := fun z => if z = z₀ then z.dig y else none
theorem oneOv_ne {z₀ z : Pt R X} {y} (h : oneOv z₀ y z ≠ none) : z = z₀ := by_contra fun n => h (if_neg n)
variable (t g hs) in
/-- The digests hs at the first n points. -/
def written : ℕ → Ov X R
  | 0 => fun _ => none
  | n + 1 => (written n).or (oneOv (t.link g hs n) (hs n))
theorem written_ne {n z} (h : t.written g hs n z ≠ none) : ∃ i < n, z = t.link g hs i := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    by_cases a : t.written g hs n z = none
    · exact ⟨n, n.lt_succ_self, oneOv_ne (y := hs n) fun e => h (by rw [written, Ov.or, a, e]; rfl)⟩
    · exact (ih a).imp fun i b => ⟨by omega, b.2⟩
theorem written_congr (h : ∀ z, z.isAsk → g z = g' z) (n) (e : ∀ j < n, hs j = hs' j) : t.written g hs n = t.written g' hs' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [written, written, ih fun j l => e j (by omega), link_congr h n fun j l => e j (by omega), e n n.lt_succ_self]
theorem written_at {n i} (l : i < n) (m : n ≤ R.more + 3) : t.written g hs n (t.link g hs i) = (t.link g hs i).dig (hs i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [written, Ov.or]
    by_cases k : i = n
    · subst k
      rw [show t.written g hs i (t.link g hs i) = none from by_contra fun c => by
        obtain ⟨j, a, b⟩ := written_ne c; exact link_ne a (by omega) b.symm, oneOv, if_pos rfl]; rfl
    · rw [ih (by omega) (by omega), oneOv, if_neg (link_ne (by omega) (by omega)), Option.or_none]
theorem gives_written {n} (m : n ≤ R.more + 3) (G) : t.Gives g hs (Late.fill (t.written g hs n) G) n := fun i l => by
  obtain ⟨c, hc⟩ := Pt.dig_equiv (link_digest (t := t) (g := g) (hs := hs) i).1
  rw [Late.fill, written_at l m, hc]; rfl
/-- A new digest at a point that the other points name. -/
theorem law_one [Fintype (Pt R X)] (z₀ : Tab X R → Pt R X) (dg : ∀ g, (z₀ g).isDigest)
    (same : ∀ g g', (∀ z, ¬ z.isDigest → g z = g' z) → z₀ g = z₀ g') (φ : Tab X R → ℝ≥0∞) :
    (mean (pi Pt.law) fun g => mean (unif X.D) fun y => φ (Late.fill (oneOv (z₀ g) y) g)) = mean (pi Pt.law) φ := by
  choose e he using fun g => Pt.dig_equiv (dg g)
  exact (mean_write (I := Unit) _ Pt.isDigest (fun g _ => z₀ g) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun g _ => dg g)
    (fun g g' h => by rw [same g g' h]) (fun g => (e g).trans (Equiv.funUnique Unit _).symm) _
    (fun g y _ => by rw [Late.fill, oneOv, if_pos rfl, he]; rfl) (fun g y z n => Kit.fill_none (if_neg (n ()).symm)) φ).symm
end Chat
end Vrf.Vole
