import Vrf.Hash.Lottery.Proof.Turns
import Vrf.Math.Database.Proof.Blend
/-! Labels that are placed in turn, for quantum calls. Each beacon gives new values to the points that it places, and the
database lemma for a blend bounds the rest. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias Vrf.Database Function
open scoped ENNReal
variable {X Y K B ι α Show : Type} (β : History K B → K → PMF B) (J : ℕ) (spot : History K B → X → Option ι) (pts : History K B → List X)
def resetsIn : (c : X ⊕ K) → History K B → ReprogramMany.Player X B Y (Two (fun _ => Y) (fun _ => B) c × History K B)
  | .inl x, h => (·, h) <$> askit B x
  | .inr k, h => if h.length < J then (fun r => (r.2, (k, r.2) :: h)) <$>
      call (R := ReprogramMany.Call.Reply Y) (.set ((β h k).map fun b => (pts ((k, b) :: h), b)))
    else (fun b => (b, (k, b) :: h)) <$> sample (β h k)
abbrev Over (K B X Y : Type) := History K B × (X → Option Y)
def onward (s : Over K B X Y) (k : K) (r : B × (ι → Y)) : Over K B X Y :=
  ((k, r.1) :: s.1, lay (fun x => (spot ((k, r.1) :: s.1) x).map r.2) s.2)
def readOver (s : Over K B X Y) : Reading X Y X Y := fun x => (s.2 x).elim (.inr (x, id)) .inl
theorem direct_over (s : Over K B X Y) : (readOver s).direct = reads s.2 := funext fun x => by
  unfold Reading.direct readOver reads; cases s.2 x <;> rfl
theorem reads_lay (G F : X → Option Y) (x : X) : (reads G x).via (reads F) = reads (lay G F) x := by
  unfold reads lay; cases G x
  · exact via_call ..
  · rfl
variable [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
local notation "ν" => fun _ => unif Y
def idealIn : (c : X ⊕ K) → Over K B X Y → Program X Y (Two (fun _ => Y) (fun _ => B) c × Over K B X Y)
  | .inl x, s => (·, s) <$> (readOver s).direct x
  | .inr k, s => (fun r => (r.1, onward spot s k r)) <$> sample (fresh (β s.1) k)
variable (A : Owner X Y K B Show) (fin : Show → History K B → Program X Y α)
abbrev idealRun (s : Over K B X Y) : Program X Y α := A.serve (idealIn β spot) s >>= fun r => (fin r.1 r.2.1).via (readOver r.2).direct
theorem ideal_lay (h G F) : idealRun β spot A fin (h, lay G F) = (idealRun β spot A fin (h, G)).via (reads F) := by
  induction A using Prog.induction_do generalizing h G with
  | hp a => simp only [idealRun, serve_pure, pure_bind, direct_over, via_via, reads_lay]
  | hs β l k ih =>
    simp only [idealRun, serve_seq, serve_sample, Common.via_bind, via_sample, bind_map_left, LawfulMonad.bind_assoc] at ih ⊢; simp only [ih]
  | hc x k ih =>
    cases x with
    | inl x =>
      simp only [idealRun, serve_seq, serve_call, idealIn, Common.via_bind, bind_map_left, LawfulMonad.bind_assoc,
        direct_over, reads_lay] at ih ⊢
      simp only [ih]
    | inr c =>
      simp only [idealRun, serve_seq, serve_call, idealIn, Common.via_bind, via_sample, bind_map_left, LawfulMonad.bind_assoc,
        onward] at ih ⊢
      refine congrArg _ (funext fun r => ?_)
      rw [← ih]; congr 3; funext x; exact (Option.or_assoc ..).symm
theorem false_in (h T) : ReprogramMany.law false (A.serve (resetsIn β J pts) h >>= fun r => (fin r.1 r.2).via (askit B)) T =
    lazy ν (A.serve (turns β) h >>= fun r => fin r.1 r.2) T := by
  induction A generalizing h T with
  | ret a => exact law_askit ..
  | draw q k ih => exact congrArg q.bind (funext fun c => ih c h T)
  | ask c k ih =>
    cases c with
    | inl x =>
      show ReprogramMany.law _ (.ask (.ask x) fun y => (k y).serve _ h >>= _) T = lazy _ (.ask x fun y => (k y).serve _ h >>= _) T
      rw [ReprogramMany.law, lazy]; simp only [ih]; cases T x <;> rfl
    | inr c =>
      show ReprogramMany.law _ (((resetsIn β J pts (.inr c) h).bind _).bind _) T =
        (β h c).bind fun b => lazy _ ((k b).serve _ ((c, b) :: h) >>= _) T
      rw [resetsIn]; split
      · show (((β h c).map _).bind fun z : List X × B => ReprogramMany.law _ ((k z.2).serve _ ((c, z.2) :: h) >>= _) _) = _
        rw [PMF.bind_map]
        exact congrArg _ (funext fun b => (ih ..).trans (by simp))
      · exact congrArg _ (funext fun b => ih ..)
variable {spot pts J}
theorem true_in (hs : ∀ h, Names (spot h)) (hp : ∀ h x, x ∈ pts h ↔ (spot h x).isSome)
    (hJ : ∀ c h x, J ≤ h.length → spot (c :: h) x = none)
    (h T) : ReprogramMany.law true (A.serve (resetsIn β J pts) h >>= fun r => (fin r.1 r.2).via (askit B)) T =
      lazy ν (idealRun β spot A fin (h, fun _ => none)) T := by
  induction A generalizing h T with
  | ret a => exact (law_askit ..).trans (congrArg (lazy _ · T) (via_self _).symm)
  | draw q k ih => exact congrArg q.bind (funext fun c => ih c h T)
  | ask c k ih =>
    cases c with
    | inl x =>
      show ReprogramMany.law _ (.ask (.ask x) fun y => (k y).serve _ h >>= _) T = lazy _ (.ask x fun y => idealRun β spot (k y) fin _) T
      rw [ReprogramMany.law, lazy]; simp only [ih]; cases T x <;> rfl
    | inr c =>
      show ReprogramMany.law _ (((resetsIn β J pts (.inr c) h).bind _).bind _) T =
        (fresh (β h) c).bind fun r => lazy _ (idealRun β spot (k r.1) fin (onward spot (h, fun _ => none) c r)) T
      have e (b) (ω : ι → Y) : lazy ν (idealRun β spot (k b) fin (onward spot (h, fun _ => none) c (b, ω))) T =
          lazy ν (idealRun β spot (k b) fin ((c, b) :: h, fun _ => none)) (lay (fun x => (spot ((c, b) :: h) x).map ω) T) := by
        rw [← lazy_reads, ← ideal_lay]; congr 2; exact Prod.ext rfl (funext fun x => by simp [onward, lay])
      rw [fresh, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def, e]
      rw [resetsIn]; split
      · show (((β h c).map _).bind fun z : List X × B => ReprogramMany.law _ ((k z.2).serve _ ((c, z.2) :: h) >>= _) _) = _
        rw [PMF.bind_map]
        refine congrArg _ (funext fun b => (ih ..).trans ?_)
        rw [← fill_all (hs ((c, b) :: h)) _ fun x i h => by simp [hp, h]]
        refine congrArg _ (funext fun ω => congrArg _ (funext fun x => ?_))
        cases h : spot ((c, b) :: h) x <;> simp [lay, hp, h]
      · refine congrArg _ (funext fun b => (ih ..).trans ?_)
        have (ω : ι → Y) : lay (fun x => (spot ((c, b) :: h) x).map ω) T = T := funext fun x => by simp [lay, hJ _ _ _ (not_lt.1 ‹_›)]
        simp only [this, PMF.bind_const]
omit [Fintype Y] [Nonempty Y] in
theorem sets_in {e : ℝ≥0∞} (hit : ∀ h k x, mean (β h k) (fun b => ind (x ∈ pts ((k, b) :: h))) ≤ e) (h) :
    ReprogramMany.Sets e (A.serve (resetsIn β J pts) h >>= fun r => (fin r.1 r.2).via (askit B)) (J - h.length) := by
  induction A generalizing h with
  | ret a => exact sets_askit ..
  | draw q k ih => exact fun b _ => ih b h
  | ask c k ih =>
    cases c with
    | inl x => exact fun y => ih y h
    | inr c =>
      show ReprogramMany.Sets _ (((resetsIn β J pts (.inr c) h).bind _).bind _) _
      rw [resetsIn]; split
      · refine ⟨by omega, fun x => ?_, fun z _ => ih z.2 ((c, z.2) :: h)⟩
        rw [← mean_ind_true, Common.mean_map, Common.mean_map]; exact hit h c x
      · have e : J - h.length = J - (h.length + 1) := by omega
        exact fun b _ => e ▸ ih b ((c, b) :: h)
theorem mean_piece {L : Type} [Fintype L] [DecidableEq L] (p : L → Prop) (φ : (L → Y) → ℝ≥0∞) :
    mean (unif (L → Y)) (fun g => mean (unif (L → Y)) fun G => φ fun l => if p l then g l else G l) = mean (unif (L → Y)) φ := by
  let e : (L → Y) × (L → Y) → (L → Y) × (L → Y) := fun u => (fun l => if p l then u.1 l else u.2 l, fun l => if p l then u.2 l else u.1 l)
  have inv : Involutive e := fun u => by ext l <;> by_cases h : p l <;> simp [e, h]
  rw [← mean_unif_prod (g := fun u => φ (e u).1), ← Common.mean_const (unif (L → Y)) (mean _ φ), mean_comm,
    ← mean_unif_prod (g := fun u : (L → Y) × (L → Y) => φ u.1), ← mean_unif_equiv inv.toPerm fun u => φ u.1]
  rfl

variable {Key In Lab : Type} [Fintype Lab] (S : Paths X Y Key In) [IsEmpty S.Dg] [Fintype S.Dg] [Fintype S.Sec]
  (place : History K B → Lab → Option (Key × In)) (epoch : Lab → ℕ) (W : List (Lab × Y) → Prop)
/-- The labels that the newest beacon places. -/
def newest (h : History K B) (l : Lab) : Option (Key × In) := if epoch l + 1 = h.length then place h l else none
def gameIn : Game X Y K (B × (Name S Lab → Y)) (Over K B X Y) Empty where
  start := .pure ([], fun _ => none)
  draw s k := fresh (β s.1) k
  next := onward fun h => S.spot (newest place epoch h)
  wins _ _ := False
  load _ i := i.elim
  top := 1
def Covers (s : Over K B X Y) : Prop := (∀ x, S.Plain x → s.2 x = none) ∧ ∀ l, ∀ a ∈ place s.1 l, ∀ t, s.2 (S.keyed (a, t)) ≠ none
def evIn (G : Lab → Y) (s : Over K B X Y) (D : Entries X Y) : Prop := ¬ Covers S place s ∨ S.Clash (fun x y => (x, y) ∈ D) ∨
  ∃ w, W w ∧ ∀ z ∈ w, (s.1.length ≤ epoch z.1 ∧ G z.1 = z.2) ∨
    ∃ a ∈ place s.1 z.1, ∃ t, S.Opened (fun x y => (x, y) ∈ D) isEmptyElim a t ∧ s.2 (S.keyed (a, .inr t)) = some z.2
variable {β S place epoch W} {age : Key × In → ℕ} {γ μ : ℝ} {a N n : ℕ}
omit [Fintype Y] [Nonempty Y] in
theorem share_eq {Ω σ : Type} [Fintype Ω] [Nonempty Ω] (ev : Ω → σ → Entries X Y → Prop) (s D) :
    share ev s D = mean (unif Ω) fun ω => ind (ev ω s D) := by rw [mean_unif, ENNReal.div_eq_inv_mul]; rfl
omit [Fintype Y] [Nonempty Y] [Fintype Lab] in
theorem newest_some {h l u} (e : u ∈ newest place epoch h l) : epoch l + 1 = h.length ∧ u ∈ place h l := by simpa [newest] using e
theorem blendIn (ok : S.Ok γ) (t : Timed β place epoch age a μ) : Blend (gameIn β S place epoch) (evIn S place epoch W) N
    ((N + a) * (1 / Fintype.card Y + γ)) (pr (unif (Lab → Y)) (Meets W)) := by
  have inj h l l' u (i : u ∈ newest place epoch h l) (j : u ∈ newest place epoch h l') :=
    t.inj h l l' u (newest_some i).2 (newest_some j).2
  refine ⟨fun G s D D' _ i => Or.imp_right (Or.imp (·.mono fun _ _ _ e => i e) fun ⟨w, hw, g⟩ => ⟨w, hw, fun z hz =>
    (g z hz).imp_right fun ⟨u, hu, v, ⟨H, U, o, p, d⟩, e⟩ => ⟨u, hu, v, ⟨H, U, o, fun x hx k => i (p x hx k), d⟩, e⟩⟩),
    fun G s D x f no => ?_, fun s D k tab => ?_, fun s hs => ?_⟩
  · obtain ⟨ks, hk, sub⟩ := t.keys s.1
    have m y u v (h : (u, v) ∈ insert (x, y) D) : (u, v) ∈ D ∨ (u = x ∧ v = y) := by simpa [or_comm] using h
    refine le_trans (pr_mono _ fun y h => by_contra fun b => no ?_) (bad_rare (x := x) ok (·.2) (·.1) f.2.1 hk)
    rcases h with h | h | ⟨w, hw, g⟩
    · exact .inl h
    · refine .inr (.inl (by_contra fun c => ?_))
      obtain ⟨x', -, e⟩ := (h.mono fun u v _ => m y u v).new c
      exact b (.inl (.inr ⟨_, e, .inl rfl⟩))
    refine .inr (.inr ⟨w, hw, fun z hz => (g z hz).imp_right fun ⟨u, hu, v, o, e⟩ => ⟨u, hu, v, ?_, e⟩⟩)
    rcases opened_new ok (m y) o with o | ⟨_, rfl | ⟨_, e⟩, f⟩ | f
    · exact o
    · exact absurd (.inl (.inl f)) b
    · exact absurd (.inl (.inr ⟨_, e, .inr f⟩)) b
    · exact absurd (.inr ⟨_, sub _ _ hu, f⟩) b
  · simp only [share_eq]
    show Common.mean (fresh (β s.1) k) (fun r => Common.mean _ fun G =>
      ind (evIn S place epoch W G ((gameIn β S place epoch).next s k r) D)) ≤ _
    by_cases c : ¬ Covers S place s ∨ S.Clash fun x y => (x, y) ∈ D
    · have (G : Lab → Y) : evIn S place epoch W G s D := c.imp_right .inl
      simp only [ind_pos (this _), Common.mean_const]
      exact mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
    obtain ⟨cov, free⟩ := not_or.1 c
    replace cov := not_not.1 cov
    rw [fresh, Common.mean_bind]
    refine mean_le _ fun b _ => ?_
    obtain ⟨s₀⟩ := ok.finite.2.2
    let h := (k, b) :: s.1
    let P l v := ∃ u ∈ place h l, S.Opened (fun x y => (x, y) ∈ D) isEmptyElim u v
    let sel l : Name S Lab := (l, .inr (if i : ∃ v, P l v then i.choose else s₀))
    rw [Common.mean_map, ← mean_piece (epoch · = s.1.length), ← mean_comp (s := sel) fun _ _ i => congrArg Prod.fst i]
    refine mean_mono _ fun ω _ => mean_ind_mono _ fun G _ ev => ?_
    have old l u (hu : u ∈ place h l) (lt : epoch l < s.1.length) v : S.spot (newest place epoch h) (S.keyed (u, v)) = none := by
      refine Option.eq_none_iff_forall_ne_some.2 fun n e => ?_
      obtain ⟨u', hu', e⟩ := Paths.spot_some e
      cases S.keyed.injective e
      have := (newest_some hu').1; have := (t.past _ _ _ (newest_some hu').2).2; have := (t.past _ _ _ hu).2
      simp only [h, List.length_cons] at *; omega
    have new l u (hu : u ∈ place h l) (lt : ¬ epoch l < s.1.length) v : epoch l = s.1.length ∧
        S.spot (newest place epoch h) (S.keyed (u, v)) = some (l, v) := by
      have : epoch l < s.1.length + 1 := (t.past _ _ _ hu).1
      exact ⟨by omega, Paths.spot_keyed (inj h) ((if_pos (by simp only [h, List.length_cons]; omega)).trans hu) v⟩
    rcases ev with no | cl | ⟨w, hw, g⟩
    · refine absurd ⟨fun x p => by simp [gameIn, onward, lay, Paths.spot_plain p, cov.1 x p], fun l u hu v => ?_⟩ no
      show (Option.map ω (S.spot (newest place epoch h) _)).or _ ≠ none
      by_cases lt : epoch l < s.1.length
      · rw [old l u hu lt]; exact cov.2 l u (t.kept _ _ _ _ hu lt) v
      · rw [(new l u hu lt v).2]; simp
    · exact absurd cl free
    refine .inr (.inr ⟨w, hw, fun z hz => ?_⟩)
    rcases g z hz with ⟨f, v⟩ | ⟨u, hu, v, o, e⟩
    · have f : s.1.length + 1 ≤ epoch z.1 := f
      exact .inl ⟨by omega, (if_neg (by omega)).trans v⟩
    replace e : (Option.map ω (S.spot (newest place epoch h) (S.keyed (u, .inr v)))).or (s.2 (S.keyed (u, .inr v))) = some z.2 := e
    by_cases lt : epoch z.1 < s.1.length
    · rw [old _ u hu lt] at e; exact .inr ⟨u, t.kept _ _ _ _ hu lt, v, o, e⟩
    obtain ⟨e1, e2⟩ := new _ u hu lt (.inr v)
    rw [e2] at e
    have i : ∃ v, P z.1 v := ⟨v, u, hu, o⟩
    obtain ⟨u', hu', o'⟩ := i.choose_spec
    obtain rfl : u' = u := Option.some.inj (hu'.symm.trans hu)
    refine .inl ⟨e1.ge, (if_pos e1).trans ?_⟩
    show ω (z.1, .inr (dite ..)) = _
    rw [dif_pos i, ok.unique (fun x y y' i j => by cases tab _ i _ j rfl; rfl) free o' o]; exact Option.some.inj e
  · cases (PMF.mem_support_pure_iff ..).1 hs
    rw [share_eq, ofReal_pr]
    refine mean_ind_mono _ fun G _ ev => ?_
    rcases ev with no | cl | ⟨w, hw, g⟩
    · exact absurd ⟨fun _ _ => rfl, fun l u hu => nomatch (t.past _ _ _ hu).1⟩ no
    · simp [Paths.Clash] at cl
    · exact ⟨w, hw, fun z hz => (g z hz).elim (·.2) fun ⟨u, hu, _⟩ => nomatch (t.past _ _ _ hu).1⟩
end Vrf.Hash.Lottery
