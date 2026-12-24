import Vrf.Ring.Quantum.Proof.Hide.Agree
import Vrf.Ring.Quantum.Proof.Hide.Split
import Vrf.Ring.Quantum.Proof.Hide.Veil
import Vrf.Ring.Quantum.Proof.Lifts
import Vrf.Ring.Proof.Called
import Vrf.Qrom.Played
import Quantum.Lift.Proof.Ladder
/-! # The two games of zero knowledge as games at a desk -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Gadget Shape Setup
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds Setup.blocks
variable {S : Setup} {ℓ : S.Lanes} {X M : Type}

/-! ## One request on a table -/
theorem correct : (O S X M).T.Correct (Fits S.G S.tree S.cap) := wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _
theorem plainO : (O S X M).Plain := (kit S X M).plainO
theorem ground_eq (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (s : Req S X M) (x : Coins S X M) (g : Pts S X M) {y} :
    let σ := prover.σ s x g; let a := val g ((O S X M).draft s.msg s.str x.1 σ x.2)
    val g ((O S X M).search a.1 ((O S X M).T.reveal σ x.2.1 (s.str ∘ .inl)) (List.finRange _)) = some y →
    val g (S.ground X M s.1.1 (a.2 y)) = (g (.grind a.1 y.1)).val := by
  intro σ a hy
  obtain ⟨-, h0, ho⟩ := Ops.val_search g _ hy
  have hΔ : S.G.lift y.2.1 ≠ 0 := fun e => h0 (hS.inj (e.trans (_root_.map_zero _).symm))
  have hc : ∀ s σ f m0 say u v c i, ((val g ((O S X M).C.talk s σ f m0 say u v)).2 c i).c = c ∧
      ((val g ((O S X M).C.talk s σ f m0 say u v)).2 c i).ctr = i := fun _ _ _ _ _ _ _ _ _ => by simp [Chain.talk]
  have hu : (val g ((O S X M).commit s.str σ x.2)).2.2.1.1 = Vole.up s.str (val g ((O S X M).commit s.str σ x.2)).2.1 := by
    simp [Ops.commit, slopes]
  have r := (O S X M).C.replay_talk g (S.graded X M) (s := s.1.1) (σ := σ) (f := (val g ((O S X M).commit s.str σ x.2)).1) (m0 := ())
    (say := fun _ => ()) (v := (val g ((O S X M).commit s.str σ x.2)).2.2.2) (fun j => hu ▸ (s.holds hβ _).1 j)
    (fun l e j => hu ▸ (s.holds hβ _).2 l e j) hΔ y.1
  simp only [a, Ops.draft, val_bind, val_pure] at ho ⊢
  rw [Setup.ground, val_bind, val_bind]
  erw [Ops.val_recover g correct hS s.str σ x.2 _ (by simpa only [hc] using ho) rfl fun i => by simp only [hc]]
  simp only [val_bind, val_map, hc]
  refine congrArg (fun h => (g (.grind h y.1)).val) (r.trans ?_)
  simp only [val_bind, val_pure]; rfl
theorem fixed_prove (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (s : Req S X M) (g : Pts S X M) :
    fixed g ((S.system X M).prove s.1.1 s.1.2 >>= fun π => π.elim (pure none) fun π => (fun t => some (π, t)) <$> S.ground X M s.1.1 π) =
      (unif _).map (proved s · g) := by
  have e : fixed g ((S.system X M).prove s.1.1 s.1.2) = fixed g ((O S X M).prove s.msg s.str) := PMF.pure_bind ..
  rw [fixed_bind, e, Ops.prove_eq, fixed_bind, PMF.bind_bind, unif_prod, PMF.map_bind]
  refine congrArg₂ PMF.bind (Math.fixed_sample ..) (funext fun r => ?_)
  rw [fixed_bind_val _ (plainO.salt _ _), fixed_bind, PMF.bind_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg₂ PMF.bind ((Vole.fixed_map ..).trans ((congrArg _ (Math.fixed_sample ..)).trans ((PMF.map_id _).trans unif_inst)))
    (funext fun k => ?_)
  rw [fixed_eq_val _ (noDraw_bind (Ops.noDraw_draft correct plainO ..) fun _ => noDraw_map _
    (Ops.noDraw_search plainO (correct.reveal _ _ _) _)), PMF.pure_bind, val_bind, val_map]
  have := fun y => ground_eq hS hβ s (r, k) g (y := y)
  rw [show val g ((O S X M).salt s.msg.1 r) = prover.σ s (r, k) g from rfl]
  simp only [comp, proved]
  revert this
  dsimp only
  generalize val g ((O S X M).search ..) = y
  intro h
  cases y with
  | none => rfl
  | some y => exact (Vole.fixed_map ..).trans (by rw [fixed_eq_val _ (S.ground_brief X M ..).1, PMF.pure_map, h y rfl]; rfl)
theorem regrows {c} (sh : Whole.size (F := S.whole X M) c ≤ S.cap) {o} (ho : o ∈ (opening X M c).support) (g : Pts S X M) (σ) :
    val g ((O S X M).T.regrow σ c o) = some (seeds g σ c o) := by
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  let y := Whole.hidden (F := S.whole X M) σ c (List.ofFn f) fun _ => default
  obtain ⟨-, ⟨a, ha, -⟩, -⟩ := ((wholeOpens (S.whole X M) σ c 0).2 sh).2 (List.ofFn f) (fun _ => default) (Late.fill y.2 g) List.length_ofFn
    fun z v e => by rw [Late.fill, show y.2 z = some v from e]; rfl
  have := (Whole.regrow_off (F := S.whole X M) σ c (List.ofFn f) (List.ofFn f) fun _ => default).2 g (Late.fill y.2 g) fun z h => (Kit.fill_none h.2).symm
  rw [seeds, show val g _ = some a from this.trans ha]; rfl
theorem fixed_keep (s : Req S X M) (g : Pts S X M) :
    fixed g ((O S X M).keep (S.whole X M).faker s.msg) = drawn.map (page s · g) := by
  rw [Ops.keep, fixed_bind, drawn, PMF.map_bind]
  refine congrArg₂ PMF.bind (Math.fixed_sample ..) (funext fun r => ?_)
  rw [fixed_bind_val _ (plainO.salt _ _), fixed_bind, PMF.map_bind]
  refine congrArg₂ PMF.bind (Math.fixed_sample ..) (funext fun P => ?_)
  rcases e : found X M P with _ | ⟨i, c⟩
  · rw [show (S.whole X M).faker.found P = none from e]
    exact ext_mean fun φ => by simp [page, e]
  · rw [show (S.whole X M).faker.found P = some (i, c) from e]
    obtain rfl : chal X M P = c := chal_eq e
    simp only [fixed_bind, Math.fixed_sample, PMF.map_bind]
    refine bind_congr_support _ fun o ho => congrArg _ (funext fun d => ?_)
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun left => ?_)
    erw [fixed_eq_val _ (regrow_in ..).1, PMF.pure_bind, regrows (found_ok e).2 ho]
    refine (fixed_bind_val _ ((kit S X M).noDraw_look ..) _).trans ?_
    simp only [comp, page, e]; rfl

/-! ## The simulator's answers are those of the desk -/
variable (μ : Model ℓ X M) (T : Slate ℓ X M)
abbrev Noted (S : Setup) (X M : Type) := Notes (Req S X M) (Req S X M × Draw S X M)
def bookOf : Noted S X M → S.Book X M | [] => [] | y :: l => (l.length, page y.2.1 y.2.2 (μ.pts T)) :: bookOf l
def witsOf : Noted S X M → List (KeyBits × Fin S.N) | [] => [] | y :: l => witsOf l ++ [y.2.1.1.2]
def outOf (a : Req S X M × Draw S X M) := (simRun μ).f a.1 a.2 T
def tests (ws : List (KeyBits × Fin S.N)) (p : ℕ × KeyBits) := ws[p.1]?.filter fun w => @decide (w.1 = p.2) (propDecidable _)
theorem length_book (l : Noted S X M) : (bookOf μ T l).length = l.length := by induction l <;> simp [bookOf, *]
theorem length_wits (l : Noted S X M) : (witsOf l).length = l.length := by induction l <;> simp [witsOf, *]
/-- What the book answers at a block. -/
def said (t : ℕ × KeyBits → Option (KeyBits × Fin S.N)) (l : S.Book X M) (b : S.Hash ℓ X M) : Option b.Read :=
  match l.findSome? fun p => p.2.bind fun m => (m.guess b).map (m, ·, p.1) with
  | none => l.findSome? (·.2.bind (·.sets b))
  | some (m, δ, n) => (t (n, S.keyBits δ)).bind (m.tell δ · b)
theorem tell_ne {m : S.Page X M} {δ w} {b : S.Hash ℓ X M} (h : m.tell δ w b ≠ none) : string m.x.1 w ∘ .inr = δ := by
  unfold Page.tell at h
  split at h
  exacts [by_contra fun n => h (if_neg n), (h rfl).elim]
theorem said_view (l : Noted S X M) (e) (b : Spot ℓ X M) :
    (said (tests (witsOf l ++ e)) (bookOf μ T l) b.1).getD (T b) = view (Late.read (outOf μ T) l) T b := by
  rw [view_read]
  induction l generalizing e with
  | nil => rfl
  | cons y l ih =>
    have ih := ih (y.2.1.1.2 :: e)
    rw [← List.singleton_append, ← List.append_assoc] at ih
    simp only [said, bookOf, witsOf, List.findSome?_cons, outOf, simRun] at ih ⊢
    rcases hm : page y.2.1 y.2.2 (μ.pts T) with _ | m
    · exact ih
    have hx : m.x.1 = y.2.1.1.1 := by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hm; rfl
    simp only [Option.bind_some, Option.elim_some, shadow]
    rcases eg : m.guess b.1 with _ | δ
    · rcases es : m.sets b.1 with _ | v
      · exact ih
      · have (p : ℕ × Option (S.Page X M)) : (p.2.bind fun m => (m.guess b.1).map (m, ·, p.1)) = none := by
          refine Option.bind_eq_none_iff.2 fun m' _ => Option.map_eq_none_iff.2 (by_contra fun c => ?_)
          cases (sets_ne (m := m) (by rw [es]; nofun)).symm.trans (guess_ne c)
        simp only [Option.map_none, List.findSome?_eq_none_iff.2 fun p _ => this p]; rfl
    · have es : m.sets b.1 = none := by_contra fun c => nomatch (sets_ne c).symm.trans (guess_ne (m := m) (by rw [eg]; nofun))
      have ew : (witsOf l ++ [y.2.1.1.2] ++ e)[l.length]? = some y.2.1.1.2 := by simp [← length_wits l]
      simp only [Option.map_some, es, Option.none_or, Option.getD_some, tests, ew, Option.filter_some]
      split
      · rfl
      · next n =>
        refine congrArg (Option.getD · _) (Eq.symm (by_contra fun c => n (@decide_eq_true _ (propDecidable _) ?_)))
        rw [← tell_ne c, hx]; rfl
theorem said_none (t) (l : S.Book X M) {b : S.Hash ℓ X M} (h : ∀ y, kind b ≠ some ⟨4, y⟩) (h' : ∀ σ t k a p, b ≠ .rest ⟨.label σ t k a, p⟩) :
    said t l b = none := by
  have g (m : S.Page X M) : m.guess b = none := by unfold Page.guess; split; exacts [(h' _ _ _ _ _ rfl).elim, rfl]
  simp only [said, g, Option.map_none, Option.bind_fun_none, List.findSome?_eq_none_iff.2 fun _ _ => rfl]
  exact List.findSome?_eq_none_iff.2 fun p _ => Option.bind_eq_none_iff.2 fun m _ => by_contra fun c => h _ (sets_ne c)
variable (u : S.Outputs ℓ X M) (far : Blocked ℓ X M) (x : (b : S.Hash ℓ X M) → u.E b)
theorem val_patch (B t y a) : val (Math.join (codeOf u B x) t) (Setup.patch u y a) = (u.split y.1).symm (a.getD (B y.1), x y.1) y.2 := by
  cases a with
  | none => rfl
  | some a =>
    simp only [Setup.patch, val_map, val_each, val_call, Math.join, codeOf]
    exact congrArg (fun t : _ × _ => (u.split y.1).symm (a, t.2) y.2) (Equiv.apply_symm_apply ..)
theorem val_query (l : Noted S X M) (y) : val (Math.join (codeOf u (blockOf far T) x) (tests (witsOf l))) ((bookOf μ T l).query u y) =
    codeOf u (blockOf far (view (Late.read (outOf μ T) l) T)) x y := by
  have a : val (Math.join (codeOf u (blockOf far T) x) (tests (witsOf l))) ((bookOf μ T l).query u y) =
      (u.split y.1).symm ((said (tests (witsOf l)) (bookOf μ T l) y.1).getD (blockOf far T y.1), x y.1) y.2 := by
    unfold Book.query said
    split <;> (simp only [val_bind, val_call, val_patch, *]; try rfl)
  refine a.trans (congrArg (fun v => (u.split y.1).symm (v, x y.1) y.2) ?_)
  have v (b : Spot ℓ X M) := said_view μ T l [] b
  rw [List.append_nil] at v
  by_cases c : near y.1 ∧ ¬ salted y.1
  · rw [blockOf_near _ _ c.1 c.2, blockOf_near _ _ c.1 c.2]; exact v ⟨_, c.1⟩
  · rcases y with ⟨_ | ⟨b | b, d⟩ | ⟨z, p⟩, j⟩ <;> try exact (c ⟨trivial, id⟩).elim
    · rw [said_none _ _ (fun _ e => by cases e) fun _ _ _ _ _ e => by cases e]
      refine congrArg (plus _) ?_
      rw [← v, said_none _ _ (fun _ e => by cases e) fun _ _ _ _ _ e => by cases e]; rfl
    · have n : ¬ near (Digests.Pt.rest ⟨z, p⟩ : S.Hash ℓ X M) := fun n => c ⟨n, id⟩
      rw [said_none _ _ (fun _ e => by cases z <;> first | exact n trivial | cases e) fun _ _ _ _ _ e => by cases e; exact n trivial]
      exact (dif_neg n).trans (Eq.symm (dif_neg n))

/-! ## The player -/
section Games
attribute [local implicit_reducible] Setup.coded Setup.scheme Ring.table
variable [Fintype X] (W₀ : Ideal.World) {Z G G₁ α : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {RG : G → Type} {R₁ : G₁ → Type}
  (run : (y : S.Hash ℓ X M) → Prog Z R ((S.digests ℓ X M).Ans y))
abbrev sch := (S.coded ℓ X M W₀).routed run (S.tag ℓ X M W₀)
/-- The simulator with the answers `query`. -/
abbrev toldBy (query : S.Book X M → (z : Z) → Prog _ (sch W₀ run).Probe (R z)) : (sch W₀ run).Told := ⟨S.Book X M, [], query, Book.add run⟩
abbrev Player (ℓ : S.Lanes) (X M : Type) (R₁ : G₁ → Type) := Asker R₁ (Spot.Ans (ℓ := ℓ) (X := X) (M := M)) (Req S X M) Unit (Reply S X M)
variable (side : Table (Two (hashed W₀ (Option X) Block).R RG)) (ask : (z : Z) → Player ℓ X M R₁ (R z))
/-- The statement with its points, at the side table. -/
def fullAt (s : (sch W₀ run).St) : S.St X M := (s, val (fun z => side (.inl z)) ((sch W₀ run).inst s).prog)
/-- The attacker's calls at the desk. -/
def route : (c : Nizk.Ask (_ ⊕ G) Z (sch W₀ run).St (sch W₀ run).Wit) → Player ℓ X M R₁ (c.Reply (Two (hashed W₀ (Option X) Block).R RG) R (sch W₀ run).Pf)
  | .other g => pure (side g)
  | .hash z => ask z
  | .prove s w => if h : (S.outer X M).rel (fullAt W₀ run side s) w then call (R := Ask.Reply R₁ _ _) (.prove ⟨(fullAt W₀ run side s, w), h⟩ ()) else pure none
def player (B : (sch W₀ run).Wants RG (sch W₀ run).Wit α) : Player ℓ X M R₁ α := B.via (route W₀ run side ask)
/-- The scheme's oracles at the tables of the desk. -/
def codeAt (side₁ : Table R₁) (T : Slate ℓ X M) : Table R := fun z => val (answer side₁ T) (ask z)
variable {W₀ run side ask} {B : (sch W₀ run).Wants RG (sch W₀ run).Wit α} {q d h n : ℕ}
theorem route_pos {s w} (h : (S.outer X M).rel (fullAt W₀ run side s) w) :
    route W₀ run side ask (.prove s w) = call (R := Ask.Reply R₁ _ _) (.prove ⟨(fullAt W₀ run side s, w), h⟩ ()) := dif_pos h
theorem route_neg {s w} (h : ¬ (S.outer X M).rel (fullAt W₀ run side s) w) : route W₀ run side ask (.prove s w) = pure none := dif_neg h
theorem calls_of_reads {Q β : Type} {A : Q → Type} {a o m : Q → Bool} {p : Prog Q A β} {k} (h : Reads a o p k) (e : ∀ c, a c → m c = false) :
    Law.Calls m p 0 := by
  induction p generalizing k with
  | ret _ => trivial
  | draw => exact h.elim
  | ask c f ih => exact ⟨by rw [e c h.1]; rfl, fun r => lawCalls_mono (ih r (h.2.2 r)) (Nat.zero_le _)⟩
/-- The player keeps the attacker's counts, for any mark m of its oracle calls. -/
theorem player_counted [∀ g, Nonempty (RG g)] {m j} (hm : ∀ s, m (.prove s ()) = false) (ha : ∀ z, Reads oracles m (ask z) j)
    (hB : Scheme.Wants.Fits _ B q d h n) : Counted oracles m j q d (j * h) (player W₀ run side ask B) ∧ Law.Calls asks (player W₀ run side ask B) n := by
  have ne : ∀ c : Nizk.Ask (_ ⊕ G) Z (sch W₀ run).St (sch W₀ run).Wit, Nonempty (c.Reply (Two (hashed W₀ (Option X) Block).R RG) R (sch W₀ run).Pf) :=
    fun | .other g => ⟨side g⟩ | .hash _ => inferInstance | .prove .. => ⟨none⟩
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) B⟩
  have pr (m : _ → Bool) (k) (hk : ∀ s, (m (.prove s ())).toNat ≤ k) (s w) : Law.Calls m (route W₀ run side ask (.prove s w)) k := by
    by_cases c : (S.outer X M).rel (fullAt W₀ run side s) w
    · rw [route_pos c]; exact ⟨hk _, fun _ => trivial⟩
    · rw [route_neg c]; trivial
  constructor
  · have played := (playing.1 Unit _ _ _ _ _ 1 q d h).2.2.2.1 B hB.1
    have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨Unit, fun _ => pure ((), ()), fun c s => (·, s) <$> route W₀ run side ask c, fun a _ => pure a⟩
      _ _ oracles m 1 q d h j 0 (0 * n) 0 played (fun
        | .other g, s, _ => ⟨pure (side g), trivial, rfl⟩
        | .hash z, s, _ => ⟨_, ha z, rfl⟩)
      (fun _ => Quantum.Lifting.own_of_calls (by intro c hc; cases c <;> first | rfl | exact (hc rfl).elim) (fun
        | .prove s w, l, _ => lawCalls_map _ (pr m 0 (fun s => by rw [hm]; rfl) s w)
        | .other _, _, hc | .hash _, _, hc => (hc rfl).elim) hB.2 _) fun _ _ => trivial
    have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
    simp only [one_mul, zero_mul, zero_add] at this
    convert this using 1
    simp only [Quantum.Code.run, player, serve_still, pure_bind, bind_map_left]
    exact (bind_pure _).symm
  · refine calls_via_one (fun c => ?_) hB.2
    cases c with
    | other => trivial
    | hash z => exact calls_of_reads (ha z) fun c hc => by cases c <;> first | rfl | cases hc
    | prove s w => exact pr asks 1 (fun _ => le_rfl) s w
theorem law_ask {A : Type} {side₁ : Table R₁} {rep look sv} {β : Type} {p : Player ℓ X M R₁ β} {m k} (hp : Reads oracles m p k) (l : Notes (Req S X M) A) :
    lawWith (counter side₁ False rep look sv) p l = .pure (val (answer side₁ (look l)) p, l) := by
  induction p generalizing k with
  | ret _ => rfl
  | draw => exact hp.elim
  | ask c f ih => cases c <;> first | exact (PMF.pure_bind ..).trans (ih _ (hp.2.2 _)) | cases hp.1
variable {side₁ : Table R₁} {μ T} {m j} (ha : ∀ z, Reads oracles m (ask z) j) (hn : ∀ y, NoDraw (run y))
  (hr : ∀ y, val (codeAt ask side₁ T) (run y) = μ.tab T y)
include hn hr
theorem fixed_routed {β} (p : Prog (S.Point X M) Pt.Ans β) :
    fixed (codeAt ask side₁ T) ((p.via (S.digests ℓ X M).run).via run) = fixed (μ.pts T) p :=
  (Math.fixed_via _ _ (μ.tab T) (fun y => by rw [fixed_eq_val _ (hn y), hr]) _).trans
    (Math.fixed_via _ _ _ (fun z => fixed_eq_val _ (noDraw_run _ z)) _)
omit hn hr in
theorem fixed_full (g : Table R) (s) : fixed (Math.join side g) ((sch W₀ run).full (RG := RG) s) = .pure (fullAt W₀ run side s) := by
  rw [Scheme.full, Vole.fixed_map, up, Math.fixed_via _ _ side (fun _ => rfl), up, Math.fixed_via _ _ (fun z => side (.inl z)) (fun _ => rfl),
    fixed_eq_val _ (show NoDraw ((sch W₀ run).inst s).prog from fun _ _ => trivial), PMF.pure_map]; rfl
include ha
/-- **The real world.** -/
theorem real_desk (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β) (B : (sch W₀ run).Wants RG (sch W₀ run).Wit Prop) :
    mean (fixed (Math.join side (codeAt ask side₁ T)) (B.via (sch W₀ run).proving)) ind =
      mean (lawWith (desk side₁ False T ((realRun μ).old T)) (player W₀ run side ask B) []) fun r => ind r.1 := by
  rw [fixed_via_law, mean_map, desk_eq, player, lawWith_via]
  refine (through (fun _ => ()) (Inv := fun l => view l T = T) (fun c l i r h => ?_) (fun c l i ψ => ?_) B (fun r => ind r.1) [] rfl).symm
  · cases c with
    | other => rw [(PMF.mem_support_pure_iff ..).1 h]; exact i
    | hash z => rw [route, law_ask (ha z)] at h; rw [(PMF.mem_support_pure_iff ..).1 h]; exact i
    | prove s w =>
      by_cases c : (S.outer X M).rel (fullAt W₀ run side s) w
      · rw [route_pos c, lawWith_call, counter_prove] at h
        obtain ⟨_, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h'
        exact i
      · rw [route_neg c] at h; rw [(PMF.mem_support_pure_iff ..).1 h]; exact i
  · cases c with
    | other g => exact (mean_pure ..).trans (Eq.symm ((mean_map _ _ _).trans (mean_pure (side g) _)))
    | hash z => rw [route, law_ask (ha z), i]; exact (mean_pure ..).trans (Eq.symm ((mean_map _ _ _).trans (mean_pure (codeAt ask side₁ T z) _)))
    | prove s w =>
      rw [Scheme.proving, fixed_bind, fixed_full, PMF.pure_bind]
      by_cases c : (S.outer X M).rel (fullAt W₀ run side s) w
      · have := (fixed_routed hn hr _).trans (fixed_prove hS hβ ⟨(fullAt W₀ run side s, w), c⟩ (μ.pts T))
        erw [route_pos c, if_pos c, fixed_own, lawWith_call, counter_prove]
        simp only [via_bind] at this
        refine Eq.trans ?_ (congrArg (fun p => mean (PMF.map (·, ()) p) ψ) (Eq.trans ?_ this)).symm
        · simp only [Kinds.Run.old, realRun, mean_map]
        · congr 1
          simp only [via_bind]
          congr 1; funext π; cases π; exacts [rfl, by simp [Setup.tag]]
      · erw [route_neg c, if_neg c]; exact (mean_pure ..).trans (Eq.symm ((mean_map _ _ _).trans (mean_pure none _)))
/-- **The simulated world.** -/
theorem sim_desk {query} (hq : ∀ l z, fixed (codeAt ask side₁ T) ((toldBy W₀ run query).ask (tests (witsOf l)) (bookOf μ T l) z) =
      .pure (codeAt ask side₁ (view (Late.read (outOf μ T) l) T) z)) (B : (sch W₀ run).Wants RG (sch W₀ run).Wit Prop) :
    mean (fixed (Math.join side (codeAt ask side₁ T)) (Prod.fst <$> B.serve (toldBy W₀ run query).host ([], []))) ind =
      mean (lawWith (desk side₁ False T ((simRun μ).old T)) (player W₀ run side ask B) []) fun r => ind r.1 := by
  rw [Vole.fixed_map, mean_map, Late.fixed_serve, desk_eq, ← counter_map (rep := fun a => (outOf μ T a).reply)
    (look := fun l => view (Late.read (outOf μ T) l) T) (sv := fun s _ => drawn.map (s, ·)) (outOf μ T) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => PMF.map_comp ..), player, lawWith_via]
  refine (through (fun l => (bookOf μ T l, witsOf l)) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun c l _ ψ => ?_) B
    (fun r => ind r.1) [] trivial).symm
  cases c with
  | other g => exact (mean_pure ..).trans (mean_pure ..).symm
  | hash z =>
    rw [route, law_ask (ha z), Scheme.Told.host, Vole.fixed_map, fixed_own]
    erw [hq]
    exact (mean_pure ..).trans (Eq.symm ((mean_map _ _ _).trans (mean_pure _ _)))
  | prove s w =>
    rw [Scheme.Told.host, fixed_bind, fixed_full, PMF.pure_bind]
    by_cases c : (S.outer X M).rel (fullAt W₀ run side s) w
    · erw [route_pos c, if_pos c, Vole.fixed_map, fixed_own, lawWith_call, counter_prove]
      dsimp only [Book.add]
      erw [Vole.fixed_map,
        (fixed_routed hn hr _).trans (fixed_keep ⟨(fullAt W₀ run side s, w), c⟩ (μ.pts T))]
      simp only [mean_map, length_book]; rfl
    · erw [route_neg c, if_neg c]; exact (mean_pure ..).trans (mean_pure ..).symm
end Games

/-! ## The code's hash calls at the desk -/
/-- The block whose answer a call reads, if it is near. -/
def askBlock {G₁ : Type} {R₁ : G₁ → Type} : (b : S.Hash ℓ X M) → Player ℓ X M R₁ b.Read
  | .outer (.inl a) d => plus (far (.outer (.inl a) d)) <$> call (R := Ask.Reply R₁ _ _) (.hash (saltAt a d))
  | b => if h : near b then call (R := Ask.Reply R₁ Spot.Ans _) (.hash (⟨b, h⟩ : Spot ℓ X M)) else pure (far b)
def askCall {G₁ : Type} {R₁ : G₁ → Type} (y : (S.blocks ℓ X M u).Call) : Player ℓ X M R₁ ((S.blocks ℓ X M u).Ans y) :=
  (fun v => (u.split y.1).symm (v, x y.1) y.2) <$> askBlock far y.1
theorem askCall_reads {G₁ : Type} {R₁ : G₁ → Type} (m y) : Reads oracles m (askCall (R₁ := R₁) u far x y) 1 := by
  rcases y with ⟨_ | ⟨b | b, d⟩ | _, j⟩ <;> simp only [askCall, askBlock] <;> (try split) <;>
    first | exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩ | trivial
theorem val_askCall {G₁ : Type} {R₁ : G₁ → Type} (side₁ : Table R₁) (y) :
    val (answer side₁ T) (askCall u far x y) = codeOf u (blockOf far T) x y := by
  rw [askCall, val_map]
  refine congrArg (fun v => (u.split y.1).symm (v, x y.1) y.2) ?_
  have (b : S.Hash ℓ X M) : val (answer side₁ T) (if h : near b then call (R := Ask.Reply R₁ Spot.Ans (Reply S X M)) (.hash (⟨b, h⟩ : Spot ℓ X M))
      else pure (far b) : Player ℓ X M R₁ b.Read) = if h : near b then T ⟨b, h⟩ else far b := by split <;> rfl
  rcases y with ⟨_ | ⟨b | b, d⟩ | _, j⟩
  exacts [this _, rfl, this _, this _]
end Vrf.Ring.Hide
