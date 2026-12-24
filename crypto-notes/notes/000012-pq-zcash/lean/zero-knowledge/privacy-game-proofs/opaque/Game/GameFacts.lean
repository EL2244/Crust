import Game.RepeatPattern
/-! # Two facts about the game alone: no hidden bit in refusals, and late matching -/
namespace PrivacyGame
open Hide
variable {G : Sig} (E vmax : Nat) (S : Scheme G) (X : Pub G → Query G → Bool) (ω : G.ι → Nat) (b : Bool)
/-- the queries of a run with their answers, as in the game -/
def view : Adv G → Pub G → Priv G → List (Query G × Ans G)
  | .out _, _, _ => [] | .call c k, C, σ => let r := S.call c ω C.L σ.box; view (k r.1) C { σ with box := r.2 }
  | .query q k, C, σ => let r := if C.allows E vmax X q then answer E S ω b C σ q else (.refused, σ)
    (q, r.1) :: view (k r.1) (C.after E q r.1) r.2
/-- books, history and chain, computed from a view -/
def Pub.read (C : Pub G) (l : List (Query G × Ans G)) : Pub G := l.foldl (fun C x => C.after E x.1 x.2) C
variable {E vmax S X ω b}
theorem show_ne {σ : Priv G} {K y r} : (σ.show S K y r).1 ≠ .refused := by rcases r with _ | ⟨_, _⟩ <;> nofun
theorem elim_ne {α} {x : Option α} {f : α → Ans G} (h : ∀ a, f a ≠ .refused) : x.elim .fail f ≠ .refused := by
  cases x; exacts [nofun, h _]
theorem answer_ne {C : Pub G} {σ q} (h : C.allows E vmax X q) : (answer E S ω b C σ q).1 ≠ .refused := by
  cases q <;> simp only [answer]
  · split; exacts [elim_ne nofun, show_ne]
  · split; nofun; split <;> nofun
  · exact show_ne
  · cases List.mapM σ.find _; nofun
    simp only [Option.elim]; split; exacts [nofun, elim_ne nofun]
  · simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (h.2 b); rw [e]; exact elim_ne nofun
  · split <;> nofun
/-- **No hidden bit.** A query is refused iff a function of the earlier view says so; it reads neither b, ω nor S. -/
theorem refused_iff (A : Adv G) : ∀ {C σ l q a l'}, view E vmax S X ω b A C σ = l ++ (q, a) :: l' →
    (a = .refused ↔ (C.read E l).allows E vmax X q = false) := by
  induction A with
  | out => intro _ _ l _ _ _ e; cases l <;> cases e
  | call c k ih => exact fun e => ih _ e
  | query q k ih =>
    intro C σ l q' a l' e
    cases l with
    | cons x l => cases (List.cons.inj e).1; exact ih _ (l := l) (List.cons.inj e).2
    | nil =>
      cases (List.cons.inj e).1
      cases h : C.allows E vmax X q <;> simp [Pub.read, h]
      exact answer_ne h
/-- The history only grows, and some bijection fits all of it. -/
theorem after_fair {C : Pub G} {q a} (h : C.allows E vmax X q) (j : ∃ β, J C.toHist β) :
    C.toHist.Le (C.after E q a).toHist ∧ ∃ β, J (C.after E q a).toHist β := by
  have same : C.toHist.Le C.toHist := ⟨List.prefix_rfl, fun _ => id, fun _ => id⟩
  cases q <;> cases a <;> try exact ⟨same, j⟩
  all_goals simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq] at h; refine ⟨C.le_add E _, ?_⟩
  · rename_i i β _ _ _ _
    refine h.2.2.elim (fun c => ?_) fun c => ⟨β, c⟩
    have : C.add E (.seen i β) = C.toHist := by
      cases e : i false <;> simp [e, Ins.common] at c <;> simp [Pub.add, Pub.news, Pub.vers, e, Ins.ver]
    show ∃ γ, J (C.add E (.seen i β)) γ
    exact this ▸ j
  · exact ⟨_, h.2.2⟩

/-! ## The leak. π lists, for each payment named, n distinct words; their order is the order of its slots. -/
/-- a showing as A sees it: place q of a shown form, or an Ask -/
inductive Shw (G : Sig) | place (y : Frm) (q : Nat) | ask (x : Showing G)
def Shw.lo : Shw G → Nat | .place y _ => y.e | .ask x => x.lo
def Shw.hi : Shw G → Nat | .place y _ => y.e + 2 | .ask x => x.hi
def Hist.Has (H : Hist G) (u q : Nat) : Prop := ∃ p : Pay G, H.pays.lookup u = some p ∧ q < p.n
def Shw.In (H : Hist G) : Shw G → Prop | .place y q => y ∈ H.forms ∧ H.Has y.u q | .ask x => x ∈ H.asks
/-- the plan of u on side d, with the slot that sits at place q -/
def Hist.slot (H : Hist G) (d : Bool) (π : List (List Nat)) (u q : Nat) : Option (Side G × Nat) :=
  (H.pays.lookup u).map fun p => (p d, slotAt π ((H.pays.map (·.1)).idxOf u) q)
def Shw.thing (H : Hist G) (d : Bool) (π : List (List Nat)) : Shw G → Option (Thing G)
  | .place y q => (H.slot d π y.u q).map fun x => x.1.name y.u x.2 | .ask x => x.x d
/-- An adversary that sees coins and the leak. grow: queries are booked. link: do two showings name one thing?
opn: address and value at a place, if open. kind: is the place an output? same: are two published values one word? -/
inductive LAdv (G : Sig) | out (b : Bool) | coin (k : Nat → LAdv G) | grow (H : Hist G) (k : LAdv G)
  | link (x y : Shw G) (k : Bool → LAdv G) | opn (u q : Nat) (k : Option (G.Adr × Nat) → LAdv G)
  | kind (u q : Nat) (k : Bool → LAdv G) | same (x y : Pos G) (k : Bool → LAdv G)
def LAdv.Fair : LAdv G → Hist G → Prop
  | .out _, _ => True | .coin k, H => ∀ v, (k v).Fair H
  | .grow H' k, H => H.Le H' ∧ (∃ β, J H' β) ∧ k.Fair H'                 -- β is named afresh
  | .link x y k, H => x.In H ∧ y.In H ∧ max x.lo y.lo < min x.hi y.hi ∧ ∀ v, (k v).Fair H
  | .opn u q k, H => H.Has u q ∧ ∀ v, (k v).Fair H
  | .kind u q k, H => H.Has u q ∧ (∃ y ∈ H.forms, ∃ z ∈ H.forms, y.u = u ∧ z.u = u ∧ y.e ≠ z.e) ∧ ∀ v, (k v).Fair H
  | .same x y k, H => x.Ok H ∧ y.Ok H ∧ ∀ v, (k v).Fair H
def orders (N : Nat) : List Nat → List (List Nat) → (List (List Nat) → ℚ) → ℚ
  | [], π, f => f π | n :: l, π, f => draws N n [] fun c => orders N l (π ++ [c]) f
/-- the probability of output b on side d (a tie among order words ends the run with no output) -/
def LAdv.pr (N : Nat) (d b : Bool) : LAdv G → Hist G → List (List Nat) → ℚ
  | .out a, _, _ => if a = b then 1 else 0 | .coin k, H, π => avg N fun v => (k v).pr N d b H π
  | .grow H' k, H, π => orders N ((H'.pays.drop H.pays.length).map (Pay.n ·.2)) π (k.pr N d b H')
  | .link x y k, H, π => (k (x.thing H d π = y.thing H d π)).pr N d b H π
  | .opn u q k, H, π => (k ((H.slot d π u q).bind fun x => x.1.opn x.2)).pr N d b H π
  | .kind u q k, H, π => (k ((H.slot d π u q).any fun x => (x.1.name u x.2).isOut)).pr N d b H π
  | .same x y k, H, π => (k (x.label d π = y.label d π)).pr N d b H π
variable {N : Nat} {H : Hist G}
theorem Bal.orders {𝓑 u} : ∀ (l : List (Nat × Pay G)) {sh}, Bal N (sh ++ l.map fun p => (Pay.n p.2, fun _ => 0)) 𝓑 u →
    Bal N sh 𝓑 fun d b π => orders N (l.map (Pay.n ·.2)) π (u d b)
  | [], _, h => by simpa [PrivacyGame.orders] using h
  | x :: l, sh, h => (Bal.orders l (sh := sh ++ [_]) (by simpa using h)).plan
theorem Shw.showing {β σ π} (g : ∀ (i u : Nat) (p : Pay G), H.pays[i]? = some (u, p) → Keeps (σ i) p.n ∧
    ∀ j < p.n, σ i (β u j) = j) (f : Fits N H.sh π) {x : Shw G} (i : x.In H) : ∃ a ∈ H.showings β, a.lo = x.lo ∧
    a.hi = x.hi ∧ x.thing H false π = some (a.x false) ∧ x.thing H true (act σ π) = some (a.x true) := by
  cases x with
  | ask x => exact ⟨x, mem_showings.2 (.inl i), rfl, rfl, rfl, rfl⟩
  | place y q =>
    obtain ⟨m, p, e, l⟩ := i
    obtain ⟨a, c⟩ := slot_act f (show H.At _ y.u p from ⟨e, rfl⟩) l (g _ _ _ (look_idx e))
    exact ⟨_, mem_showings.2 (.inr ⟨y, m, p, e, _, a, rfl⟩), rfl, rfl, by simp [Shw.thing, Hist.slot, e],
      by simp [Shw.thing, Hist.slot, e, c]⟩
theorem LAdv.bal (A : LAdv G) : ∀ H, (∃ β, J H β) → A.Fair H → Bal N H.sh (Adm H) fun d b π => A.pr N d b H π := by
  induction A with
  | out a => exact fun H ⟨_, j⟩ _ => .ret a ((adm_ex j).imp fun _ a => ⟨a, a.keeps⟩)
  | coin k ih => exact fun H j f => .coin fun v => ih v H j (f v)
  | grow H' k ih =>
    rintro H - ⟨l, j, f⟩
    obtain ⟨x, e⟩ := l.pays
    have := (ih H' j f).mono fun _ => Adm.mono l
    rw [Hist.sh, ← e, List.map_append] at this
    simp only [LAdv.pr, ← e, List.drop_left]
    exact this.orders x
  | link x y k ih =>
    rintro H j ⟨a, c, m, f⟩
    refine .obs (fun d π => decide (x.thing H d π = y.thing H d π)) ?_ fun v => ih v H j (f v)
    rintro σ ⟨β, j, g⟩ π t
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := Shw.showing g t a; obtain ⟨c, c1, c2, c3, c4, c5⟩ := Shw.showing g t c
    simp only [a4, a5, c4, c5, Option.some.injEq, j.2.2.1 a a1 c c1 (by rwa [a2, a3, c2, c3])]
  | opn u q k ih =>
    rintro H j ⟨⟨p, e, l⟩, f⟩
    refine .obs (fun d π => (H.slot d π u q).bind fun x => x.1.opn x.2) (fun σ a π t => ?_) fun v => ih v H j (f v)
    simpa [Hist.slot, e] using a.opn t (show H.At _ u p from ⟨e, rfl⟩) l
  | kind u q k ih =>
    rintro H j ⟨⟨p, e, l⟩, ⟨y, m, z, m', rfl, e', c⟩, f⟩
    refine .obs (fun d π => (H.slot d π y.u q).any fun x => (x.1.name y.u x.2).isOut) ?_ fun v => ih v H j (f v)
    rintro σ ⟨β, j, g⟩ π t
    obtain ⟨a, s⟩ := slot_act t (show H.At _ y.u p from ⟨e, rfl⟩) l (g _ _ _ (look_idx e))
    simp only [Hist.slot, e, Option.map_some, Option.any_some, s]
    rw [Bool.eq_iff_iff, name_out, name_out]; exact j.2.2.2 y m z m' e'.symm c p e _ a
  | same x y k ih =>
    rintro H j ⟨a, c, f⟩
    exact .obs (fun d π => decide (x.label d π = y.label d π)) (fun σ g π t => by simp only [g.label t a c])
      fun v => ih v H j (f v)
/-- **Late matching.** The leak has the same distribution on both sides. -/
theorem late_matching (A : LAdv G) (f : A.Fair ⟨[], [], []⟩) (b : Bool) :
    A.pr N false b ⟨[], [], []⟩ [] = A.pr N true b ⟨[], [], []⟩ [] :=
  (A.bal ⟨[], [], []⟩ ⟨fun _ => id, nofun, nofun, nofun, nofun⟩ f).sides b

/-! Not void: two notes paid, then one asked for; the bijection turns from the identity to the swap. With a second
Ask that no bijection fits, the sides differ. -/
abbrev G0 : Sig := ⟨Nat, Nat, Unit, Unit, Nat, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
def H1 : Hist G0 := ⟨[(7, fun _ => ⟨0, 0, (), [], [.inp (.given 0), .inp (.given 1)]⟩)], [⟨7, 0, 0⟩], []⟩
def s0 : Showing G0 := ⟨0, 1, fun d => .note (.given d.toNat)⟩
def s1 : Showing G0 := ⟨1, 2, fun _ => .note (.given 0)⟩
def A1 (k : Bool → LAdv G0) : LAdv G0 := .grow H1 (.grow { H1 with asks := [s0] } (.link (.place ⟨7, 0, 0⟩ 0) (.ask s0) k))
theorem fair_example : (A1 .out).Fair ⟨[], [], []⟩ ∧ ¬ J { H1 with asks := [s0] } (fun _ => id) ∧
    ∀ d, (A1 .out).pr 2 d true ⟨[], [], []⟩ [] = 1 / 4 :=
  ⟨⟨⟨List.nil_prefix, nofun, nofun⟩, ⟨fun _ => id, by decide⟩, ⟨List.prefix_rfl, fun _ => id, nofun⟩,
    ⟨fun _ => (1 - ·), by decide⟩, ⟨.head _, _, rfl, by decide⟩, .head _, by decide, fun _ => trivial⟩,
    by decide, by decide +kernel⟩
theorem unfair_example (d) : (A1 fun x => .grow { H1 with asks := [s0, s1] } (.link (.place ⟨7, 0, 0⟩ 0) (.ask s1)
    fun y => .out (x == y))).pr 2 d true ⟨[], [], []⟩ [] = if d then 0 else 1 / 2 := by revert d; decide +kernel
#print axioms late_matching
#print axioms refused_iff
end PrivacyGame
