import WalletGames.Game
/-! What a run touches. Laws speak of a universe; off a clash they hold of the run's own. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N}
structure Univ (P : Prog N) where
  blk : Chain N → N.Blk → N.Wit → Prop
  (rq : Nat → P.Req → Prop) (word : N.I → Prop) (st : P.St → Prop) (msg : P.Msg → Prop) (act : Nat → Act N.I → Prop)      -- party and request; coins
def Move.co : Move P → N.I
  | .boot _ _ _ _ _ _ _ _ _ c | .act _ _ _ c | .drop _ _ c | .look _ c | .stale _ c | .tick _ c | .press _ c _ | .reply _ _ _ c | .forge _ _ _ _ c | .net _ _ _ _ _ c | .pass _ _ c => c | _ => N.gen
variable (U : Univ P) (E : Env N)
def Univ.ch : Chain N → Prop | [] => True | b :: c => (∃ t s, U.blk c b t ∧ N.ok c b t = some s) ∧ ch c
structure Univ.Has (w : World P) (m : Move P) (v : World P) : Prop where
  (co : U.word m.co) (gen : U.word N.gen)
  blk : ∀ p b t, m = .mine p b t → ∀ c ∈ w.chain p, U.blk c b t
  rq : ∀ r ∈ v.recs, ∀ p ∈ r.who, U.rq p r.q
  act : ∀ i, ∀ a ∈ v.acts[i]?, U.act i a
  st : ∀ h ∈ v.snaps, U.st h.st ∧ ∀ t c s a b x, (t, c, Tok.net s a b x) ∈ h.ln.pub → U.msg x
inductive Play : World P → Prop
  | nil : Play {}
  | cons {w m v} : Play w → step E w m = some v → U.Has w m v → Play v
/-- the run's own universe -/
def Univ.of (ms : List (Move P)) : Univ P := let At (w) := ∃ a, a <+: ms ∧ run E a = some w
  ⟨fun c b t => ∃ w p, At w ∧ .mine p b t ∈ ms ∧ c ∈ w.chain p, fun p q => ∃ w, At w ∧ ∃ r ∈ w.recs, p ∈ r.who ∧ r.q = q, fun c => c = N.gen ∨ ∃ m ∈ ms, m.co = c,
    fun s => ∃ w, At w ∧ ∃ h ∈ w.snaps, h.st = s, fun x => ∃ w, At w ∧ ∃ h ∈ w.snaps, ∃ t c s a b, (t, c, Tok.net s a b x) ∈ h.ln.pub, fun i a => ∃ w, At w ∧ a ∈ w.acts[i]?⟩
variable {U E}
theorem play_of {ms : List (Move P)} : ∀ (a : List (Move P)) {w}, a.reverse <+: ms → run E a.reverse = some w → Play (.of E ms) E w
  | [], _, _, h => by cases h; exact .nil
  | m :: a, v, p, h => by
    have h0 := h; rw [List.reverse_cons] at p h h0; simp only [run, List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff, List.foldlM_cons, List.foldlM_nil, Option.pure_def, Option.some.injEq, exists_eq_right] at h
    obtain ⟨w, x, y⟩ := h; have q := (List.prefix_append _ _).trans p; have u : m ∈ ms := p.subset (by simp)
    exact .cons (play_of a q x) y ⟨.inr ⟨m, u, rfl⟩, .inl rfl, fun _ _ _ e c z => ⟨w, _, ⟨_, q, x⟩, e ▸ u, z⟩, fun r z _ o => ⟨v, ⟨_, p, h0⟩, r, z, o, rfl⟩, fun _ _ z => ⟨v, ⟨_, p, h0⟩, z⟩,
      fun s z => ⟨⟨v, ⟨_, p, h0⟩, s, z, rfl⟩, fun _ _ _ _ _ _ o => ⟨v, ⟨_, p, h0⟩, s, z, _, _, _, _, _, o⟩⟩⟩
/-- a game proved of plays under laws is met, if the laws hold off a clash -/
theorem meets_of {calls g} {Law : Env N → Univ P → Prop} (a : ∀ E U w, E.wf → Law E U → Play U E w → g ∉ w.alarm)
    (b : ∀ E ms w, E.wf → ms.length < 2 ^ 32 → run E ms = some w → w.now < 2 ^ 32 → ¬N.clash (calls E ms) → Law E (.of E ms)) : Meets P calls g := fun E ms w f l r t x =>
  Classical.byContradiction fun n => a E _ w f (b E ms w f l r t n) (play_of ms.reverse (by simp) (by simpa using r)) x
variable (U E)
/-- key pages that p approves -/
def Yes (p : Nat) : Scr N.I → Prop
  | .one i _ => i < N.accts | .enrol l _ t n => ∃ g ∈ E.grps, g.label = l ∧ p ∈ g.hon ∧ g.t = t ∧ g.mem.length = n | _ => True
def Drew0 (p : Nat) (q : P.Req) (s : Scr N.I) (y : P.Rep × Sigs N.I) : Prop := U.rq p q ∧ ∃ sd ∈ E.seeds[p]?, ∃ co pg, U.word co ∧ P.dev sd q co = some (pg, y) ∧ N.read pg = some s
/-- party p's device read q and drew s; each tag of its own in q was new in a reply that p approved -/
def Drew (p : Nat) (q : P.Req) (s : Scr N.I) (y : P.Rep × Sigs N.I) : Prop := Drew0 U E p q s y ∧
  ∀ x ∈ P.tags q, ∀ sd ∈ E.seeds[p]?, x.2 = N.mac sd x.1 → ∃ q s y, Drew0 U E p q s y ∧ Yes E p s ∧ x.2 ∉ (P.tags q).map (·.2) ∧ x.2 ∈ P.gave y.1
/-- the account on the pages, and its name -/
def Scr.acct {I} : Scr I → Option (I × Bool × I) | .pay z _ => z.lab.map (z.src, ·) | .addr a _ _ l => some (a, l) | _ => none
/-- keys that honest devices stand behind -/
inductive Hon : N.Key → Prop
  | one {sd i} : sd ∈ E.seeds → i < N.accts → Hon (N.one sd i)
  | many {p q l a t n y R} : Drew U E p q (.enrol l a t n) y → Yes E p (.enrol l a t n) → P.ros q = some R → Hon (N.many R)
/-- node and device: t of n places sign; a place has keys, an owner; a message names a txid -/
structure LawL where
  (t n : N.Key → Nat) (At : N.Key → Nat → N.I → Prop) (Own : Nat → N.Key → Nat → Prop) (Msg : N.Key → N.I → N.I → Prop)
  avk : ∀ {k k'}, Hon U E k → Hon U E k' → N.avk k = N.avk k' → k = k'
  one : ∀ {p sd i}, E.seeds[p]? = some sd → i < N.accts → t (N.one sd i) = 1 ∧ n (N.one sd i) = 1 ∧ Own p (N.one sd i) 0
  many : ∀ {p q l a t' n' y}, Drew U E p q (.enrol l a t' n') y → ∃ R, P.ros q = some R ∧ N.avk (N.many R) = a ∧ t (N.many R) = t' ∧ n (N.many R) = n' ∧ ∃ j, Own p (N.many R) j
  own : ∀ {p p' k j}, Hon U E k → Own p k j → j < n k ∧ (Own p' k j → p = p') ∧ ∀ vk, At k j vk → ∃ sd ∈ E.seeds, N.mine sd (E.grps.map (·.label)) vk = true
  sig : ∀ {p p' q s y k j vk m x}, Drew U E p q s y → (vk, m) ∈ y.2 → Hon U E k → Own p' k j → At k j vk → Msg k m x → Own p k j ∧ P.about q = x ∧ ∃ z r, s = .pay z r ∧ z.src = N.avk k
  lab1 : ∀ {p q s y a i sd}, Drew U E p q s y → s.acct = some (a, true, N.nm i) → i < N.accts → E.seeds[p]? = some sd → a = N.avk (N.one sd i)
  labN : ∀ {p q s y a l}, Drew U E p q s y → s.acct = some (a, false, l) → a = l
  node : ∀ {c b w s k y e}, U.ch c → U.blk c b w → N.ok c b w = some s → Hon U E k → y ∈ walk k 0 c b → e ∈ y.2 → N.hit k c b y.1 e.1 = true → (mined (b :: c)).count (N.txid y.1) = 1 ∧
      ∃ J : List Nat, J.Nodup ∧ t k ≤ J.length ∧ ∀ j ∈ J, j < n k ∧ ∃ vk m, (vk, m) ∈ s ∧ At k j vk ∧ Msg k m (N.txid y.1)
  page : ∀ {c b k k0 y p q z a i x l g v}, U.act i (.pay x l g v) → z.fits x = true → (x.to.all fun t => t.2.1 == 0 || x.strs.any (N.fpOf · == t.1)) = true → U.ch (b :: c) → Hon U E k → Hon U E k0 → y ∈ walk k 0 c b → Drew U E p q (.pay z 0) a → z.src = N.avk k0 → P.about q = N.txid y.1 → (mined (b :: c)).count (N.txid y.1) = 1 →
    let gone := (y.2.map (·.1)).filter (N.hit k c b y.1); let new := (N.made k c b y.1).filter fun i => y.2.all (·.1.id != i.id)
    let due := z.to.filter fun t => t.2.1 != 0 && x.strs.any fun s => N.fpOf s == t.1 && N.owns k s
    sub due (new.map (·.to)) = true ∧ (z.src = N.avk k → sumV gone - sumV new + (due.map fun t => (t.2.1 : Int)).sum ≤ z.cost ∧ new.countP (fun e => e.to.2.1 != 0 && e.kind == 0) ≤ due.length + 3 ∧ ∀ t ∈ z.total, sumV gone ≤ t) ∧ c.length ≤ z.till ∧ N.pub y.1 = z.out
/-- no secret leaves a device; viewing keys leave on key pages only -/
def LawH : Prop := ∀ {p q s y sd}, Drew U E p q s y → E.seeds[p]? = some sd → ∀ z ∈ P.repW y.1 ++ y.2.flatMap fun g => [g.1, g.2], z ∈ P.reqW q ∨ z ∉ N.secret sd (E.grps.map (·.label)) ∧
  ((match s with | .pay .. | .addr .. => True | _ => False) → ∀ k, Hon U E k → z ∉ N.view k)
end LedgerRules.HushGames
