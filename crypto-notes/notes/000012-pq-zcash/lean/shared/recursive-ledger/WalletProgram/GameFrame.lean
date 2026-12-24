import WalletProgram.PrimitiveMoves
/-! The frame: a game is proved by a Plug. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} (E : Env N) {w v : World P}
def tokOf : In N P.Msg P.Req P.Rep → Option (Tok P) | .net s a b m => some (.net s a b m) | .tick => some .tick | .stale => some .stale | .act _ (.serv s) .. => some (.opt s) | _ => none
/-- the game's notes on an input; stop, sig, nay: unfold feed -/
structure Book (w : World P) (h : Host P) (x : In N P.Msg P.Req P.Rep) (b : Host P) : Prop where
  e : b.e = { h.e with armed := b.e.armed, last := w.now, ok := b.ok, heard := b.heard, stop := b.ln.stop, sig := b.ln.sig, nay := b.ln.nay }
  ok : b.ok = (match (generalizing := false) x with | .stale => some w.now | _ => h.ok)
  heard : b.heard = (match (generalizing := false) x with | .net _ hs .. => hs | _ => []) ++ h.heard
  armed : b.e.armed = (let a := if h.last + N.gap < w.now then [] else h.e.armed
    match (generalizing := false) x with | .act _ (.serv _) .. => a | .act i _ g _ => (i, none, g, []) :: a.filter (·.1 != i) | .drop i => a.filter (·.1 != i) | _ => a)
  stop : b.ln.stop = (match (generalizing := false) x with | .drop i => [i] | _ => []) ++ h.ln.stop
  sig : b.ln.sig = (match (generalizing := false) x with | .rep m q r => ((h.who E m).filter fun _ => r.isSome && h.shown.isSome && h.ln.know.any (·.2 == P.about q)).toList.map (P.about q, ·) | _ => []) ++ h.ln.sig
  nay : h.ln.nay ⊆ b.ln.nay
variable {E}
theorem feed_eq {i co x h} (a : w.hosts[i]? = some h) : ∃ b, Book E w h x b ∧ feed E i co w x = close E w i co { b with st := (P.step h.st w.now co x).1 } (P.tip h.st) (tokOf x) (P.step h.st w.now co x).2 := by
  suffices ∃ b, feed E i co w x = close E w i co { b with st := (P.step b.st w.now co x).1 } (P.tip b.st) (tokOf x) (P.step b.st w.now co x).2 ∧ Book E w h x b by
    obtain ⟨b, e, k⟩ := this; rw [show b.st = h.st from (congrArg HE.st k.e :)] at e; exact ⟨b, k, e⟩
  refine ⟨_, by unfold feed; rw [a]; rfl, ?_⟩; generalize hh : (if h.last + N.gap < w.now then _ else _ : Host P) = h1
  have e1 : h1.e = { h.e with armed := if h.last + N.gap < w.now then [] else h.e.armed, last := w.now } := by subst hh; split <;> rfl
  have fm (i) : (h1.armed.filter (·.id != i)).map (·.e) = h1.e.armed.filter (·.1 != i) := by simp only [Host.e, filter_map]; rfl
  · have w1 : h1.who E = h.who E := by subst hh; split <;> rfl
    suffices ∀ {b : Host P} (c : HE P), b.e = c → (c = { h1.e with armed := c.armed, ok := c.ok, heard := c.heard, stop := c.stop, sig := c.sig, nay := c.nay } ∧ c.ok = (match x with | .stale => some w.now | _ => h1.e.ok) ∧
        c.heard = (match x with | .net _ hs .. => hs | _ => []) ++ h1.e.heard ∧
        c.armed = (match x with | .act _ (.serv _) .. => h1.e.armed | .act i _ g _ => (i, none, g, []) :: h1.e.armed.filter (·.1 != i) | .drop i => h1.e.armed.filter (·.1 != i) | _ => h1.e.armed) ∧ c.stop = (match x with | .drop i => [i] | _ => []) ++ h1.e.stop ∧
        c.sig = (match x with | .rep m q r => ((h1.who E m).filter fun _ => r.isSome && h1.e.shown.isSome && h1.e.know.any (·.2 == P.about q)).toList.map (P.about q, ·) | _ => []) ++ h1.e.sig ∧ h1.e.nay ⊆ c.nay) → Book E w h x b by
      split
      · exact this _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id⟩
      · refine this _ rfl ⟨rfl, rfl, rfl, ?_, rfl, rfl, fun _ => id⟩; rename_i a _ _ n; cases a; exact congrArg _ (fm _); exact congrArg _ (fm _); exact (n _ rfl).elim
      · exact this _ rfl ⟨rfl, rfl, rfl, fm _, rfl, rfl, fun _ => id⟩
      · exact this _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id⟩
      · exact this _ rfl ⟨rfl, rfl, rfl, (map_map ..).trans (map_congr_left fun _ _ => (apply_ite Arm.e ..).trans (ite_self _)), rfl, rfl, by dsimp only [Host.e]; split; exact subset_cons_self ..; exact fun _ => id⟩
      · exact this _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id⟩
      · cases x <;> first | exact this _ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id⟩ | (exfalso; solve_by_elim)
    rintro b _ rfl ⟨p0, p1, p2, p3, p4, p5, p6⟩
    rw [e1] at p0 p1 p2 p3 p4 p5 p6; rw [w1] at p5; exact ⟨p0, by cases x <;> exact p1, by cases x <;> exact p2, by cases x <;> first | exact p3 | (rename_i a _ _; cases a <;> exact p3), by cases x <;> exact p4, by cases x <;> exact p5, p6⟩
/-- worlds that differ in hosts, disks and other games' alarms -/
structure Eqv (w v : World P) : Prop where
  same : v.now = w.now ∧ v.chains = w.chains ∧ v.best = w.best ∧ v.acts = w.acts ∧ v.recs.map (·.e) = w.recs.map (·.e) ∧ v.dead = w.dead ∧ v.vault = w.vault
  snaps : w.snaps ⊆ v.snaps
  alarm : ∀ g ∈ v.alarm, g ∈ w.alarm ∨ g = .quiet
theorem Eqv.le (a : Eqv w v) : Le w v := ⟨Nat.le_of_eq a.same.1.symm, a.same.2.1 ▸ prefix_rfl, a.snaps, a.same.2.2.2.1 ▸ prefix_rfl, recs_e a.same.2.2.2.2.1⟩
theorem close_eq {i co h old tok os} : ∃ g al, let t := P.tip h.st; let u := os.foldl (emit E i co) { w with hosts := w.hosts.set i g, alarm := al }
    close E w i co h old tok os = { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (P.disk h.st).1 } ∧ ((w.chain t).isSome = true → ∀ a ∈ al, a ∈ w.alarm ∨ a = .quiet) ∧ (∀ k ∈ tok, (w.now, co, k) ∈ g.ln.pub) ∧
    g.e = { h.e with got := g.got, gots := g.got.toList.map (t, ·) ++ if h.shown.isSome then h.gots else [] } ∧
    g.got = (((h.gots.lookup t).filter fun _ => h.shown.isSome) <|> if ((w.chain t).bind (·.head?)).any (h.heard.contains <| N.hdr ·) then some w.now else none) := by
  refine ⟨_, _, by unfold close; simp only [ring_def]; rfl, fun c a m => ?_, fun k u => by cases u; exact mem_cons_self, ?_⟩
  · rw [if_pos (by exact c), nil_append] at m; exact (mem_append.1 m).symm.imp_right fun m => by generalize (_ && _ : Bool) = ok at m; cases ok <;> simp_all
  · generalize (@ite _ _ (_) (some Tok.start) tok) = tk; generalize (_ == old || _) = b
    cases tk <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact ⟨by simp [Host.e, Host.arms, Arm.e, Function.comp_def], rfl⟩
def HE.fix (e : HE P) : HE P := { e with know := [], armed := [], shown := none, stop := [], nay := [] }
/-- an output touches host i alone -/
structure Ef (i : Nat) (s : Option (N.I × Nat × List N.I × List (Nat × Fate))) (w v : World P) : Prop where
  same : v.snaps = w.snaps ∧ v.files = w.files
  hosts : ∃ f, v.hosts = w.hosts.modify i f ∧ ∀ h, (f h).e.fix = h.e.fix ∧ (f h).ln.pub = h.ln.pub ∧ (f h).shown = (s <|> h.shown)
theorem Ef.refl {i} (w : World P) : Ef i none w w := ⟨⟨rfl, rfl⟩, id, by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem Ef.of {i s} (x : Ef i s w v) (c : World P) (h : c.snaps = v.snaps ∧ c.files = v.files ∧ c.hosts = v.hosts := by exact ⟨rfl, rfl, rfl⟩) : Ef i s w c := ⟨by simp [h, x.same], h.2.2 ▸ x.hosts⟩
theorem Ef.ring {i s g ok} (x : Ef i s w v) : Ef i s w (v.ring g ok) := by rw [ring_def]; exact x.of _
theorem Ef.at {i s f} (x : Ef i none w v) (h : ∀ y, (f y).e.fix = y.e.fix ∧ (f y).ln.pub = y.ln.pub ∧ (f y).shown = (s <|> y.shown) := by exact fun _ => ⟨rfl, rfl, rfl⟩) : Ef i s w (v.at i f) :=
  let ⟨g, a, b⟩ := x.hosts; ⟨x.same, f ∘ g, by simp [World.at, a, modify_modify_eq], fun y => ⟨(h _).1.trans (b y).1, (h _).2.1.trans (b y).2.1, (h _).2.2.trans (by rw [(b y).2.2]; rfl)⟩⟩
macro "efs" : tactic => `(tactic| repeat first | exact Ef.refl _ | refine Ef.ring ?_ | refine Ef.at ?_)
theorem emit_ef {i co h} (a : w.hosts[i]? = some h) (o) : Ef i (match o with | .show t _ s f _ => some (t, w.now, s, f) | _ => none) w (emit E i co w o) ∧
    ∀ y ∈ (emit E i co w o).vault, y ∈ w.vault ∨ o = .keep y.2 ∧ y.1.2 = h.grp.getD 0 := by
  unfold emit; rw [a]; cases o <;> dsimp only
  case ask =>
    unfold onAsk; extract_lets who s arm x keyS a new key w1 w2 w3 w4 w0 w5 owe w6
    have : Ef i none w w5 ∧ w5.vault = w.vault := ⟨by unfold w5 w0 w4 w3 w2 w1; efs, by simp only [w5, w0, w4, w3, w2, w1, ring_def, World.at]⟩
    have : Ef i none w w6 ∧ w6.vault = w.vault := by
      unfold w6; generalize w5 = u at this ⊢; generalize a = b; rcases b with _ | _ | _ | _ <;> first | exact this | exact ⟨this.1.ring.at, by simp only [ring_def, World.at, this]⟩
    exact ⟨this.1.of _, fun _ m => .inl (this.2 ▸ m)⟩
  case get => exact ⟨(Ef.refl w).at fun _ => by split <;> exact ⟨rfl, rfl, rfl⟩, fun _ => .inl⟩
  case send => unfold onSend; exact ⟨((Ef.refl w).ring.ring.of _).at, by simp only [ring_def, World.at]; exact fun _ => .inl⟩
  case «show» => unfold onShow; exact ⟨((Ef.refl w).ring.ring.ring.of _).at (fun _ => ⟨rfl, rfl, by simp only [ring_def]; rfl⟩), by simp only [ring_def, World.at]; exact fun _ => .inl⟩
  case keep => exact ⟨(Ef.refl w).ring.of _, fun y m => (mem_cons.1 m).symm.imp_right fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩
  case say => exact ⟨.refl w, fun _ => .inl⟩
  all_goals exact ⟨(Ef.refl w).ring.ring, by simp only [ring_def]; exact fun _ => .inl⟩
theorem Ef.get {i s h} (x : Ef i s w v) (a : w.hosts[i]? = some h) : (∃ t, v.hosts[i]? = some t ∧ t.e.fix = h.e.fix ∧ t.ln.pub = h.ln.pub ∧ t.shown = (s <|> h.shown)) ∧ ∀ j, j ≠ i → v.hosts[j]? = w.hosts[j]? := by
  obtain ⟨f, e, p⟩ := x.hosts; rw [e]; exact ⟨⟨f h, by simp [a], p h⟩, fun j n => getElem?_modify_ne _ _ n.symm⟩
theorem emits_at {i co} : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → ∃ t, (os.foldl (emit E i co) w).hosts[i]? = some t ∧ t.e.fix = h.e.fix ∧ t.ln.pub = h.ln.pub
  | [], _, h, a => ⟨h, a, rfl, rfl⟩ | o :: os, _, _, a => let ⟨_, b, c, d, _⟩ := ((emit_ef a o).1.get a).1; let ⟨t, x, y, z⟩ := emits_at os b; ⟨t, x, y.trans c, z.trans d⟩
/-- the host as it ends the step is a snapshot -/
theorem close_snap {i co h old tok os} (a : i < w.hosts.length) : ∃ t ∈ (close E w i co h old tok os).snaps, (t.st = h.st ∧ t.own = h.own ∧ t.grp = h.grp ∧ t.born = h.born) ∧ ∀ k ∈ tok, (w.now, co, k) ∈ t.ln.pub := by
  obtain ⟨g, al, e, -, p, q, -⟩ := close_eq (E := E) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := os)
  obtain ⟨t, x, y, z⟩ := emits_at (E := E) (co := co) os (w := { w with hosts := w.hosts.set i g, alarm := al }) (getElem?_set_self a); rw [q] at y
  exact ⟨t, by rw [e]; exact mem_append_right _ (Option.mem_toList.2 x), ⟨(congrArg HE.st y :), (congrArg HE.own y :), (congrArg HE.grp y :), (congrArg HE.born y :)⟩, z ▸ p⟩
end LedgerRules.HushGames
