import WalletProgram.PrimitiveMoves
import WalletProgram.PlayChains
import WalletProgram.LiveClauses
/-! Worlds inside a move; the stages of a pass; what a step does to the fields that LIVE reads. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {U : Univ P} {E : Env N} {w v z : World P}
def Host.lv (h : Host P) := ((h.own, h.grp, h.born, h.upto), h.st, (h.fair, h.passes), (h.beat, h.on, h.file), (h.ln.edit, h.ln.mix, h.ln.cold), h.last, h.ok, h.heard, h.ln.pub)
/-- only host i changes, and not in π -/
structure Kp {α} (π : Host P → α) (i : Nat) (w v : World P) : Prop where
  (oth : ∀ j, j ≠ i → v.hosts[j]? = w.hosts[j]?) (pr : v.hosts.map π = w.hosts.map π) (rest : v.now = w.now ∧ v.snaps = w.snaps ∧ v.files = w.files ∧ v.means = w.means ∧ v.told = w.told ∧ w.vault ⊆ v.vault)
variable {α} {π : Host P → α} {i : Nat}
theorem Kp.refl : Kp π i w w := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id⟩
theorem Kp.of {u} (x : Kp π i w v) (a : u.hosts = v.hosts := by rfl) (b : u.now = v.now ∧ u.snaps = v.snaps ∧ u.files = v.files ∧ u.means = v.means ∧ u.told = v.told := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (c : v.vault ⊆ u.vault := by exact fun _ => id) : Kp π i w u :=
  ⟨a ▸ x.oth, a ▸ x.pr, by simp [b, x.rest], by simp [b, x.rest], by simp [b, x.rest], by simp [b, x.rest], by simp [b, x.rest], x.rest.2.2.2.2.2.trans c⟩
theorem Kp.ring {g ok} (x : Kp π i w v) : Kp π i w (v.ring g ok) := by rw [ring_def]; exact x.of
theorem at_oth {f j} (n : j ≠ i) : (w.at i f).hosts[j]? = w.hosts[j]? := by simp [World.at, getElem?_modify, n.symm]
theorem at_self {f h} (n : w.hosts[i]? = some h) : (w.at i f).hosts[i]? = some (f h) := by simp [World.at, getElem?_modify, n]
theorem Kp.at {f} (x : Kp π i w v) (h : ∀ y, π (f y) = π y := by exact fun _ => rfl) : Kp π i w (v.at i f) := ⟨fun j n => (at_oth n).trans (x.oth j n), (map_modify' h ..).trans x.pr, x.rest⟩
theorem Kp.get (x : Kp π i w v) {h} (a : w.hosts[i]? = some h) : ∃ g, v.hosts[i]? = some g ∧ π g = π h := by
  have := congrArg (·[i]?) x.pr; simp only [getElem?_map, a, Option.map_some] at this; exact Option.map_eq_some_iff.1 this
theorem Kp.rf {a b} (x : Kp π i w v) : Kp π i w { v with recs := a, forms := b } := x.of
macro "kps" : tactic => `(tactic| repeat first | exact Kp.refl | refine Kp.ring ?_ | refine Kp.at ?_)
/-- host i goes from h to g while outputs os leave -/
structure Outs (i : Nat) (w v : World P) (h g : Host P) (os : List (Out N P.Get P.Req P.Job)) : Prop where
  (kp : Kp Host.lv i w v) (new : v.hosts[i]? = some g) (gets : ∀ x, x ∈ g.gets ↔ x ∈ h.gets ∨ .get 0 x ∈ os)
  shown : g.shown = h.shown ∧ (∀ t, ¬Shows os t) ∨ ∃ u a b, g.shown = some (u, w.now, a, b) ∧ Shows os u
theorem emit_outs {co o h} (a : w.hosts[i]? = some h) : ∃ g, Outs i w (emit E i co w o) h g [o] := by
  have dull {v} (x : Kp (fun h => (h.lv, h.gets, h.shown)) i w v) (n : (∀ x, .get 0 x ≠ o) ∧ ∀ t a b c d, .show t a b c d ≠ o) : ∃ g, Outs i w v h g [o] := by
    obtain ⟨g, p, q⟩ := x.get a; simp only [Prod.mk.injEq] at q
    exact ⟨g, ⟨x.oth, by simpa [Function.comp_def] using congrArg (map Prod.fst) x.pr, x.rest⟩, p, fun y => by simp [q, n.1], .inl ⟨q.2.2, fun t ⟨_, _, _, _, m⟩ => n.2 _ _ _ _ _ (mem_singleton.1 m)⟩⟩
  unfold emit; rw [a]; cases o <;> dsimp only
  case get s x => exact ⟨_, Kp.refl.at fun _ => by split <;> rfl, at_self a, fun y => by split <;> simp [*, eq_comm], .inl ⟨by split <;> rfl, fun _ ⟨_, _, _, _, m⟩ => nomatch mem_singleton.1 m⟩⟩
  case «show» =>
    unfold onShow; simp only [ring_def]
    exact ⟨_, Kp.at (Kp.refl.of), at_self a, fun y => by simp, .inr ⟨_, _, _, rfl, _, _, _, _, mem_cons_self⟩⟩
  all_goals refine dull ?_ ⟨nofun, nofun⟩
  case ask => unfold onAsk; refine Kp.rf (v := _) ?_; split; refine Kp.at ?_; all_goals kps
  case send => unfold onSend; refine Kp.at (Kp.rf ?_); kps
  case keep => exact Kp.refl.ring.of (c := by rw [ring_def]; exact subset_cons_self ..)
  all_goals kps
theorem Kp.trans {u} (x : Kp π i w v) (y : Kp π i v u) : Kp π i w u := ⟨fun j n => (y.oth j n).trans (x.oth j n), y.pr.trans x.pr, by simp [x.rest, y.rest], by simp [x.rest, y.rest], by simp [x.rest, y.rest], by simp [x.rest, y.rest], by simp [x.rest, y.rest], x.rest.2.2.2.2.2.trans y.rest.2.2.2.2.2⟩
theorem shows_cons {o} {os : List (Out N P.Get P.Req P.Job)} {t} : Shows (o :: os) t ↔ Shows [o] t ∨ Shows os t := by simp only [Shows, mem_cons, not_mem_nil, or_false, exists_or]
theorem emits_outs {co} : ∀ (os : List _) {w : World P} {h}, w.hosts[i]? = some h → ∃ g, Outs i w (os.foldl (emit E i co) w) h g os
  | [], _, h, a => ⟨h, .refl, a, by simp, .inl ⟨rfl, fun _ ⟨_, _, _, _, m⟩ => nomatch m⟩⟩
  | o :: os, w, h, a => by
    obtain ⟨g, x⟩ := emit_outs (E := E) (co := co) (o := o) a; obtain ⟨f, y⟩ := emits_outs os x.new
    refine ⟨f, x.kp.trans y.kp, y.new, fun t => by simp [y.gets, x.gets, or_assoc], ?_⟩; simp only [shows_cons (os := os)]
    rcases y.shown with y | ⟨u, b, c, y⟩; rotate_left; exact .inr ⟨u, b, c, x.kp.rest.1 ▸ y.1, .inr y.2⟩
    exact x.shown.imp (fun x => ⟨y.1.trans x.1, fun t => not_or.2 ⟨x.2 t, y.2 t⟩⟩) fun ⟨u, b, c, x⟩ => ⟨u, b, c, y.1.trans x.1, .inl x.2⟩
variable (E w) in
def slp (h : Host P) : Host P := if h.last + N.gap < w.now then { h.reset with armed := [], ln.words := 3 :: h.ln.words, last := w.now } else { h with last := w.now }
variable (E w) in
def book (co : N.I) (h : Host P) (x : In N P.Msg P.Req P.Rep) : Host P := match x with
      | .act _ (.serv s) .. => { h with ln.opt := s :: h.ln.opt }
      | .act id a g _ => let r : Arm N := ⟨id, none, g, co, debt E w h id a g, w.best.length, 0, []⟩
        { h with armed := r :: h.armed.filter (·.id != id), ln.words := 4 * id :: h.ln.words }
      | .drop id => { h with armed := h.armed.filter (·.id != id), ln.stop := id :: h.ln.stop, ln.words := (4 * id + 1) :: h.ln.words } | .stale => { h with ok := w.now }
      | .rep m q r => let d := ((h.ln.know.filter fun y => r.isNone && h.grp.isNone && y.2 == P.about q && !h.ln.sig.contains (y.2, h.own) &&
          w.recs.any fun u => u.no && u.use && P.about u.q == y.2).map (·.1))
        { h.arms fun a => if d.contains a.id then { a with owe := none } else a with
          ln.sig := ((h.who E m).filter fun _ => r.isSome && h.shown.isSome && h.ln.know.any (·.2 == P.about q)).toList.map (P.about q, ·) ++ h.ln.sig,
          ln.nay := if r.isNone && h.grp.isNone && h.once.contains (P.about q) && (devB E w h.own q N.gen).any (·.1 matches .pay ..) then P.about q :: h.ln.nay else h.ln.nay }
      | .net _ hs .. => { h with heard := hs ++ h.heard } | _ => h
def tokL (x : In N P.Msg P.Req P.Rep) : Option (Tok P) := (match x with | .net s a b m => some (.net s a b m) | .tick => some .tick | .stale => some .stale | .act _ (.serv s) .. => some (.opt s) | _ => none)
theorem feed_def {co x h} (a : w.hosts[i]? = some h) : feed E i co w x = let g := book E w co (slp w h) x; let y := P.step g.st w.now co x; close E w i co { g with st := y.1 } (P.tip g.st) (tokL x) y.2 := by unfold feed; rw [a]; rfl
variable (w) in
def pre1 (h : Host P) (loud : Bool) : Host P := let t := P.tip h.st
  let hd := ((w.chain t).bind (·.head?)).any (h.heard.contains <| N.hdr ·)
  let got := ((h.gots.lookup t).filter fun _ => h.shown.isSome) <|> if hd then some w.now else none
  { h with began := h.began || loud, got := got, gots := got.toList.map (t, ·) ++ if h.shown.isSome then h.gots else [] }
variable (w) in
def pre2 (h g : Host P) (old : N.I) : Host P := let t := P.tip h.st; if t == old || (w.chain t).all (fun c => under c w.best || (h.shown.bind (w.chain ·.1)).all (weight c ≤ weight ·)) then g else g.arms ({ · with owe := none })
theorem close_def {co h old tok os} : ∃ l p s a, (∀ k ∈ tok, (w.now, co, k) ∈ p) ∧ close E w i co h old tok os = let g := pre2 w h (pre1 w h l) old
    let v := os.foldl (emit E i co) { w with hosts := w.hosts.set i { g with ln.pub := p, ln.said := s }, alarm := a }; { v with snaps := v.snaps ++ v.hosts[i]?.toList, files := v.files ++ (P.disk h.st).1 } := by
  unfold close; extract_lets t v loud tok' hd got g1 g2 s2 g3 w1 s3 w2
  refine ⟨loud, g3.ln.pub, g3.ln.said, s3.alarm, fun k m => by cases m; exact mem_cons_self, ?_⟩
  have : g3 = { g2 with ln.pub := g3.ln.pub, ln.said := g3.ln.said } := by unfold g3; cases tok' <;> rfl
  unfold w2 s3 w1; simp only [ring_def]; rw [this]; rfl
theorem pre_eq {β} {π : Host P → β} {h old l} (b : ∀ h f, π (h.arms f) = π h := by exact fun _ _ => rfl) (c : ∀ h x y z, π { h with began := x, got := y, gots := z } = π h := by exact fun _ _ _ _ => rfl) :
    π (pre2 w h (pre1 w h l) old) = π h := by
  have : π (pre1 w h l) = π h := c ..
  unfold pre2; dsimp only; split; exact this; exact (b ..).trans this
/-- the whole effect of close: h is the host handed in -/
structure Closed (i : Nat) (co : N.I) (tok : Option (Tok P)) (w v : World P) (h g : Host P) (os : List (Out N P.Get P.Req P.Job)) : Prop where
  (oth : ∀ j, j ≠ i → v.hosts[j]? = w.hosts[j]?) (new : v.hosts[i]? = some g) (snaps : v.snaps = w.snaps ++ [g]) (files : v.files = w.files ++ (P.disk g.st).1)
  (rest : v.means = w.means ∧ v.told = w.told ∧ w.vault ⊆ v.vault) (lv : { g with ln.pub := h.ln.pub }.lv = h.lv) (pub : ∀ k ∈ tok, (w.now, co, k) ∈ g.ln.pub)
  (gets : ∀ x, x ∈ g.gets ↔ x ∈ h.gets ∨ .get 0 x ∈ os) (shown : g.shown = h.shown ∧ (∀ t, ¬Shows os t) ∨ ∃ u a b, g.shown = some (u, w.now, a, b) ∧ Shows os u)
theorem close_cl {co h old tok os} (l : i < w.hosts.length) : ∃ g, Closed i co tok w (close E w i co h old tok os) h g os := by
  obtain ⟨lo, p, sd, al, hp, e⟩ := close_def (E := E) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := os); rw [e]; dsimp only
  have e0 := pre_eq (w := w) (π := fun g => ({ g with ln.pub := h.ln.pub }.lv, g.gets, g.shown)) (h := h) (old := old) (l := lo); generalize pre2 .. = g1 at e0 ⊢
  generalize hg : ({ g1 with ln.pub := p, ln.said := sd } : Host P) = g0; generalize hw : World.mk _ _ _ (w.hosts.set i g0) _ _ _ _ _ _ _ _ _ _ = w0
  have a : w0.hosts[i]? = some g0 := by rw [← hw]; simp [l]
  obtain ⟨g, x⟩ := emits_outs (E := E) (co := co) os a; obtain ⟨g', p, q⟩ := x.kp.get a; cases x.new.symm.trans p
  have e : { g0 with ln.pub := h.ln.pub }.lv = h.lv ∧ g0.gets = h.gets ∧ g0.shown = h.shown ∧ ∀ k ∈ tok, (w.now, co, k) ∈ g0.ln.pub := by
    rw [← hg]; exact ⟨congrArg (·.1) e0, congrArg (·.2.1) e0, congrArg (·.2.2) e0, hp⟩
  simp only [Host.lv, Prod.mk.injEq] at q; have r := x.kp.rest; have s : g.st = h.st := q.2.1.trans (congrArg (·.2.1) e.1)
  refine ⟨g, fun j n => (x.kp.oth j n).trans (by rw [← hw]; simp [getElem?_set, n.symm]), x.new, by rw [x.new, r.2.1, ← hw]; rfl, by rw [r.2.2.1, s, ← hw], by subst hw; exact r.2.2.2, ?_, q.2.2.2.2.2.2.2.2 ▸ e.2.2.2, e.2.1 ▸ x.gets, by subst hw; exact e.2.2.1 ▸ x.shown⟩
  rw [← e.1]; simp only [Host.lv, q]
/-- one input to host i -/
structure Fed (i : Nat) (co : N.I) (x : In N P.Msg P.Req P.Rep) (w v : World P) (h g : Host P) : Prop where
  (oth : ∀ j, j ≠ i → v.hosts[j]? = w.hosts[j]?) (new : v.hosts[i]? = some g) (snaps : v.snaps = w.snaps ++ [g]) (files : v.files = w.files ++ (P.disk g.st).1)
  (rest : v.means = w.means ∧ v.told = w.told ∧ w.vault ⊆ v.vault) (st : g.st = (P.step h.st w.now co x).1) (last : g.last = w.now)
  (cfg : g.own = h.own ∧ g.grp = h.grp ∧ g.born = h.born ∧ g.upto = h.upto) (fix : g.beat = h.beat ∧ g.on = h.on ∧ g.file = h.file) (ln : g.ln.edit = h.ln.edit ∧ g.ln.mix = h.ln.mix ∧ g.ln.cold = h.ln.cold)
  (fair : (g.fair, g.passes) = if h.last + N.gap < w.now then (0, 0) else (h.fair, h.passes)) (pub : ∀ s a b m, x = .net s a b m → (w.now, co, .net s a b m) ∈ g.ln.pub)
  (gets : ∀ y, y ∈ g.gets ↔ y ∈ h.gets ∨ .get 0 y ∈ (P.step h.st w.now co x).2)
  shown : g.shown = h.shown ∧ (∀ t, ¬Shows (P.step h.st w.now co x).2 t) ∨ ∃ u a b, g.shown = some (u, w.now, a, b) ∧ Shows (P.step h.st w.now co x).2 u
theorem book_eq {co x h} : (fun h : Host P => ({ h with ok := none, heard := [] }.lv, h.gets, h.shown)) (book E w co h x) = ({ h with ok := none, heard := [] }.lv, h.gets, h.shown) := by
  rcases x with ⟨_, _ | _ | _, _, _⟩ | _ | _ | _ | _ | _ | _ <;> rfl
theorem feed_fed {co x h} (a : w.hosts[i]? = some h) : ∃ g, Fed i co x w (feed E i co w x) h g := by
  rw [feed_def a]; dsimp only; generalize h1 : slp w h = g1; generalize h2 : book E w co g1 x = g2
  let π (h : Host P) := ({ h with ok := none, heard := [] }.lv, h.gets, h.shown)
  have e : π g2 = π g1 := h2 ▸ book_eq
  have f : π g1 = π { h with last := w.now, fair := g1.fair, passes := g1.passes } ∧ (g1.fair, g1.passes) = if h.last + N.gap < w.now then (0, 0) else (h.fair, h.passes) := by unfold slp at h1; split at h1 <;> subst h1 <;> exact ⟨rfl, by simp only [*]; rfl⟩
  have e := e.trans f.1; simp only [π, Host.lv, Prod.mk.injEq] at e; rw [e.1.2.1]
  obtain ⟨g, c⟩ := close_cl (E := E) (co := co) (h := { g2 with st := (P.step h.st w.now co x).1 }) (old := P.tip h.st) (tok := tokL x) (os := (P.step h.st w.now co x).2) (List.getElem?_eq_some_iff.1 a).1
  have q := c.lv; simp only [Host.lv, Prod.mk.injEq] at q
  exact ⟨g, c.oth, c.new, c.snaps, c.files, c.rest, q.2.1, by simp [q, e], by simp [q, e], by simp [q, e], by simp [q, e], by simp [q, e, ← f.2], fun _ _ _ _ u => c.pub _ (by subst u; rfl), e.2.1 ▸ c.gets, e.2.2 ▸ c.shown⟩
end LedgerRules.HushGames
