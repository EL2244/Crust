import WalletProgram.GameFrame
import WalletProgram.PrimitiveChanges
import WalletProgram.QuietPairClauses
/-! When close and feed ring the QUIET alarm, for any program. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {E : Env N} {w v z : World P}
def Host.kq (h : Host P) := (h.key, h.ln.mix, h.ln.cold)
def SnapQ (z : World P) (h : Host P) : Prop := ∃ s ∈ z.snaps, s.kq = h.kq
def Loud (h : Host P) (old : N.I) (tok : Option (Tok P)) (os : List (Out N P.Get P.Req P.Job)) : Prop := h.began = true ∧ (tok.isNone && (!(vis os).isEmpty || P.tip h.st != old)) = true
theorem emit_kq {i co o} : (emit E i co w o).hosts.map (·.kq) = w.hosts.map (·.kq) := by
  unfold emit; split; rfl
  cases o <;> simp only [onSend, onShow, ring_def, World.at]
  case ask => unfold onAsk; dsimp only; split <;> simp only [ring_def, World.at]; exact (map_modify' (by exact fun _ => rfl) ..).trans (map_modify' (by exact fun _ => rfl) ..); exact map_modify' (by exact fun _ => rfl) ..
  case get => exact map_modify' (fun _ => by split <;> rfl) ..
  all_goals exact map_modify' (by exact fun _ => rfl) ..
theorem emits_kq {i co} : ∀ {os} {w : World P}, (foldl (emit E i co) w os).hosts.map (·.kq) = w.hosts.map (·.kq) | [], _ => rfl | _ :: l, _ => (emits_kq (os := l)).trans emit_kq
theorem kq_at {i : Nat} {h} (e : v.hosts.map (·.kq) = w.hosts.map (·.kq)) (a : w.hosts[i]? = some h) : ∃ t, v.hosts[i]? = some t ∧ t.kq = h.kq := by
  have := congrArg (·[i]?) e; simp only [getElem?_map, a, Option.map_some] at this; exact Option.map_eq_some_iff.1 this
theorem SnapQ.emit {i co o h t} (s : SnapQ z h) (a : w.hosts[i]? = some h) (b : (emit E i co w o).hosts[i]? = some t) : SnapQ z t := by
  obtain ⟨_, c, d⟩ := kq_at (emit_kq (E := E) (i := i) (co := co) (o := o)) a; cases b.symm.trans c; unfold SnapQ; rwa [d]
local instance {α β} [BEq α] [BEq β] [ReflBEq α] [ReflBEq β] : ReflBEq (α ⊕ β) := ⟨fun {a} => by cases a <;> (rename_i x; exact (BEq.rfl : (x == x) = true))⟩
theorem q_al {a b c d : Bool} {l} : ((if d = true then [] else [Game.show]) ++ ((if (!(a && b) && c) = true then [] else [Game.quiet]) ++ l)).count .quiet = l.count .quiet ∨ (b = true ∧ a = true) ∨ c = false := by cases a <;> cases b <;> cases c <;> cases d <;> simp
set_option maxHeartbeats 800000 in
theorem close_eq1 {i co h old tok os} : ∃ g al, (let t := P.tip h.st; let u := os.foldl (emit E i co) { w with hosts := w.hosts.set i g, alarm := al }
    close E w i co h old tok os = { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (P.disk h.st).1 } ∧ ((w.chain t).isSome = true → ∀ a ∈ al, a ∈ w.alarm ∨ a = .quiet) ∧ (∀ k ∈ tok, (w.now, co, k) ∈ g.ln.pub) ∧
    g.e = { h.e with got := g.got, gots := g.got.toList.map (t, ·) ++ if h.shown.isSome then h.gots else [] } ∧
    g.got = (((h.gots.lookup t).filter fun _ => h.shown.isSome) <|> if ((w.chain t).bind (·.head?)).any (h.heard.contains <| N.hdr ·) then some w.now else none)) ∧
    (al.count .quiet = w.alarm.count .quiet ∨ Loud h old tok os ∨ (g.ln.mix || g.ln.edit || w.snaps.all fun s => s.ln.mix || s.ln.edit || s.ln.pub != g.ln.pub || s.ln.said == g.ln.said) = false) := by
  refine ⟨_, _, ⟨by unfold close; simp only [ring_def]; rfl, fun c a m => ?_, fun k u => by cases u; exact mem_cons_self, ?_⟩, ?_⟩
  · rw [if_pos (by exact c), nil_append] at m; exact (mem_append.1 m).symm.imp_right fun m => by generalize (_ && _ : Bool) = ok at m; cases ok <;> simp_all
  · generalize (@ite _ _ (_) (some Tok.start) tok) = tk; generalize (_ == old || _) = b
    cases tk <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact ⟨by simp [Host.e, Host.arms, Arm.e, Function.comp_def], rfl⟩
  · exact q_al
theorem close_eq2 {i co h old tok os} (lt : i < w.hosts.length) : ∃ g al, (let t := P.tip h.st; let u := os.foldl (emit E i co) { w with hosts := w.hosts.set i g, alarm := al }
    close E w i co h old tok os = { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (P.disk h.st).1 } ∧ ((w.chain t).isSome = true → ∀ a ∈ al, a ∈ w.alarm ∨ a = .quiet) ∧ (∀ k ∈ tok, (w.now, co, k) ∈ g.ln.pub) ∧
    g.e = { h.e with got := g.got, gots := g.got.toList.map (t, ·) ++ if h.shown.isSome then h.gots else [] } ∧
    g.got = (((h.gots.lookup t).filter fun _ => h.shown.isSome) <|> if ((w.chain t).bind (·.head?)).any (h.heard.contains <| N.hdr ·) then some w.now else none)) ∧
    (al.count .quiet = w.alarm.count .quiet ∨ Loud h old tok os ∨ ¬Twins (close E w i co h old tok os)) ∧ SnapQ (close E w i co h old tok os) g := by
  obtain ⟨g, al, a, b⟩ := close_eq1 (E := E) (w := w) (i := i) (co := co) (h := h) (old := old) (tok := tok) (os := os); refine (fun (sn : SnapQ _ g) => ⟨g, al, a, b.imp_right (.imp_right fun y t => ?a), sn⟩) ?b
  case a =>
    obtain ⟨s, m, e⟩ := sn; simp only [Host.kq, Host.key, Prod.mk.injEq] at e; rw [Bool.or_eq_false_iff, all_eq_false] at y; obtain ⟨y, r, n, u⟩ := y
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at u
    exact ne_of_beq_false u.2 (e.1.2.2.1 ▸ t r (by rw [a.1]; exact mem_append_left _ ((emits_fm ..).snaps n)) s m (by simp [u]) (e.1.2.2.2.1 ▸ y) (e.1.2.1 ▸ u.1.2))
  case b =>
    obtain ⟨t, x, y⟩ := kq_at (emits_kq (E := E) (i := i) (co := co) (os := os) (w := { w with hosts := w.hosts.set i g, alarm := al })) (getElem?_set_self lt)
    exact ⟨t, by rw [a.1]; exact mem_append_right _ (Option.mem_toList.2 x), y⟩
theorem feed_eq2 {i co x h} (a : w.hosts[i]? = some h) : ∃ b, Book E w h x b ∧ feed E i co w x = close E w i co { b with st := (P.step h.st w.now co x).1 } (P.tip h.st) (tokOf x) (P.step h.st w.now co x).2 ∧ b.began = h.began := by
  suffices ∃ b, feed E i co w x = close E w i co { b with st := (P.step b.st w.now co x).1 } (P.tip b.st) (tokOf x) (P.step b.st w.now co x).2 ∧ Book E w h x b ∧ b.began = h.began by
    obtain ⟨b, e, k, y⟩ := this; rw [show b.st = h.st from (congrArg HE.st k.e :)] at e; exact ⟨b, k, e, y⟩
  refine ⟨_, by unfold feed; rw [a]; rfl, ?_⟩; generalize hh : (if h.last + N.gap < w.now then _ else _ : Host P) = h1
  have e1 : h1.e = { h.e with armed := if h.last + N.gap < w.now then [] else h.e.armed, last := w.now } := by subst hh; split <;> rfl
  have fm (i) : (h1.armed.filter (·.id != i)).map (·.e) = h1.e.armed.filter (·.1 != i) := by simp only [Host.e, filter_map]; rfl
  refine ⟨?_, ?_⟩; rotate_left
  · have b1 : h1.began = h.began := by subst hh; split <;> rfl
    split <;> exact b1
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
end LedgerRules.HushGames
