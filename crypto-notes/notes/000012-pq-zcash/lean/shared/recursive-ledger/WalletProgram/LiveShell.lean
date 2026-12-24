import WalletProgram.ShowState
import WalletProgram.LiveClauses
/-! The shell around the program's step: what a host step keeps of the state that decides whether it shows. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (Net Cfg Shows)
variable {E : Env} {N : Net} {L : Link N E} {g : Cfg N} {h b : Host L g} {n : Nat} {co : E.I} {a : L.Eg → E.A}
def Sh (z : Zs (L.env g)) (n : Nat) (u : N.I) : Prop := z.seen = 1000 * n ∧ z.on n ∧ ∃ k ∈ z.kv, u = L.up k.2.1.tip
structure KpH (n : Nat) (h b : Host L g) : Prop where
  (e : b.e = h.e) (fs : b.fs = h.fs) (hs : b.hs = h.hs) (out : h.out ⊆ b.out) (sh : ∀ u, Shows (P := L.prog) b.out u → Shows (P := L.prog) h.out u ∨ Sh b.s.z n u)
theorem KpH.refl : KpH n h h := ⟨rfl, rfl, rfl, fun _ => id, fun _ => .inl⟩
theorem KpH.trans {d} (x : KpH n h b) (y : KpH n b d) (z : ∀ u, Sh b.s.z n u → Sh d.s.z n u) : KpH n h d :=
  ⟨y.e.trans x.e, y.fs.trans x.fs, y.hs.trans x.hs, x.out.trans y.out, fun u m => (y.sh u m).elim (fun m => (x.sh u m).imp_right (z u)) .inr⟩
theorem KpH.put {l : List (GOut L)} (x : ∀ u a b c d, (HushGames.Out.show u a b c d : GOut L) ∉ l) : KpH n h (h.put l) := ⟨rfl, rfl, rfl, subset_append_left .., fun u ⟨_, _, _, _, m⟩ => (mem_append.1 m).elim (fun m => .inl ⟨_, _, _, _, m⟩) fun m => absurd m (x u _ _ _ _)⟩
theorem shows_up {x y : List (GOut L)} (s : x ⊆ y) {u} : Shows (P := L.prog) x u → Shows (P := L.prog) y u := fun ⟨_, _, _, _, m⟩ => ⟨_, _, _, _, s m⟩
variable (hi : ∀ e b, L.hint e b = e)
include hi
theorem emit_kp {o} (e : h.s.seen = 1000 * n) (x : Calm n h.s.z o) : let b := h.emit (1000 * n) co a o; b.s.z = h.s.z ∧ KpH n h b ∧ ∀ l v p, o = .bal l (some v) p → ∃ u, Shows (P := L.prog) b.out u := by
  unfold Host.emit; dsimp only; split
  case h_7 => cases x
  case h_10 => split; rw [hi]; exact ⟨rfl, .refl, nofun⟩; exact ⟨rfl, .put (by simp), nofun⟩
  case h_11 =>
    split; rotate_left; exact ⟨rfl, .refl, nofun⟩
    refine ⟨?_, ⟨rfl, rfl, rfl, fun _ => id, fun _ => .inl⟩, nofun⟩
    obtain ⟨t, o, x, y, z, -⟩ := step_z (E := L.env g) (c := ⟨1000 * n, 1000 * n, co, a h.e⟩) (Nat.le_of_eq e) (.made ..)
    rw [z, made_mu.1, x, y e, ← e]; rfl
  case h_12 =>
    obtain ⟨x, k, m, rfl⟩ := x; obtain ⟨j, o, rfl⟩ := Option.map_eq_some_iff.1 m; rw [o]
    refine ⟨rfl, ⟨rfl, rfl, rfl, subset_append_left .., fun u ⟨_, _, _, _, y⟩ => (mem_append.1 y).imp (⟨_, _, _, _, ·⟩) fun y => ?_⟩, fun _ _ _ _ => ⟨_, _, _, _, _, mem_append_right _ mem_cons_self⟩⟩
    cases mem_singleton.1 y; exact ⟨e, x, _, m, rfl⟩
  case h_16 => exact ⟨rfl, .refl, fun _ _ _ e => by simp_all⟩
  all_goals exact ⟨rfl, .put (by simp [Option.bind_eq_some_iff]), nofun⟩
theorem emits_kp : ∀ (os : List _) {h : Host L g}, h.s.seen = 1000 * n → (∀ o ∈ os, Calm n h.s.z o) → let b := os.foldl (Host.emit · (1000 * n) co a) h
    b.s.z = h.s.z ∧ KpH n h b ∧ ∀ l v p, .bal l (some v) p ∈ os → ∃ u, Shows (P := L.prog) b.out u
  | [], _, _, _ => ⟨rfl, .refl, nofun⟩
  | o :: os, h, e, x => by
    obtain ⟨p, q, r⟩ := emit_kp hi (co := co) (a := a) e (x o mem_cons_self); obtain ⟨p', q', r'⟩ := emits_kp os ((congrArg Zs.seen p).trans e) (p ▸ fun o m => x o (mem_cons_of_mem _ m))
    exact ⟨p'.trans p, q.trans q' (p' ▸ fun _ => id), fun l v y m => (mem_cons.1 m).elim (fun m => (r l v y m.symm).imp fun _ => shows_up q'.out) (r' l v y)⟩
theorem run_kp (e : h.s.seen ≤ 1000 * n) (i) : let c : Ctx (L.env g) := ⟨1000 * n, 1000 * n, co, a h.e⟩; let b := h.run (1000 * n) co a i
    ∃ (t : State (L.env g)) (o : Nat), t.z = { h.s.z with seen := 1000 * n, ok := o } ∧ (h.s.seen = 1000 * n → o = h.s.ok) ∧
      (∀ z, Mu c z (act c t i) → z.seen = 1000 * n → b.s.z = z ∧ KpH n h b ∧ ∀ l v p, .bal l (some v) p ∈ (act c t i).2 → ∃ u, Shows (P := L.prog) b.out u) ∧
      ∀ l y ids, (act c t i).1.seen = 1000 * n → (act c t i).2 = l ++ [.sync y ids] → (∀ o ∈ l, Calm n (act c t i).1.z o) →
        ∃ d : Host L g, d.s.z = (act c t i).1.z ∧ KpH n h d ∧ b.s.z = d.s.z ∧ KpH n (d.emit (1000 * n) co a (.sync y ids)) b := by
  intro c b; obtain ⟨t, o, x, y, z, l, u, v⟩ := step_z (c := c) e i; have cn : c.now / 1000 = n := Nat.mul_div_cancel_left _ (by omega)
  have tm {z : Zs (L.env g)} : ∀ o ∈ l, Calm n z o := fun o m => let ⟨_, e⟩ := v o m; e ▸ trivial
  refine ⟨t, o, x, y, fun w m s => ?_, fun r y ids p q w => ?_⟩
  · obtain ⟨p, q, r⟩ := emits_kp hi (co := co) (a := a) (step c h.s i).2 (h := { h with s := (step c h.s i).1 }) ((congrArg Zs.seen (z.trans m.1)).trans s)
      (by rw [u, z, m.1]; exact fun o y => (mem_append.1 y).elim (cn ▸ m.2 o) (tm o))
    exact ⟨p.trans (z.trans m.1), ⟨q.e, q.fs, q.hs, q.out, q.sh⟩, fun _ _ _ y => r _ _ _ (u ▸ mem_append_left _ y)⟩
  · have s := (congrArg Zs.seen z).trans p
    obtain ⟨p1, q1, -⟩ := emits_kp hi (co := co) (a := a) r (h := { h with s := (step c h.s i).1 }) s (z ▸ w)
    have j {d : Host L g} : (d.emit (1000 * n) co a (.sync y ids)).s = d.s := by simp only [Host.emit]; split <;> rfl
    obtain ⟨p2, q2, -⟩ := emits_kp hi (co := co) (a := a) l (h := Host.emit _ (1000 * n) co a (.sync y ids)) (j ▸ (congrArg Zs.seen p1).trans s) tm
    have : b = l.foldl (Host.emit · (1000 * n) co a) (Host.emit (r.foldl (Host.emit · (1000 * n) co a) { h with s := (step c h.s i).1 }) (1000 * n) co a (.sync y ids)) := by
      show foldl _ _ (step c h.s i).2 = _; rw [u, q, foldl_append, foldl_append]; rfl
    rw [this]; exact ⟨_, p1.trans z, ⟨q1.e, q1.fs, q1.hs, q1.out, q1.sh⟩, p2.trans (congrArg State.z j), q2⟩
omit hi
def Sz (n : Nat) (z y : Zs E) : Prop := ∃ o s, y = { z with ok := o, seen := s } ∧ s ≤ 1000 * n ∧ (z.seen = 1000 * n → s = 1000 * n ∧ (o = z.ok ∨ o = n))
def Sf (n : Nat) (h b : Host L g) : Prop := Sz n h.s.z b.s.z ∧ KpH n h b
theorem clock_self : clock n n = 0 := by unfold clock; split <;> omega
theorem young_le {S : Sys} {v : View S} {m} (l : m ≤ n) (y : v.young n = true) : v.young m = true := by
  simp only [View.young, any_eq_true, decide_eq_true_eq] at y ⊢; exact y.imp fun _ y => ⟨y.1, by omega⟩
theorem Sz.on {z y : Zs E} (x : Sz n z y) (e : z.seen = 1000 * n) (p : z.on n) : y.seen = 1000 * n ∧ y.on n := by
  obtain ⟨o, s, rfl, -, x⟩ := x; obtain ⟨rfl, rfl | rfl⟩ := x e; exact ⟨rfl, p⟩
  obtain ⟨k, m, p1, -, p2, p3⟩ := p; exact ⟨rfl, k, m, p1, by simp [clock_self], by simpa only [clock_self] using young_le (Nat.zero_le _) p2, p3⟩
theorem Sz.trans {x y z : Zs E} : Sz n x y → Sz n y z → Sz n x z := by
  rintro ⟨o, s, rfl, -, p⟩ ⟨o', s', rfl, q, r⟩; exact ⟨o', s', rfl, q, fun e => have := r (p e).1; ⟨this.1, this.2.elim (fun u => u ▸ (p e).2) .inr⟩⟩
theorem Sf.trans {d} (x : Sf n h b) (y : Sf n b d) : Sf n h d := ⟨x.1.trans y.1, x.2.trans y.2 fun u ⟨p, q, r⟩ => ⟨(y.1.on p q).1, (y.1.on p q).2, by obtain ⟨_, _, e, -⟩ := y.1; rw [e]; exact r⟩⟩
theorem Sf.seen (x : Sf n h b) : b.s.seen ≤ 1000 * n := let ⟨_, _, e, p, _⟩ := x.1; Nat.le_trans (Nat.le_of_eq (congrArg Zs.seen e)) p
theorem Sf.of (e : h.s.seen ≤ 1000 * n) (s : b.s = h.s) (k : KpH n h b) : Sf n h b := ⟨⟨_, _, by rw [s]; rfl, e, fun e => ⟨e, .inl rfl⟩⟩, k⟩
include hi
theorem Sf.run {i} (x : Sf n h b) (l : In.soft i = true) : Sf n h (b.run (1000 * n) co a i) := by
  obtain ⟨t, o, p, q, r, -⟩ := run_kp hi (co := co) (a := a) x.seen i; refine x.trans ?_
  rcases act_mu l with m | m <;> obtain ⟨u, v, -⟩ := r _ m (by rw [p]) <;> refine ⟨⟨_, _, u.trans (by rw [p]), Nat.le_refl _, fun e => ⟨rfl, ?_⟩⟩, v⟩
  exact .inl (q e); exact .inr (Nat.mul_div_cancel_left _ (by omega))
theorem Sf.runs {α} {f : α → In (L.env g)} (l : ∀ y, In.soft (f y) = true) : ∀ (r : List α) {b}, Sf n h b → Sf n h (r.foldl (fun h y => h.run (1000 * n) co a (f y)) b)
  | [], _, x => x | _ :: r, _, x => runs l r (x.run hi (l _))
def LoudS : HushGames.In N (Msg E L.Em) (Gp N × Req E) (Rep E) → Prop | .rep _ _ (some (.card _, _)) | .net _ _ _ (.eng _) | .tick => True | .net _ _ _ .tip | .net _ _ _ (.blocks ..) => E.stream = false | _ => False
omit hi in
theorem LoudS.inv {x} (l : LoudS (L := L) x) : (∃ a b c d, x = .rep a b (some (.card c, d))) ∨ (∃ a b c d, x = .net a b c (.eng d)) ∨ x = .tick ∨ E.stream = false ∧ ((∃ a b c, x = .net a b c .tip) ∨ ∃ a b c d e f, x = .net a b c (.blocks d e f)) := by
  unfold LoudS at l; split at l <;> simp_all
theorem step_sf (e : h.s.seen ≤ 1000 * n) (x) : LoudS x ∨ Sf n h (h.step (1000 * n) co x) := by
  have r : Sf n h h := .of e rfl .refl; have p : Sf n h (h.put [.say 9]) := .of e rfl (.put (by simp [Option.bind_eq_some_iff]))
  unfold Host.step; dsimp only; split
  case h_1 =>
    right; split; rotate_left; exact p
    have : ∀ {d : Host L g} {o : Option (L.env g).Q} {y}, Sf n h d → Sf n h (d.run (1000 * n) co (L.ora · [] [] []) (.user ((o.map fun q => .go .redo q.rid).getD (.pay y)))) := fun {_ o _} x => by cases o <;> exact x.run hi rfl
    split; refine (Sf.run hi ?_ rfl).run hi rfl
    all_goals exact this (Sf.runs hi (fun _ => rfl) _ (.of e rfl ⟨rfl, rfl, rfl, fun _ => id, fun _ => .inl⟩))
  case h_2 => right; cases Option.bind _ _; exact p; exact Sf.run hi (.of e rfl ⟨rfl, rfl, rfl, fun _ => id, fun _ => .inl⟩) rfl
  case h_4 => exact .inr (Sf.runs hi (fun _ => rfl) _ r)
  case h_6 => right; cases h.s.core; exact r; exact r.run hi rfl
  all_goals first | exact .inl trivial | exact .inr r | exact .inr (r.run hi rfl) | (cases st : E.stream; exact .inl st; exact .inr (r.run hi st))
end LedgerRules.ConsentProgram
