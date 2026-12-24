import Authority.GapGames
import Authority.AuthorityProofs.Fair
/-! Proof of GapGames. Each side of a game is a mode of the device after a swap of coins with the challenge. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator
open TapeTheorems ByteValidator.Core
namespace Gap
variable {α β : Type} {U : ℕ}

/-! ## The device, mode by mode -/
section
variable {D : Device} {hm z tn Y : Str} {L : Luck} {q : Req U} {e : List Str → Q α}
theorem press56 {n} (h : n = 5 ∨ n = 6) : press D n hm z tn Y L q e = press D 6 hm [] [] Y L q e := by
  rcases h with rfl | rfl <;> simp only [press_eq, pre, dat, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, false_or, Nat.lt_irrefl]
theorem fin_val {p} (h : p ∈ List.range 1024) : ((Fin.ofNat 1024 p : Fin 1024) : ℕ) = p := Nat.mod_eq_of_lt (List.mem_range.1 h)
theorem press12 (b : Wd 32) : press D 1 hm z tn Y {L with tk := b} q e =
    press D 2 hm z tn Y {L with sy := (tapeOf b).1, key := (tapeOf b).2.1, salt := (tapeOf b).2.2} q e := by
  have a : ∀ p ∈ List.range 1024, ((tapeOf b).2.2 (.ofNat _ p)).1 = (region b (32 * (p % 4 + 1)) (4096 + p / 4)).drop (32 * (p % 4)) := fun p h => by
    simp only [tapeOf, fin_val h]
  have d : dat D 1 z (lk hm q.k Y) b {L with tk := b} q = dat D 2 z (lk hm q.k Y) L.tk {L with sy := (tapeOf b).1, key := (tapeOf b).2.1, salt := (tapeOf b).2.2} q := by
    simp only [dat, Nat.reduceLT, if_true, if_false, true_or, Nat.lt_irrefl]
    rw [List.map_congr_left fun p h => by rw [← a p h]]
    refine congrArg _ (funext fun c => congrArg _ (List.map_congr_left fun p h => by rw [← a p (List.mem_filter.1 h).1]; rfl))
  simp only [press_eq, pre, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, Nat.lt_irrefl, d]; rfl
theorem frame_pre (t i) (κ : Wd 32) (m) : frame t i (κ ++ m) = κ ++ (frame t i (zero 32 ++ m)).drop 32 := by
  simp only [frame, List.append_assoc, List.length_append, κ.2, zero, List.length_replicate]
  rw [List.drop_left' List.length_replicate]
theorem two_pre (t i) (κ : Wd 32) (m b) : two t i (κ ++ m) b = κ ++ (two t i (zero 32 ++ m) b).drop 32 := by
  simp only [two, List.append_assoc, frame_pre, List.length_append, κ.2, show (zero 32).length = 32 from rfl]
/-- The places that a press opens once its answers are set. -/
def opened (D : Device) (L : Luck) : List ℕ := D.places (rdc 2 (L.ans 2))
theorem press34 (s : Fin 1024 → Wd 32) : press D 3 hm z tn Y {L with salt := fun p => if p.1 ∈ opened D L then L.salt p else s p} q e =
    press D 4 hm z tn Y {L with leaf := fun p => h64 (s p) ((frame 28 0 (zero 32 ++ (D.core z q.k L.sy).1 p)).drop 32)} q e := by
  have a : (List.range 1024).map (fun p => H (frame 28 0 ((if (Fin.ofNat 1024 p).1 ∈ opened D L then L.salt (.ofNat _ p) else s (.ofNat _ p)).1 ++ (D.core z q.k L.sy).1 p))) =
      (List.range 1024).map fun p => if p ∈ D.places (rdc 2 (L.ans 2)) then H (frame 28 0 (L.salt (.ofNat _ p) ++ (D.core z q.k L.sy).1 p)) else
        (h64 (s (.ofNat _ p)) ((frame 28 0 (zero 32 ++ (D.core z q.k L.sy).1 (Fin.ofNat 1024 p))).drop 32)).1 := List.map_congr_left fun p h => by
    simp only [fin_val h, opened, h64, ← frame_pre]; split <;> rfl
  have b : ((List.range 1024).filter (· ∈ D.places (rdc 2 (L.ans 2)))).map (fun p => (if (Fin.ofNat 1024 p).1 ∈ opened D L then L.salt (.ofNat _ p) else s (.ofNat _ p)).1 ++
      (D.core z q.k L.sy).1 p) = ((List.range 1024).filter (· ∈ D.places (rdc 2 (L.ans 2)))).map fun p => (L.salt (.ofNat _ p)).1 ++ (D.core z q.k L.sy).1 p :=
    List.map_congr_left fun p h => by rw [fin_val (List.mem_filter.1 h).1, opened, if_pos (of_decide_eq_true (List.mem_filter.1 h).2)]
  simp only [press_eq, pre, three, dat, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, true_or, false_or, Nat.lt_irrefl, a, b]
theorem chain_shade (s a n) (e : Ans → Q α) : ∀ k i j r c p d, (chainQ a n e k i j r c p d).shade s =
    chainQ a (n.map ({· with shade := s})) (fun y => (e y).shade s) k i j r c p d
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, _, _ => congrArg (Q.ask _ none) (funext fun _ => chain_shade s a n e k ..)
theorem press3 (κ : Wd 32) : press D 3 hm z tn Y {L with key' := κ} q e = ((press D 3 hm z tn Y L q .done).shade
    ((H (c1Of q (rtOf (lk hm q.k Y) (dat D 3 z (lk hm q.k Y) L.tk L q).x) κ)).take 60)).bind e := by
  have d : dat D 3 z (lk hm q.k Y) L.tk {L with key' := κ} q = dat D 3 z (lk hm q.k Y) L.tk L q := rfl
  simp only [press_eq, pre, d, three, callQ, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, Nat.lt_irrefl, Nat.repeat, Q.shade, chain_shade, Q.bind, chain_bind, Option.map]
end

/-! ## What the events read of a run -/
abbrev View (α : Type) := Option α × Log × List (Pt × Mark)
noncomputable def view (t : Q α) (g : Log) (ms : List (Pt × Mark)) (l : List Ans) : View α := let s := l.foldl Ms.raw ⟨t, g, ms⟩; (s.t.out, s.g, s.ms)
theorem view_ask (p n) (k : Ans → Q α) (g ms a l) : view (.ask p n k) g ms (a :: l) = let y := (g p).getD (mix (n.bind (·.put)) a)
    view (k y) (fun x => if x = p then some y else g x) (ms ++ (n.map (p, ·)).toList) l := rfl
/-- Only the result that the first part gives on the tape matters. -/
theorem view_first {f f' : β → Q α} : ∀ (Z : Pg 0 β) l g ms, (∀ z, (Z.play (·.u.elim0) .done).go l g = .done z → f z = f' z) →
    view (Z.play (·.u.elim0) f) g ms l = view (Z.play (·.u.elim0) f') g ms l
  | .out o, l, _, _, h => by rw [Pg.play, Pg.play, h o (by cases l <;> rfl)]
  | .ask .., [], _, _, _ => rfl
  | .ask p k, a :: l, g, _, h => (view_ask ..).trans <| .trans (view_first (k _) l _ _ fun z e => h z (by rwa [Option.bind_none, mix_none] at e)) (by rfl)
  | .press q _, _, _, _, _ => q.u.elim0
variable {W : Warden} (X : World W U) (x : X.Coins)
abbrev Dv (W : Warden) (U : ℕ) := Str → Req U → (List Str → Q (Out W.1)) → Q (Out W.1)
/-- The view at the end of the play on Y and D. -/
noncomputable def last (Y : Fin U → Str) (D : Dv W U) : View (Out W.1) :=
  view (X.all fun z => World.rest x.1 Y z (D z.1)) (fun _ => none) [] (.ofFn x.2.2.2)
theorem sees_thf (Y D) : X.sees x Play.Thf Y D ↔ let v := last X x Y D; Play.ThfS x.1 Y v.1 v.2.1 (v.2.2.map fun z => (z.2.u, z.2.m)) := Play.thf_iff ..
theorem sees_shade (Y D) : X.sees x Play.Shade Y D ↔ let v := last X x Y D; ∃ z ∈ v.2.2, ∃ p, v.2.1 p ≠ none ∧ p.drop 68 = z.2.shade := Play.shade_iff ..
theorem last_hm {Y} {D D' : Dv W U} (h : D (X.hm x) = D' (X.hm x)) : last X x Y D = last X x Y D' :=
  view_first (.ask [] fun _ => X.Z) _ _ _ fun z e => by
    have : X.hm x = z.1 := by rw [World.hm]; erw [e]
    rw [← this, h]
theorem thf_hm {Y} {D D' : Dv W U} (h : ∀ q e, D (X.hm x) q e = D' (X.hm x) q e) : X.sees x Play.Thf Y D ↔ X.sees x Play.Thf Y D' := by
  rw [sees_thf, sees_thf, last_hm X x (funext₂ h)]
theorem shade_hm {Y} {D D' : Dv W U} (h : ∀ q e, D (X.hm x) q e = D' (X.hm x) q e) : X.sees x Play.Shade Y D ↔ X.sees x Play.Shade Y D' := by
  rw [sees_shade, sees_shade, last_hm X x (funext₂ h)]

/-! ## The seven chances -/
theorem pr_coins (n E) : X.pr n E = (Core.U X.Coins).E fun x => ind (X.sees x E (World.Yn n x.2.1) (World.dv n W x.2.1 x.2.2.1)) := by
  rw [X.pr_eq, E_pair]
  exact Law.E_congr _ fun r => Eq.symm ((E_pair _).trans (Law.E_congr _ fun k => E_pair _))
/-- A chance in mode n is the chance of D on coins and a challenge, if a swap s of coins and challenge turns one event into the other. -/
theorem swap {B : Type} [Nonempty B] {i : Fintype (X.Coins × B)} {n E} {D : X.Coins × B → Prop} (s : X.Coins × B → X.Coins × B) (h : Function.Involutive s)
    (k : ∀ z, (s z).1.1 = z.1.1 ∧ (s z).1.2.2.2 = z.1.2.2.2) (e : ∀ z, let x := (s z).1; X.sees z.1 E (World.Yn n x.2.1) (World.dv n W x.2.1 x.2.2.1) ↔ D z) : X.pr n E = @Pr _ i D := by
  have := Fintype.ofInjective (fun b : B => ((Classical.arbitrary _, b) : X.Coins × B)) fun _ _ e => congrArg Prod.snd e
  rw [pr_coins, E_inv h, Pr, mean_pair]
  exact Law.E_congr _ fun x => Law.E_congr _ fun b => congrArg ind (propext (.trans (by simp only [World.sees, k (x, b)]) (e (x, b))))
theorem sees_eq {E Y} {D D' : Dv W U} (h : ∀ h q e, D h q e = D' h q e) : X.sees x E Y D ↔ X.sees x E Y D' := by rw [funext₃ h]
attribute [local irreducible] press World.sees aes xof
theorem thf5 : X.thf 5 = Keyed (fun k (_ : Unit) => aes3 k) (fun _ _ => ()) X.onWords :=
  swap X (fun z => ((z.1.1, fun u => (z.2 u, (z.1.2.1 u).2), z.1.2.2), fun u => (z.1.2.1 u).1)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z =>
    sees_eq X _ fun _ _ _ => by exact press56 (.inl rfl)
theorem thf6 : X.thf 6 = Blank X.onWords :=
  swap X (fun z => ((z.1.1, fun u => ((z.1.2.1 u).1, (z.1.2.1 u).2.1, z.2 u), z.1.2.2), fun u => (z.1.2.1 u).2.2)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z =>
    sees_eq X _ fun _ _ _ => by exact press56 (.inr rfl)
theorem thf1 : X.thf 1 = Keyed (fun k (_ : Unit) => tapeOf k) (fun _ _ => ()) X.onTapes :=
  swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with tk := z.2 q}, z.1.2.2.2), fun q => (z.1.2.2.1 q).tk)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z =>
    sees_eq X _ fun _ _ _ => by exact press12 _
theorem thf2 : X.thf 2 = Blank X.onTapes :=
  swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with sy := (z.2 q).1, key := (z.2 q).2.1, salt := (z.2 q).2.2}, z.1.2.2.2),
    fun q => let L := z.1.2.2.1 q; (L.sy, L.key, L.salt))) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z => .rfl
theorem thf4 : X.thf 4 = Blank X.onLeaves :=
  swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with leaf := fun p => z.2 (q, p)}, z.1.2.2.2),
    fun i => (z.1.2.2.1 i.1).leaf i.2)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z => .rfl
theorem thf3 : X.thf 3 = Keyed h64 X.leafMsg X.onLeaves := by
  let o := fun (x : X.Coins) q (p : Fin 1024) => p.1 ∈ opened (W.dev (X.hm x)) (x.2.2.1 q)
  refine swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with salt := fun p => if o z.1 q p then (z.1.2.2.1 q).salt p else z.2 (q, p)}, z.1.2.2.2),
    fun i => if o z.1 i.1 i.2 then z.2 i else (z.1.2.2.1 i.1).salt i.2)) (fun z => ?_) (fun _ => ⟨rfl, rfl⟩) fun z => ?_
  · refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun q => congrArg (fun s => {z.1.2.2.1 q with salt := s}) (funext fun p => ?_)) rfl))) (funext fun i => ?_)
    · show (if o z.1 q p then if o z.1 q p then _ else _ else if o z.1 q p then _ else _) = _
      split <;> rfl
    · show (if o z.1 i.1 i.2 then if o z.1 i.1 i.2 then _ else _ else if o z.1 i.1 i.2 then _ else _) = _
      split <;> rfl
  · exact thf_hm X _ fun q _ => by exact press34 fun p => z.2 (q, p)
theorem shade3 : X.pr 3 Play.Shade = Keyed h60 X.shadeMsg X.onShades := by
  refine swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with key' := z.2 q}, z.1.2.2.2), fun q => (z.1.2.2.1 q).key')) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z => ?_
  refine shade_hm X _ fun q e => (press3 (z.2 q)).trans ?_
  rw [c1Of, two_pre]; rfl

/-! ## Few reads: a press takes 15 calls, and an unfinished run is no theft -/
section
variable {ι R : Type}
theorem Reads.mono {n m} {E : (ι → R) → Prop} (h : Reads n E) : n ≤ m → Reads m E := by
  induction h generalizing m with
  | stop => exact fun _ => .stop ..
  | read i E _ ih => exact fun l => by obtain _ | m := m; exacts [by omega, .read i E fun a => ih a (by omega)]
/-- Every path of the tree has d calls at least. -/
def Deep : ℕ → Q α → Prop
  | 0, _ => True
  | _ + 1, .done _ => False
  | d + 1, .ask _ _ k => ∀ a, Deep d (k a)
theorem chain_deep {d a n} {e : Ans → Q α} (h : ∀ y, Deep d (e y)) : ∀ k i j r c p s, Deep (d + k + 1) (chainQ a n e k i j r c p s)
  | 0, _, _, _, _, _, _ => h
  | k + 1, _, _, _, _, _, _ => fun _ => chain_deep h k ..
theorem call_deep {d a ro s n} {e : Ans → Q α} (k) (l : (s.length - 1) / 80 = k) (h : ∀ y, Deep d (e y)) : Deep (d + k + 1) (callQ a ro s n e) := l ▸ chain_deep h ..
theorem press_deep {D n hm z tn Y L} {q : Req U} (h : n ≠ 0) : Deep 15 (press D n hm z tn Y L q .done) := by
  have a := q.ty.2; have b := q.m.2
  rw [press_eq, pre, if_neg h]
  exact fun _ _ _ _ => call_deep (d := 8) 2 (by simp [inq, a, b, zero, H_count, le_count]) fun _ => call_deep (d := 4) 3 (by simp [inq, a, b, zero, nxOf, CallFormat.lnk_len, H_count, le_count]) fun _ =>
    call_deep (d := 0) 3 (by simp [inq, a, b, zero, nxOf, CallFormat.lnk_len, H_count, le_count]) fun _ => trivial
theorem deep_none {f : β → Q α} : ∀ {d} {s : Q β} {l g ms}, Deep d s → l.length < d → (view (s.bind f) g ms l).1 = none
  | _ + 1, .ask .., [], _, _, _, _ => rfl
  | _ + 1, .ask .., _ :: _, _, _, h, l => by rw [Q.bind, view_ask]; exact deep_none (h _) (Nat.lt_of_succ_lt_succ l)
variable {E : View α → Prop}
def Rd (E : View α → Prop) (F : (ι → R) → Q α) : Prop := ∀ l g ms, Reads (l.length / 15) fun y => E (view (F y) g ms l)
theorem Rd.bind {f : β → (ι → R) → Q α} (h : ∀ b, Rd E (f b)) : ∀ {d} {s : Q β} l g ms, Deep d s → Reads ((l.length - d) / 15) fun y => E (view (s.bind (f · y)) g ms l)
  | 0, .done b, l, g, ms, _ => h b l g ms
  | _, .ask .., [], g, ms, _ => .stop _ (E (none, g, ms))
  | 0, .ask _ _ k, _ :: l, _, _, _ => by
    simp only [Q.bind, view_ask]; exact Reads.mono (Rd.bind h (d := 0) (s := k _) l _ _ trivial) (by simp; omega)
  | d + 1, .ask _ _ k, _ :: l, _, _, u => by
    simp only [Q.bind, view_ask]; exact Reads.mono (Rd.bind h (s := k _) l _ _ (u _)) (by simp)
theorem Rd.play (hE : ∀ v, v.1 = none → ¬ E v) {P : (Req U → R) → Req U → (List Str → Q α) → Q α} {t : Req U → R → Q (List Str)}
    (p : ∀ y q e, P y q e = (t q (y q)).bind e) (d : ∀ q a, Deep 15 (t q a)) {e : β → (Req U → R) → Q α} (h : ∀ b, Rd E (e b)) :
    ∀ B : Pg U β, Rd E fun y => B.play (P y) (e · y)
  | .out o => h o
  | .ask x k => fun l g ms => Rd.bind (d := 0) (s := .ask x none .done) (fun a => play hE p d h (k a)) l g ms trivial
  | .press q k => fun l g ms => by
    simp only [Pg.play, p]
    rcases lt_or_ge l.length 15 with u | u
    · rw [funext fun y => eq_false (hE _ (deep_none (d _ _) u))]; exact .stop ..
    · rw [show l.length / 15 = (l.length - 15) / 15 + 1 by omega]
      exact .read q (fun a y => E (view ((t q a).bind fun b => (k b).play (P y) (e · y)) g ms l)) fun a => Rd.bind (fun b => play hE p d h (k b)) l g ms (d q a)
theorem thf_reads {n} (h : n ≠ 0) (f : Req U → R → Luck) : Reads (X.T / 15) fun y => X.sees x Play.Thf (X.words x) fun h q => X.dev x n h q (f q (y q)) := by
  simp only [sees_thf, last, World.all_eq]
  have u := fun hm (β : Type) e => Rd.play (α := Out W.1) (β := β) (R := R) (E := fun v => Play.ThfS x.1 (X.words x) v.1 v.2.1 (v.2.2.map fun z => (z.2.u, z.2.m)))
    (hE := fun v e ⟨_, _, ⟨a, _⟩, _⟩ => nomatch e.symm.trans a) (P := fun y q => X.dev x n hm q (f q (y q))) (t := fun q a => X.dev x n hm q (f q a) .done)
    (p := fun _ _ e => (press_bind e _ _ _ _ _ _ _ _ .done).symm) (d := fun _ _ => press_deep h) (e := e)
  simpa only [List.length_ofFn, Nat.sub_zero, World.rest] using Rd.bind (d := 0) (s := X.first)
    (fun z => u z.1 _ _ (fun y => u z.1 _ (fun o _ => .done ⟨y.1, y.2.1, o.1, o.2⟩) (fun o _ _ _ => Reads.stop ..) (y.2.2 x.1)) (z.2 (X.words x))) (.ofFn x.2.2.2) (fun _ => none) [] trivial

/-! ## Shade is a guess: the run does not depend on the digests -/
/-- A family of trees that differ only in the digests of their marks. -/
inductive Fam : ((ι → Wd 60) → Q α) → Prop
  | done (o) : Fam fun _ => .done o
  | ask (p) (k : Ans → (ι → Wd 60) → Q α) : (∀ a, Fam (k a)) → Fam fun y => .ask p none (k · y)
  | mark (p) (n : Mark) (i) (k : Ans → (ι → Wd 60) → Q α) : (∀ a, Fam (k a)) → Fam fun y => .ask p (some {n with shade := (y i).1}) (k · y)
theorem Fam.shade {f : β → (ι → Wd 60) → Q α} (h : ∀ b, Fam (f b)) (i) : ∀ s : Q β, Fam fun y => (s.shade (y i)).bind (f · y)
  | .done b => h b
  | .ask p none k => .ask p _ fun a => shade h i (k a)
  | .ask p (some n) k => .mark p n i _ fun a => shade h i (k a)
theorem Fam.play {P : (ι → Wd 60) → Req U → (List Str → Q α) → Q α} (p : ∀ q (f : List Str → (ι → Wd 60) → Q α), (∀ b, Fam (f b)) → Fam fun y => P y q (f · y))
    {e : β → (ι → Wd 60) → Q α} (h : ∀ b, Fam (e b)) : ∀ B : Pg U β, Fam fun y => B.play (P y) (e · y)
  | .out o => h o
  | .ask x k => .ask x _ fun a => play p h (k a)
  | .press q k => p q _ fun b => play p h (k b)
theorem Fam.run : ∀ (l : List Ans) {F : (ι → Wd 60) → Q α}, Fam F → ∀ g, ∃ (A : List ι) (B : List Pt), A.length ≤ l.length ∧ B.length ≤ l.length ∧ ∀ y ms,
    (∀ p, (view (F y) g ms l).2.1 p ≠ none ↔ g p ≠ none ∨ p ∈ B) ∧ (view (F y) g ms l).2.2.map (·.2.shade) = ms.map (·.2.shade) ++ A.map fun i => (y i).1
  | [], _, _, _ => ⟨[], [], le_rfl, le_rfl, fun _ _ => by simp [view]⟩
  | a :: l, _, h, g => by
    have k : ∀ (p x : Pt) v (B : List Pt), (if x = p then some v else g x) ≠ none ∨ x ∈ B ↔ g x ≠ none ∨ x ∈ p :: B := fun p x v B => by by_cases e : x = p <;> simp [e]
    cases h with
    | done o =>
      obtain ⟨A, B, s, t, u⟩ := run l (.done o) fun x => if x = [] then some ((g []).getD (mix none a)) else g x
      exact ⟨A, [] :: B, by simp; omega, by simpa, fun y ms => ⟨fun p => ((u y (ms ++ [])).1 p).trans (k ..), (u y (ms ++ [])).2.trans (by simp)⟩⟩
    | ask p f h =>
      obtain ⟨A, B, s, t, u⟩ := run l (h ((g p).getD (mix none a))) fun x => if x = p then some ((g p).getD (mix none a)) else g x
      exact ⟨A, p :: B, by simp; omega, by simpa, fun y ms => ⟨fun p => ((u y (ms ++ [])).1 p).trans (k ..), (u y (ms ++ [])).2.trans (by simp)⟩⟩
    | mark p n i f h =>
      obtain ⟨A, B, s, t, u⟩ := run l (h ((g p).getD (mix n.put a))) fun x => if x = p then some ((g p).getD (mix n.put a)) else g x
      exact ⟨i :: A, p :: B, by simpa, by simpa, fun y ms => have u := u y (ms ++ [(p, ({n with shade := (y i).1} : Mark))])
        ⟨fun x => (u.1 x).trans (k ..), u.2.trans (by simp)⟩⟩
theorem shade_guess : Guesses X.T (X.onShades x) := by
  have u := fun hm q (f : List Str → (Req U → Wd 60) → Q (Out W.1)) h => Fam.shade (f := f) h q (X.dev x 3 hm q (x.2.2.1 q) .done)
  obtain ⟨A, B, a, b, h⟩ := (Fam.play (P := fun _ q => q.u.elim0) (fun q => q.u.elim0) (fun z : World.One W U => Fam.play (u z.1) (fun y => Fam.play (u z.1)
    (fun o => .done ⟨y.1, y.2.1, o.1, o.2⟩) (y.2.2 x.1)) (z.2 (X.words x))) (.ask [] fun _ => X.Z)).run (.ofFn x.2.2.2) fun _ => none
  refine ⟨A, B.map (·.drop 68), by simpa using a, by simpa using b, fun y => (sees_shade ..).trans ?_⟩
  obtain ⟨s, t⟩ := h y []
  rw [List.map_nil, List.nil_append] at t
  generalize e : view _ _ _ _ = v at s t
  generalize e' : last X x _ _ = v'
  obtain rfl : v = v' := e.symm.trans e'
  refine show (∃ z ∈ v.2.2, ∃ p, v.2.1 p ≠ none ∧ p.drop 68 = z.2.shade) ↔ _ from ⟨fun ⟨z, m, p, c, d⟩ => ?_, fun ⟨i, m, c⟩ => ?_⟩
  · obtain ⟨i, j, e⟩ := List.mem_map.1 (t ▸ List.mem_map_of_mem m : z.2.shade ∈ A.map fun i => (y i).1)
    exact ⟨i, j, List.mem_map.2 ⟨p, by simpa using (s p).1 c, d.trans e.symm⟩⟩
  · obtain ⟨z, j, e⟩ := List.mem_map.1 (t ▸ List.mem_map_of_mem m : (y i).1 ∈ v.2.2.map (·.2.shade))
    obtain ⟨p, a, b⟩ := List.mem_map.1 c
    exact ⟨z, j, p, (s p).2 (.inr a), b.trans e.symm⟩
theorem guess_le [Fintype ι] {m n} {E : (ι → Wd m) → Prop} (h : Guesses n E) : (Core.U (ι → Wd m)).P E ≤ n ^ 2 / 256 ^ m := by
  obtain ⟨A, B, a, b, h⟩ := h
  have one : ∀ i s, (Core.U (ι → Wd m)).P (fun y => (y i).1 = s) ≤ 1 / 256 ^ m := fun i s => by
    rw [Law.P, E_inv (s := fun z : (ι → Wd m) × Wd m => (Function.update z.1 i z.2, z.1 i)) fun z => by simp]
    refine Law.E_le _ fun y => ?_
    simp only [Function.update_self]
    by_cases e : s.length = m
    · exact (Law.P_mono _ (B := (· = (⟨s, e⟩ : Wd m))) fun w u => Subtype.ext u).trans ((Law.P_uniform_eq _).trans_le (by rw [wd_card]; simp))
    · exact Law.E_le _ fun w => (ind_neg fun u : w.1 = s => e (u ▸ w.2)).trans_le (by positivity)
  refine (Law.P_mono _ (B := fun y => ∃ z ∈ A.toFinset ×ˢ B.toFinset, (y z.1).1 = z.2) fun y e => ?_).trans ((Law.P_exists ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun z _ => one z.1 z.2).trans ?_))
  · obtain ⟨i, u, v⟩ := (h y).1 e; exact ⟨(i, _), by simpa using ⟨u, v⟩, rfl⟩
  · rw [nsmul_eq_mul, mul_one_div, Finset.card_product, sq]
    gcongr
    exact_mod_cast Nat.mul_le_mul ((List.toFinset_card_le _).trans a) ((List.toFinset_card_le _).trans b)
end
theorem blank_le : Blank X.onShades ≤ X.T ^ 2 / 2 ^ 480 := by
  rw [Blank, Pr, mean_pair]
  exact Law.E_le _ fun x => (guess_le (shade_guess X x)).trans_eq (by rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul])
end Gap
open Gap in
theorem gap_games (W : Warden) : GapGames W := fun U X => by
  have e : X.gaps = Prg tapeOf X.onTapes + 2 * Keyed h60 X.shadeMsg X.onShades + Prf h64 X.leafMsg X.onLeaves + Prg aes3 X.onWords := by
    rw [World.gaps, thf1, thf2, shade3, thf3, thf4, thf5, thf6]; rfl
  refine ⟨⟨thf1 X, thf2 X, shade3 X, thf3 X, thf4 X, thf5 X, thf6 X⟩, e, ?_, fun x => ⟨?_, ?_, shade_guess X x⟩⟩
  · have k : ∀ {a b p t x y z : ℝ}, a - b ≤ p → b ≤ t → x + 2 * a + y + z ≤ x + 2 * (p + t) + y + z := fun _ _ => by linarith
    exact e.trans_le (k (le_abs_self _) (blank_le X))
  · exact thf_reads X x two_ne_zero fun q (t : Fields) => {x.2.2.1 q with sy := t.1, key := t.2.1, salt := t.2.2}
  · exact thf_reads X x four_ne_zero fun q y => {x.2.2.1 q with leaf := y}
end ByteValidator
#print axioms ByteValidator.gap_games
