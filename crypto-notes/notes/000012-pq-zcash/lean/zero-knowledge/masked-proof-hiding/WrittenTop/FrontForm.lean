import WrittenTop.TestBits
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {A B α β C : Type}
/-- on coins c, started after s messages, p ends after n messages in all (the s before it included) and returns a with φ n a -/
def At (c : ℕ → Cell) (s : ℕ) (p : PT A Cell α) (φ : ℕ → α → Prop) : Prop := ∀ h o, h.length = s → play (fx c) p h = some o → φ o.1.length o.2
variable {c : ℕ → Cell} {s : ℕ}
theorem At.ret {φ : ℕ → α → Prop} {a} (e : φ s a) : At c s (.ret a : PT A Cell α) φ := fun _ _ l y => by cases y; exact l ▸ e
theorem At.bind {φ} {ψ : ℕ → β → Prop} {p : PT A Cell α} {f} (a : At c s p φ) (t : ∀ n a, φ n a → At c n (f a) ψ) : At c s (p.bind f) ψ := fun h o l e => by
  rw [play_bind, Option.bind_eq_some_iff] at e
  obtain ⟨u, x, y⟩ := e; exact t _ _ (a _ _ l x) _ _ rfl y
theorem At.send {φ : ℕ → α → Prop} {m} {k : PT A Cell α} (a : At c (s + 1) k φ) : At c s (.send m k) φ := fun h o l e => a _ _ (by simp [l]) e
theorem At.chal {φ : ℕ → α → Prop} {π : Cell → Option C} {k : C → PT A Cell α} (a : ∀ v, π (c (s + 1)) = some v → At c (s + 1) (k v) φ) : At c s (chal π k) φ := .send fun h o l e => by
  simp only [play, fx, l] at e; cases y : π (c (s + 1)) <;> rw [y] at e; cases e; exact a _ y _ _ l e
def Rds (π : Cell → Option K) (c : ℕ → Cell) (s N : ℕ) (r : List K) : Prop := r.length = N ∧ ∀ j < N, π (c (s + 2 * j + 2)) = some (r.getD j 0)
theorem rT_at {π : Cell → Option K} {D w ix k N T u} : At c s (rT π D w ix k N T u) fun n r => n = s + 2 * N ∧ Rds π c s N r := by
  suffices ∀ m s rs, At c s (rq π _ m rs) fun n r => n = s + 2 * m ∧ ∃ t, r = rs ++ t ∧ Rds π c s m t from fun h o l y => (this N s [] h o l y).imp_right fun ⟨t, a, b⟩ => a ▸ b
  intro m; induction m with
  | zero => exact fun _ _ => .ret ⟨rfl, [], by simp, rfl, by simp⟩
  | succ m ih =>
    refine fun s rs => .send (.chal fun v e h o l y => ?_)
    obtain ⟨a, t, b, d⟩ := ih _ _ h o l y
    refine ⟨by omega, v :: t, by simpa using b, by simp [d.1], fun j k => ?_⟩
    rcases j with _ | j; exact e
    rw [show s + 2 * (j + 1) + 2 = s + 1 + 1 + 2 * j + 2 by omega]; exact d.2 j (by omega)
theorem Rds.len {π : Cell → Option K} {N r} (h : Rds π c s N r) : r.length = N := h.1
def tl : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => 2 * m + 2 + tl k (m + 1)
variable {sr : Src K Cell}
theorem qtree_at {kt kp F} : ∀ k x s, At c s (qtree sr kt kp F k x) fun n r => n = s + tl k x.length ∧ r.length = x.length + k
  | 0, _, _ => .ret ⟨rfl, rfl⟩
  | k + 1, x, s => rT_at.bind fun n r a => .send (.chal fun _ _ h o l y => by
      have := qtree_at k _ _ h o l y; have b := a.2.len; simp only [List.length_append, List.length_singleton, b, tl] at this ⊢; omega)
theorem qlayers_at {Y : Sys K} {ni fi nJ kl} (l) : ∃ n0, ∀ c W x s, At c s (Y.qlayers sr ni fi nJ W kl l x) fun n _ => n = s + n0 := by
  have f : ∀ c W k l x s, At c s (Y.qfront sr ni fi nJ W k l x) fun n _ => n = s + (2 * (ni + 13) + 2) := fun _ _ _ _ _ _ => rT_at.bind fun _ _ a => .send (.chal fun _ _ => .ret (by omega))
  have q : ∀ c W k l a s, At c s (Y.qslot sr ni fi nJ W k l a) fun n _ => n = s + 2 * Y.ns l := fun _ _ _ _ _ _ => rT_at.bind fun _ _ a => .ret a.1
  induction l with
  | zero => exact ⟨2 * (ni + 13) + 2 + 2 * Y.ns 0, fun _ _ _ _ => by rw [Sys.qlayers]; exact (f _ _ _ _ _ _).bind fun _ _ a => (q _ _ _ _ _ _).bind fun _ _ b => .ret (by omega)⟩
  | succ l ih =>
    obtain ⟨n0, ih⟩ := ih
    exact ⟨2 * (ni + 13) + 2 + 28 + 2 * Y.ns (l + 1) + n0, fun _ _ _ _ => by
      rw [Sys.qlayers]; exact (f _ _ _ _ _ _).bind fun _ _ a => .send (rT_at.bind fun _ _ b => .send ((q _ _ _ _ _ _).bind fun _ _ d => (ih _ _ _ _).bind fun _ _ e => .ret (by omega)))⟩
theorem preS_at {P : Slot K} {a lb la T c0 k0 p0 k1 kt kp} : ∃ n0, ∀ c U s, At c s ((P.preS sr a lb la T c0 k0 p0 k1 kt kp).q U) fun n _ => n = s + n0 :=
  ⟨1 + tl (P.ln + lb) 0 + 2 + 2 * la + tl 4 (0 + (P.ln + lb)), fun _ _ _ => .chal fun _ _ => (qtree_at _ _ _).bind fun _ _ a => .send (rT_at.bind fun _ _ b => .send ((qtree_at _ _ _).bind fun _ _ d => .ret (by
    rw [a.2] at d; simp only [List.length_nil] at a d; omega)))⟩
/-- every run that has not stopped can be completed -/
inductive Evr : PT A Cell α → Prop
  | ret {a} : Evr (.ret a)
  | send {m k} : Evr k → Evr (.send m k)
  | chal {k} (y) : k y ≠ .abort → (∀ y, k y ≠ .abort → Evr (k y)) → Evr (.send [] (.coin k))
theorem Evr.ne {p : PT A Cell α} (e : Evr p) : p ≠ .abort := by cases e <;> simp
theorem Evr.bind {p : PT A Cell α} {f : α → PT A Cell β} (e : Evr p) (t : ∀ a, Evr (f a)) : Evr (p.bind f) := by
  induction e with
  | ret => exact t _
  | send _ ih => exact .send ih
  | chal y a _ ih => exact .chal y (ih y a).ne fun y n => ih y fun e => n (by simp only [e, PT.bind])
theorem Evr.ch {π : Cell → Option C} {k : C → PT A Cell α} (o : ∃ v y, π y = some v) (t : ∀ v, Evr (k v)) : Evr (PT.chal π k) := by
  obtain ⟨v, y, o⟩ := o
  exact .chal y (by simp only [o]; exact (t v).ne) fun y n => by cases e : π y <;> simp only [e] at n ⊢; exacts [(n rfl).elim, t _]
theorem Evr.map {p : PT A Cell α} (g : A → B) (e : Evr p) : Evr (p.map g) := by
  induction e with
  | ret => exact .ret
  | send _ ih => exact .send ih
  | chal y a _ ih => exact .chal y (ih y a).ne fun y n => ih y fun e => n (by simp only [e, PT.map])
theorem Evr.join {enc : List K → Msg} {φ : α → β → Prop} {p : PT K Cell α} (e : Evr p) : ∀ {V}, Fq enc id φ p V → Evr (join enc p V) := by
  induction e with
  | ret => intro V a; cases a; exact .ret
  | send _ ih => intro V a; cases a with | send a => rw [List.map_id] at a; exact .send (ih a)
  | @chal k y n _ ih =>
    intro V a
    cases a with | @send _ _ _ k' a => ?_
    rw [List.map_id] at a; rw [PT.join]
    generalize k' (enc []) = W at a
    cases a with | coin a => ?_
    exact .chal y (ih y n (a y)).ne fun y m => ih y (fun e => m (by simp only [e]; unfold PT.join; rfl)) (a y)
theorem Evr.ext {p : PT K Cell α} (e : Evr p) : ∀ n h c, n < (trace (fx c) p h).length ∨ n ≤ h.length → ∃ c' o, (∀ i ≤ n, c' i = c i) ∧ play (fx c') p h = some o := by
  induction e with
  | ret => exact fun _ _ c _ => ⟨c, _, fun _ _ => rfl, rfl⟩
  | send _ ih => exact fun n h c l => ih n _ c (l.imp_right fun l => by simp; omega)
  | @chal k y a _ ih =>
    intro n h c l
    by_cases b : n ≤ h.length
    · obtain ⟨c', o, u, v⟩ := ih y a (h.length + 1) (h ++ [[]]) (Function.update c (h.length + 1) y) (.inr (by simp))
      exact ⟨c', o, fun i m => (u i (by omega)).trans (Function.update_of_ne (by omega) _ _), by simpa [play, fx, u] using v⟩
    · replace l : n < (trace (fx c) (k (c (h.length + 1))) (h ++ [[]])).length := by simpa [trace, fx] using l.resolve_right b
      obtain ⟨c', o, u, v⟩ := ih (c (h.length + 1)) (fun e => by rw [e] at l; simp [trace] at l; omega) n _ c (.inl l)
      exact ⟨c', o, u, by simpa [play, fx, u (h.length + 1) (by omega)] using v⟩
theorem rT_ev {π : Cell → Option K} (o : Onto π) {D w ix k N T u} : Evr (rT π D w ix k N T u) := by
  suffices ∀ m rs, Evr (rq π _ m rs) from this N []
  intro m; induction m with
  | zero => exact fun _ => .ret
  | succ m ih => exact fun _ => .send (.ch ⟨0, o 0⟩ fun _ => ih _)
variable (o : ∀ g, Onto (sr.ch g))
include o
theorem qtree_ev {kt kp F} : ∀ k x, Evr (qtree sr kt kp F k x)
  | 0, _ => .ret
  | k + 1, _ => (rT_ev (o _)).bind fun _ => .send (.ch ⟨0, o _ 0⟩ fun _ => qtree_ev k _)
theorem qlayers_ev {Y : Sys K} {ni fi nJ W kl} : ∀ l x, Evr (Y.qlayers sr ni fi nJ W kl l x) := by
  have f : ∀ k l x, Evr (Y.qfront sr ni fi nJ W k l x) := fun _ _ _ => (rT_ev (o _)).bind fun _ => .send (.ch ⟨0, o _ 0⟩ fun _ => .ret)
  have q : ∀ k l a, Evr (Y.qslot sr ni fi nJ W k l a) := fun _ _ _ => (rT_ev (o _)).bind fun _ => .ret
  intro l; induction l with
  | zero => intro _; rw [Sys.qlayers]; exact (f ..).bind fun _ => (q ..).bind fun _ => .ret
  | succ l ih => intro _; rw [Sys.qlayers]; exact (f ..).bind fun _ => .send ((rT_ev (o _)).bind fun _ => .send ((q ..).bind fun _ => (ih _).bind fun _ => .ret))
theorem preS_ev {P : Slot K} {a lb la T c0 k0 p0 k1 kt kp} (e : ∃ v y, c0 y = some v) (U) : Evr ((P.preS sr a lb la T c0 k0 p0 k1 kt kp).q U) :=
  .ch e fun _ => (qtree_ev o _ _).bind fun _ => .send ((rT_ev (o _)).bind fun _ => .send ((qtree_ev o _ _).bind fun _ => .ret))
omit o
namespace MkG
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x))
include z h H
theorem front_ev {md} (o : ∀ g, Onto (N.s.ch g)) (o2 : ∃ v y, N.s.chv 0 32 y = some v) (o3 : Onto N.L0.fch) (o4 : ∃ v y, N.L0.pin y = some v) (o5 : ∃ v y, N.s.chv 1 2 y = some v) (o6 : ∃ v y, Z.top y = some v)
    (o7 : ∃ v y, Z.c1 y = some v) (o8 : ∃ v y, Z.cb2 y = some v) (oY : ∀ U, Evr (Y.q U)) : Evr (Z.front N dX pre Y x enc md f p) := by
  refine .ch o4 fun η => .send (Evr.bind (Evr.join (Evr.bind (Evr.join (Evr.map _ (Evr.bind (.ch o6 fun _ => qlayers_ev o _ _) fun _ => (oY _).bind fun _ => .ret)) (q1_al H h.2.rl).map) fun a => Evr.map _ ?_)
    (P0_al H h.2.rl z.k.2.2.2.2.1 _)) fun _ => .send (.send .ret))
  simp only [q2, Slot.qpostG, Slot.qtail, qbatch, PT.bind, chal_bind, PT.bind_assoc, PT.check, if_true]
  exact .send (.ch o7 fun _ => (rT_ev (o _)).bind fun _ => (rT_ev (o _)).bind fun _ => .send (.ch o5 fun _ => (rT_ev (o _)).bind fun _ => .ch ⟨0, o _ 0⟩ fun _ => (rT_ev (o _)).bind fun _ =>
    .send (.ch ⟨0, o _ 0⟩ fun _ => .send (.ch o2 fun _ => (rT_ev o3).bind fun _ => .ch o8 fun _ => .ret))))
include hd
/-- the front has a fixed length, and the weights that the tests read are these functions of the coins at fixed places -/
theorem front_form (lY : ∃ n0, ∀ c U s, At c s (Y.q U) fun n _ => n = s + n0) : ∃ s, 1 < s ∧ ∀ md f p c t η a, play (fx c) (Z.front N dX pre Y x enc md f p) [] = some (t, η, a) →
    t.length = s + 2 * P.n + 2 * P.no + 46 ∧ N.L0.pin (c 1) = some η ∧ Rds (N.s.ch 2) c s P.n a.1.1 ∧ Rds N.L0.fch c (s + 2 * P.n + 2 * P.no + 29) 7 a.2.2 ∧
    ∃ b q nu sg, Rds (N.s.ch 1) c (s + 2 * P.n + 2) P.no b ∧ Rds (N.s.ch 1) c (s + 2 * P.n + 2 * P.no + 3) 11 q ∧ N.s.ch 3 (c (s + 2 * P.n + 2 * P.no + 27)) = some nu ∧
      N.s.chv 0 32 (c (s + 2 * P.n + 2 * P.no + 29)) = some sg ∧ (∀ i, a.2.1.1 i = ∑ j, sg j * a.2.1.2 i ^ 2 ^ (j : ℕ)) ∧ ∀ i, Rc (i / 128) → a.2.1.2 i = nu * Z.w1 b (i / 64) * eqT (N.sp.xg q) (i % 64) := by
  obtain ⟨n1, l1⟩ := qlayers_at (sr := N.s) (Y := N.Y) (ni := Z.ni) (fi := Z.fi) (nJ := N.nJ) (kl := Z.kl) 3
  obtain ⟨n2, l2⟩ := lY
  refine ⟨3 + n1 + n2 + 2 + 2 * P.ln, by omega, fun md f p c t η a e => ?_⟩
  obtain ⟨e, X1, X2, o1, b1, F, r, ln⟩ := front_ex z h hd H e
  have k1 : At c 2 (Z.q1 N dX Y x (N.bits f)) fun n _ => n = 3 + n1 + n2 := At.bind (.chal fun _ _ => l1 _ _ _ _) fun _ _ a => (l2 _ _ _).bind fun _ _ b => .ret (by omega)
  replace k1 := k1 _ _ rfl r.a
  rcases q1_sy h.2 (W := N.bits f) (W' := N.bits f) c [[], []] _ rfl with u | ⟨_, _, _, _, a, -, -, -, ⟨-, so⟩, -⟩
  · cases r.a.symm.trans u.1
  cases congrArg (·.2) (Option.some.inj (r.a.symm.trans a))
  rw [show t.length = ([[], []] ++ X1 ++ X2).length + 2 by simp; omega, and_iff_right e]
  refine (?_ : At c _ _ fun n a => n + 2 = _ ∧ Rds _ _ _ _ a.1.1 ∧ Rds _ _ _ _ a.2.2 ∧ ∃ (b q : List K) (nu : K) (sg : Fin 32 → K), Rds _ _ _ _ b ∧ Rds _ _ _ _ q ∧ _ = some nu ∧ _ = some sg ∧
    (∀ i, a.2.1.1 i = ∑ j, sg j * a.2.1.2 i ^ 2 ^ (j : ℕ)) ∧ ∀ i, Rc (i / 128) → a.2.1.2 i = nu * Z.w1 b (i / 64) * eqT (N.sp.xg q) (i % 64)) _ _ k1 r.c
  simp only [q2, Slot.qpostG, Slot.qtail, qbatch, PT.bind, chal_bind, PT.bind_assoc, PT.check, if_true]
  refine .send (.chal fun _ _ => rT_at.bind fun _ _ a1 => rT_at.bind fun _ _ a2 => .send (.chal fun _ _ => rT_at.bind fun _ b a3 => .chal fun _ _ => rT_at.bind fun _ q a4 =>
    .send (.chal fun nu e1 => .send (.chal fun sg e2 => rT_at.bind fun _ _ a5 => .chal fun _ _ => .ret ⟨by omega, ?_, ?_, b, q, nu, sg, ?_, ?_, ?_, ?_, fun _ => rfl, fun i m => ?_⟩))))
  · convert a2.2 using 1; omega
  · convert a5.2 using 1; omega
  · convert a3.2 using 1; omega
  · convert a4.2 using 1; omega
  · convert e1 using 3; omega
  · convert e2 using 3; omega
  · have pl := z.pl (i / 64) (.inr (.inr (by rwa [Nat.div_div_eq_div_mul])))
    simp [sum_range_succ, so _ _ pl.2, push_nil fun y : ℕ × ℕ => pl.1 y.2 y.1]
end MkG
end TowerProofs
