import WrittenTop.FrontForm
/-! A run of the front stops only at an answer whose ground bits do not vanish. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {A B α β C : Type} {good : Cell → Prop} {sr : Src K Cell}
/-- p does not stop while the answers are good -/
inductive Tot (good : Cell → Prop) : PT A Cell α → Prop
  | ret {a} : Tot good (.ret a)
  | send {m k} : Tot good k → Tot good (.send m k)
  | chal {k} : (∀ y, good y → Tot good (k y)) → Tot good (.send [] (.coin k))
/-- π reads a challenge from every good answer -/
def Reads (good : Cell → Prop) (π : Cell → Option C) : Prop := ∀ y, good y → ∃ v, π y = some v
theorem Tot.bind {p : PT A Cell α} {f : α → PT A Cell β} (e : Tot good p) (t : ∀ a, Tot good (f a)) : Tot good (p.bind f) := by
  induction e with
  | ret => exact t _
  | send _ ih => exact .send ih
  | chal _ ih => exact .chal ih
theorem Tot.ch {π : Cell → Option C} {k : C → PT A Cell α} (o : Reads good π) (t : ∀ v, Tot good (k v)) : Tot good (PT.chal π k) :=
  .chal fun y g => by obtain ⟨v, e⟩ := o y g; simp only [e]; exact t v
theorem Tot.map {p : PT A Cell α} (g : A → B) (e : Tot good p) : Tot good (p.map g) := by
  induction e with
  | ret => exact .ret
  | send _ ih => exact .send ih
  | chal _ ih => exact .chal ih
theorem Tot.join {enc : List K → Msg} {φ : α → β → Prop} {p : PT K Cell α} (e : Tot good p) : ∀ {V}, Fq enc id φ p V → Tot good (join enc p V) := by
  induction e with
  | ret => intro V a; cases a; exact .ret
  | send _ ih => intro V a; cases a with | send a => rw [List.map_id] at a; exact .send (ih a)
  | @chal k _ ih =>
    intro V a
    cases a with | @send _ _ _ k' a => ?_
    rw [List.map_id] at a; rw [PT.join]
    generalize k' (enc []) = W at a
    cases a with | coin a => ?_
    exact .chal fun y g => ih y g (a y)
theorem Tot.run {p : PT K Cell α} (e : Tot good p) (n c) : ∀ h, (∀ i, h.length < i → i ≤ n → good (c i)) →
    n < (trace (fx c) p h).length ∨ play (fx c) p h ≠ none := by
  induction e with
  | ret => exact fun _ _ => .inr (by simp [play])
  | send _ ih => exact fun h g => ih _ fun i a b => g i (by simp at a; omega) b
  | @chal k _ ih =>
    intro h g
    by_cases b : h.length + 1 ≤ n
    · simpa [trace, play, fx] using ih (c (h.length + 1)) (g _ (by omega) b) (h ++ [[]]) fun i a b => g i (by simp at a; omega) b
    · have := (trace_pre (fx c) (k (fx c (h ++ [[]]))) (h ++ [[]])).length_le
      exact .inl (by simp only [trace]; simp at this; omega)
theorem rT_tot {π : Cell → Option K} (o : Reads good π) {D w ix k N T u} : Tot good (rT π D w ix k N T u) := by
  suffices ∀ m rs, Tot good (rq π _ m rs) from this N []
  intro m; induction m with
  | zero => exact fun _ => .ret
  | succ m ih => exact fun _ => .send (.ch o fun _ => ih _)
variable (o : ∀ g ≤ 3, Reads good (sr.ch g))
include o
theorem qtree_tot {kt kp F} : ∀ k x, Tot good (qtree sr kt kp F k x)
  | 0, _ => .ret
  | k + 1, _ => (rT_tot (o _ (by omega))).bind fun _ => .send (.ch (o _ (by omega)) fun _ => qtree_tot k _)
theorem qlayers_tot {Y : Sys K} {ni fi nJ W kl} : ∀ l x, Tot good (Y.qlayers sr ni fi nJ W kl l x) := by
  have f : ∀ k l x, Tot good (Y.qfront sr ni fi nJ W k l x) := fun _ _ _ => (rT_tot (o _ (by omega))).bind fun _ => .send (.ch (o _ (by omega)) fun _ => .ret)
  have q : ∀ k l a, Tot good (Y.qslot sr ni fi nJ W k l a) := fun _ _ _ => (rT_tot (o _ (by omega))).bind fun _ => .ret
  intro l; induction l with
  | zero => intro _; rw [Sys.qlayers]; exact (f ..).bind fun _ => (q ..).bind fun _ => .ret
  | succ l ih => intro _; rw [Sys.qlayers]; exact (f ..).bind fun _ => .send ((rT_tot (o _ (by omega))).bind fun _ => .send ((q ..).bind fun _ => (ih _).bind fun _ => .ret))
theorem preS_tot {P : Slot K} {a lb la T c0 k0 p0 k1 kt kp} (e : Reads good c0) (U) : Tot good ((P.preS sr a lb la T c0 k0 p0 k1 kt kp).q U) :=
  .ch e fun _ => (qtree_tot o _ _).bind fun _ => .send ((rT_tot (o _ (by omega))).bind fun _ => .send ((qtree_tot o _ _).bind fun _ => .ret))
omit o
namespace MkG
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {f p : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0)
variable {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (H : ∀ g U, AL enc g (Y.q U) (pre x))
/-- the last two answers of the front are not read -/
theorem front_congr {md c c' o} (e : play (fx c) (Z.front N dX pre Y x enc md f p) [] = some o) (a : ∀ i, i + 2 ≤ o.1.length → c i = c' i) :
    play (fx c') (Z.front N dX pre Y x enc md f p) [] = some o := by
  let q : PT K Cell _ := chal N.L0.pin fun η => .send (MkT.pinm N η (MkT.PR N η f p)) ((Z.JJoinU N dX pre Y x enc η f p).bind fun u => .ret (η, u))
  have : Z.front N dX pre Y x enc md f p = q.bind fun u => .send ((m8M N u.1 f p md u.2.1 u.2.2.2.2.1).take (N.L0.np - 2))
      (.send ((m8M N u.1 f p md u.2.1 u.2.2.2.2.1).drop (N.L0.np - 2)) (.ret (u.1, u.2.1))) := by
    simp only [front, q, chal_bind, PT.bind, PT.bind_assoc]
  rw [this, play_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨u, e, e'⟩ := e
  refine ⟨u, play_congr q u (fun g l => a _ ?_) _ e, e'⟩
  have := l.length_le
  cases e'; simp; omega
include z h H
theorem front_tot {md} (o : ∀ g ≤ 3, Reads good (N.s.ch g)) (o2 : Reads good (N.s.chv 0 32)) (o3 : Reads good N.L0.fch) (o4 : Reads good N.L0.pin)
    (o5 : Reads good (N.s.chv 1 2)) (o6 : Reads good Z.top) (o7 : Reads good Z.c1) (o8 : Reads good Z.cb2) (oY : ∀ U, Tot good (Y.q U)) :
    Tot good (Z.front N dX pre Y x enc md f p) := by
  refine .ch o4 fun η => .send (Tot.bind (Tot.join (Tot.bind (Tot.join (Tot.map _ (Tot.bind (.ch o6 fun _ => qlayers_tot o _ _) fun _ => (oY _).bind fun _ => .ret)) (q1_al H h.2.rl).map) fun a => Tot.map _ ?_)
    (P0_al H h.2.rl z.k.2.2.2.2.1 _)) fun _ => .send (.send .ret))
  simp only [q2, Slot.qpostG, Slot.qtail, qbatch, PT.bind, chal_bind, PT.bind_assoc, PT.check, if_true]
  exact .send (.ch o7 fun _ => (rT_tot (o _ (by omega))).bind fun _ => (rT_tot (o _ (by omega))).bind fun _ => .send (.ch o5 fun _ => (rT_tot (o _ (by omega))).bind fun _ =>
    .ch (o _ (by omega)) fun _ => (rT_tot (o _ (by omega))).bind fun _ => .send (.ch (o _ (by omega)) fun _ => .send (.ch o2 fun _ => (rT_tot o3).bind fun _ => .ch o8 fun _ => .ret))))
end MkG
end TowerProofs
