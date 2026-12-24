import TowerZeroKnowledge.HonestRounds
import TowerProofs.MaskedTopClients
/-! Provers with tagged words (some k = padded by pad k, none = clear), run beside a masked verifier; the three kinds of rounds. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell A B α β γ δ C : Type}
namespace PT
def map (g : A → B) : PT A Cell α → PT B Cell α
  | ret a => ret a
  | abort => abort
  | send m k => send (m.map g) (k.map g)
  | coin k => coin fun y => (k y).map g
theorem map_bind (g : A → B) (p : PT A Cell α) (f : α → PT A Cell β) : (p.bind f).map g = (p.map g).bind fun a => (f a).map g := by induction p <;> simp_all [bind, map]
theorem play_map (cs) (g : A → B) (p : PT A Cell α) : ∀ h (h' : List (List B)), h'.length = h.length →
    play (fx cs) (p.map g) h' = (play (fx cs) p h).map fun o => (h' ++ (o.1.drop h.length).map (·.map g), o.2) := by
  induction p with
  | ret a => intro h h' _; simp [map, play]
  | abort => intro _ _ _; rfl
  | send m k ih =>
    intro h h' l; rw [map, play, play, ih (h ++ [m]) _ (by simp [l])]
    refine Option.map_congr fun o e => ?_
    obtain ⟨u, y⟩ := play_pre _ k _ _ e; simp [← y]
  | coin k ih => intro h h' l; simp only [map, play, fx, l]; exact ih _ _ _ l
/-- the prover runs the verifier on its own words to learn the public state -/
def join (enc : List K → Msg) : PT K Cell α → IP Msg Cell β → PT K Cell (α × β)
  | ret a, .ret b => ret (a, b)
  | send m k, .send _ k' => send m (join enc k (k' (enc m)))
  | coin k, .coin _ k' => coin fun y => join enc (k y) (k' y)
  | _, _ => abort
inductive Fq (enc : List K → Msg) (g : A → K) (φ : β → α → Prop) : PT A Cell β → IP Msg Cell α → Prop
  | ret {b a} : φ b a → Fq enc g φ (ret b) (.ret a)
  | abort {V} : Fq enc g φ abort V
  | send {m k n k'} : Fq enc g φ k (k' (enc (m.map g))) → Fq enc g φ (send m k) (.send n k')
  | coin {k n k'} : (∀ y, Fq enc g φ (k y) (k' y)) → Fq enc g φ (coin k) (.coin n k')
variable {enc : List K → Msg} {g : A → K}
theorem Fq.bind {φ : β → α → Prop} {ψ : γ → δ → Prop} {p : PT A Cell β} {V f k} (s : Fq enc g φ p V) (t : ∀ b a, φ b a → Fq enc g ψ (f b) (k a)) : Fq enc g ψ (p.bind f) (V.bind k) := by
  induction s with
  | ret h => exact t _ _ h
  | abort => exact .abort
  | send _ ih => exact .send ih
  | coin _ ih => exact .coin ih
theorem Fq.mono {φ : β → α → Prop} {ψ : β → γ → Prop} {p : PT A Cell β} {V} {f : α → γ} (s : Fq enc g φ p V) (t : ∀ b a, φ b a → ψ b (f a)) : Fq enc g ψ p (V.bind fun a => .ret (f a)) := by
  induction s with
  | ret h => exact .ret (t _ _ h)
  | abort => exact .abort
  | send _ ih => exact .send ih
  | coin _ ih => exact .coin ih
theorem Fq.chal {φ : β → α → Prop} {π : Cell → Option C} {k : C → PT A Cell β} {k'} (s : ∀ c, Fq enc g φ (k c) (k' c)) : Fq enc g φ (chal π k) (IP.chal π k') :=
  .send (.coin fun y => by cases π y; exacts [.abort, s _])
theorem Fq.test {φ : β → α → Prop} {c} {p : PT A Cell β} {V} (s : c → Fq enc g φ p V) : Fq enc g φ (check c p) V := by
  unfold check; split_ifs with x; exacts [s x, .abort]
theorem Fq.map {φ : β → α → Prop} {p : PT A Cell β} {V} (s : Fq enc g φ p V) : Fq enc id φ (p.map g) V := by
  induction s with
  | ret h => exact .ret h
  | abort => exact .abort
  | send _ ih => exact .send (by rwa [List.map_id])
  | coin _ ih => exact .coin ih
theorem Fq.join {φ : β → α → Prop} {p : PT K Cell β} {V} (s : Fq enc id φ p V) : Fq enc id (fun b a => b.2 = a ∧ φ b.1 a) (join enc p V) V ∧
    ∀ S h, (play S (join enc p V) h).map (fun o => (o.1, o.2.1)) = play S p h ∧ ∀ o, play S (join enc p V) h = some o → φ o.2.1 o.2.2 := by
  induction s with
  | ret h => exact ⟨.ret ⟨rfl, h⟩, fun _ _ => ⟨rfl, fun _ e => by cases e; exact h⟩⟩
  | @abort V => cases V <;> exact ⟨.abort, fun _ _ => ⟨rfl, fun _ e => by cases e⟩⟩
  | send _ ih => rw [List.map_id] at ih; exact ⟨.send (by rw [List.map_id]; exact ih.1), fun S h => ih.2 S _⟩
  | coin _ ih => exact ⟨.coin fun y => (ih y).1, fun S h => (ih _).2 S h⟩
theorem join_det (S) (V : IP Msg Cell β) : ∀ (p : PT K Cell α) (q : PT K Cell γ) h o u, play S (join enc p V) h = some o → play S (join enc q V) h = some u → o.1 = u.1 → o.2.2 = u.2.2 := by
  induction V with
  | ret b => intro p q h o u a c _; cases p <;> cases q <;> cases a <;> cases c; rfl
  | rej => intro p q h o u a; cases p <;> cases a
  | send n k ih =>
    intro p q h o u a c e
    obtain _ | _ | ⟨m, p⟩ | _ := p <;> try (cases a; done)
    obtain _ | _ | ⟨m', q⟩ | _ := q <;> try (cases c; done)
    simp only [join, play] at a c
    obtain ⟨x, y⟩ := play_pre _ _ _ _ a; obtain ⟨x', y'⟩ := play_pre _ _ _ _ c
    obtain rfl : m = m' := by have := y.trans (e.trans y'.symm); simp at this; exact this.1
    exact ih _ _ _ _ _ _ a c e
  | coin n k ih => intro p q h o u a c e; cases p <;> cases q <;> first | exact ih _ _ _ _ _ _ a c e | cases a | cases c
end PT
variable [Field K] [Fintype K] [CharP K 2] {enc : List K → Msg} {dK : Msg → ℕ → K} (hd : ∀ m, dK (enc m) = (m.getD · 0)) {n : ℕ} {sw : ℕ → ℕ} {d : ℕ → K}
abbrev Tg (K : Type) := Option ℕ × K
def ap (e : ℕ → K) (x : Tg K) : K := x.2 + x.1.elim 0 e
def pdw (k w : ℕ) (t : ℕ → K) : List (Tg K) := (List.range w).map fun i => (some (k + i), t i)
def clw (w : ℕ) (t : ℕ → K) : List (Tg K) := (List.range w).map fun i => (none, t i)
variable (n sw d) in
def pa (j : ℕ) : K := trunc (2 ^ n) d (sw j)
/-- residuals vanish at the pads d -/
def ZR (d : ℕ → K) (φ : β → α → Prop) (b : β) (a : α × List (AV K n)) : Prop := φ b a.1 ∧ ∀ r ∈ a.2, r.1 d = 0
abbrev FR (enc : List K → Msg) (sw : ℕ → ℕ) (d : ℕ → K) (φ : β → α → Prop) (q : PT (Tg K) Cell β) (V : IP Msg Cell (α × List (AV K n))) : Prop :=
  Fq enc (ap (pa n sw d)) (ZR d φ) q V
theorem FR.resid {φ : β → α → Prop} {q : PT (Tg K) Cell β} {V} {r : AV K n} (e : r.1 d = 0) (s : FR enc sw d φ q V) : FR enc sw d φ q (resid r V) :=
  Fq.mono s fun _ _ z => ⟨z.1, fun _ m => (List.mem_cons.mp m).elim (· ▸ e) (z.2 _)⟩
theorem FR.bind {φ : β → α → Prop} {ψ : γ → δ → Prop} {q : PT (Tg K) Cell β} {V : IP Msg Cell (α × List (AV K n))} {f k} (s : FR enc sw d φ q V) (t : ∀ b a, φ b a → FR enc sw d ψ (f b) (k a)) :
    FR enc sw d ψ (q.bind f) (bindR V k) := Fq.bind s fun b a z => Fq.mono (t b a.1 z.1) fun _ _ y => ⟨y.1, fun _ m => (List.mem_append.mp m).elim (z.2 _) (y.2 _)⟩
theorem FR.ret {φ : β → α → Prop} {b a} (h : φ b a) : FR (Cell := Cell) (n := n) enc sw d φ (.ret b) (.ret (a, [])) := Fq.ret ⟨h, fun _ m => by cases m⟩
include hd in
theorem TaggedProvers.sendP {φ : β → α → Prop} {k w t u l} {q : PT (Tg K) Cell β} {k'} (s : ∀ M, (∀ i < w, pm n sw k (dK M) d i = t i) → Fq enc (ap (pa n sw d)) φ q (k' M)) :
    Fq enc (ap (pa n sw d)) φ (.send (pdw k w t ++ u) q) (.send l k') :=
  .send (s _ fun i l => by simp [hd, pm, pdw, ap, pa, List.getD, List.getElem?_append_left, l, add_assoc, CharTwo.add_self_eq_zero])
def rq (π : Cell → Option K) (msg : List K → List A) : ℕ → List K → PT A Cell (List K)
  | 0, rs => .ret rs
  | m + 1, rs => .send (msg rs) (chal π fun r => rq π msg m (rs ++ [r]))
theorem rq_fq {σ : Type} {π : Cell → Option K} {msg : List K → List A} {g l} {st : List K → σ → Msg → K → σ} (I : ℕ → List K → σ → Prop)
    (h : ∀ m rs s r, I (m + 1) rs s → I m (rs ++ [r]) (st rs s (enc ((msg rs).map g)) r)) : ∀ m rs s, I m rs s → Fq enc g (fun a b => b.1 = a ∧ I 0 a b.2) (rq π msg m rs) (IP.rounds π l st m rs s)
  | 0, _, _, i => .ret ⟨rfl, i⟩
  | m + 1, _, _, i => .send (.chal fun r => rq_fq I h m _ _ (h _ _ _ r i))
/-- N rounds on the true values T; w words, the coefficients ix of the round polynomial, then clear words -/
noncomputable def rT (π : Cell → Option K) (D w : ℕ) (ix : ℕ → ℕ) (k N : ℕ) (T : ℕ → List K → K) (u : List K → List (Tg K)) : PT (Tg K) Cell (List K) :=
  rq π (fun rs => pdw (k + w * rs.length) w (fun i => cof D (fun x => T (N - 1 - rs.length) (rs ++ [x])) (ix i)) ++ u rs) N []
include hd
theorem rT_fq {σ : Type} {π : Cell → Option K} {D w ix k N T u l} {st : List K → σ → Msg → K → σ} (val : σ → K)
    (hs : ∀ m rs s M r, m + 1 + rs.length = N → val s = T (m + 1) rs → (∀ i < w, pm n sw (k + w * rs.length) (dK M) d i = cof D (fun x => T m (rs ++ [x])) (ix i)) → val (st rs s M r) = T m (rs ++ [r]))
    {s} (e : val s = T N []) : Fq enc (ap (pa n sw d)) (fun a b => b.1 = a ∧ 0 + a.length = N ∧ val b.2 = T 0 a) (rT π D w ix k N T u) (IP.rounds π l st N [] s) :=
  rq_fq (fun m rs s => m + rs.length = N ∧ val s = T m rs) (fun m rs s r i => ⟨by simp; omega, hs _ _ _ _ _ i.1 i.2 fun j l => by
    rw [show N - 1 - rs.length = m by omega]; simp [hd, pm, pdw, ap, pa, List.getD, List.getElem?_append_left, l, add_assoc, CharTwo.add_self_eq_zero]⟩) _ _ _ ⟨rfl, e⟩
omit hd in
theorem eqv_succ {ι : Type} {c : List K} (Q : (ι → K) → K) (t : ι → ℕ → K) {m rs} (l : rs.length < c.length) :
    eqv c Q t (m + 1) rs = (1 - c.getD rs.length 0) * eqv c Q t m (rs ++ [0]) + c.getD rs.length 0 * eqv c Q t m (rs ++ [1]) := by
  simp only [eqv, folds_snoc, List.length_append, List.length_singleton]
  rw [Lv.drop_cons l, sum_pow]
  simp only [mul_sum, ← sum_add_distrib, fold_zero, fold_one]
  refine sum_congr rfl fun j _ => ?_
  have a : (2 * j + 1) / 2 = j := by omega
  simp [eqT, a]; ring
variable {s : Src K Cell}
theorem eq_fq {ι : Type} {Q : (ι → K) → K} (hQ : ∀ f : ι → K → K, (∀ m, Deg 1 (f m)) → Deg 2 fun x => Q fun m => f m x) (t k) {x : List K} {N} (l : x.length = N) {v : AV K n} (e : v.1 d = eqv x Q t N []) :
    Fq enc (ap (pa n sw d)) (fun a b => b.1 = a ∧ 0 + a.length = N ∧ b.2.1 d = eqv x Q t 0 a) (rT (s.ch 1) 2 2 (· + 1) k N (eqv x Q t) fun _ => [])
      (IP.rounds (s.ch 1) 4 (fun rs v m r => let M := M sw (k + 2 * rs.length) (dK m); v + x.getD rs.length 0 • (M 0 + M 1) + r • (M 0 + r • M 1)) N [] v) :=
  rT_fq hd (fun v : AV K n => v.1 d) (fun m rs v M r a b c => by
    have := cof_eq (D := 2) (f := fun y => eqv x Q t m (rs ++ [y])) (by simp only [eqv, folds_snoc, List.length_append, List.length_singleton]; exact Deg.sum _ fun j _ => Deg.cmul _ (hQ _ fun m => fold_deg _ j))
    have e0 := this 0; have e1 := this 1; have er := this r
    simp only [add_v, smul_v, M_v, c 0 (by omega), c 1 (by omega), b, eqv_succ Q t (show rs.length < x.length by omega), sum_range_succ, sum_range_zero] at e0 e1 er ⊢
    generalize cof (K := K) 2 _ = z at *
    linear_combination (1 - x.getD rs.length 0) * e0 + x.getD rs.length 0 * e1 - er + x.getD rs.length 0 * (z 1 + z 2) * two0 (K := K)) e
omit hd in
theorem q_step {g : K → K} (h : Deg 2 g) (r) : cof 2 g 0 + r * (g 0 + g 1 + cof 2 g 2 + r * cof 2 g 2) = g r := by
  have e0 := cof_eq h 0; have e1 := cof_eq h 1; have er := cof_eq h r
  simp only [sum_range_succ, sum_range_zero] at e0 e1 er
  linear_combination r * e0 + r * e1 - er + r * (cof 2 g 0 + cof 2 g 2) * two0 (K := K)
theorem mq_fq (T : ℕ → List K → K) (h : ∀ m rs, Deg 2 (fun x => T m (rs ++ [x])) ∧ T (m + 1) rs = T m (rs ++ [0]) + T m (rs ++ [1])) (k N) {v : AV K n} (e : v.1 d = T N []) :
    Fq enc (ap (pa n sw d)) (fun a b => b.1 = a ∧ 0 + a.length = N ∧ b.2.1 d = T 0 a) (rT (s.ch 1) 2 2 (2 * ·) k N T fun _ => []) (mq dK s sw k N v) :=
  rT_fq hd (fun v : AV K n => v.1 d) (fun m rs v M r _ b c => by simp only [add_v, smul_v, M_v, c 0 (by omega), c 1 (by omega), b, (h m rs).2]; exact q_step (h m rs).1 r) e
theorem cub_fq (T : ℕ → List K → K) (h : ∀ m rs, Deg 3 (fun x => T m (rs ++ [x])) ∧ T (m + 1) rs = T m (rs ++ [0]) + T m (rs ++ [1])) (k N) {v : AV K n} (e : v.1 d = T N []) :
    Fq enc (ap (pa n sw d)) (fun a b => b.1 = a ∧ 0 + a.length = N ∧ b.2.1 d = T 0 a) (rT (s.ch 2) 3 3 ([0, 2, 3].getD · 0) k N T fun _ => [])
      (IP.rounds (s.ch 2) 6 (fun rs v m r => let M := M sw (k + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) N [] v) :=
  rT_fq hd (fun v : AV K n => v.1 d) (fun m rs v M r _ b c => by
    have e0 := cof_eq (h m rs).1 0; have e1 := cof_eq (h m rs).1 1; have er := cof_eq (h m rs).1 r
    simp only [add_v, smul_v, M_v, c 0 (by omega), c 1 (by omega), c 2 (by omega), b, (h m rs).2, sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero] at e0 e1 er ⊢
    generalize cof (K := K) 3 _ = z at *
    linear_combination r * e0 + r * e1 - er + r * (z 0 + z 2 + z 3) * two0 (K := K)) e
omit hd in
theorem ip_T (j) (U S : ℕ → K) (m rs) : Deg 2 (fun x => ip (m + j) (folds (rs ++ [x]) U) (folds (rs ++ [x]) S)) ∧
    ip (m + 1 + j) (folds rs U) (folds rs S) = ip (m + j) (folds (rs ++ [0]) U) (folds (rs ++ [0]) S) + ip (m + j) (folds (rs ++ [1]) U) (folds (rs ++ [1]) S) :=
  ⟨by simpa using ip_deg _ _ _, by rw [add_right_comm]; simpa using ip_succ _ _ _⟩
end TowerProofs
