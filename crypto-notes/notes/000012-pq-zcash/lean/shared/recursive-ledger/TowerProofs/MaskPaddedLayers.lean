import TowerProofs.MaskOpening
/-! The mask: padded plain layers, the tail and batching simulate the clear ones when the residuals vanish. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell S α β γ δ σ σ' C V : Type} [Field K] [Fintype K] [CharP K 2]
def AV (K : Type) [Field K] (n : ℕ) := {F : Val K // Aff n F}
namespace AV
variable {n : ℕ}
instance : Add (AV K n) := ⟨fun a b => ⟨_, a.2.add b.2⟩⟩
instance : SMul K (AV K n) := ⟨fun c a => ⟨_, a.2.cmul c⟩⟩
def c (a : K) : AV K n := ⟨_, Aff.const n a⟩
def pad (p : ℕ) : AV K n := ⟨_, Aff.pad n p⟩
def sum (m : ℕ) (f : ℕ → AV K n) : AV K n := ⟨_, Aff.sum (range m) fun i => (f i).2⟩
def M (sw : ℕ → ℕ) (k : ℕ) (m : ℕ → K) (i : ℕ) : AV K n := ⟨_, Aff.pm n sw k m i⟩
/-- the product of words i and j of a message, by the leaf sp -/
def mul (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (k : ℕ) (m : ℕ → K) (i j : ℕ) : AV K n := c (m i * m j) + m i • pad (sw (k + j)) + m j • pad (sw (k + i)) + pad (sp (k + i) (k + j))
@[simp] theorem add_v (a b : AV K n) (d) : (a + b).1 d = a.1 d + b.1 d := rfl
@[simp] theorem smul_v (x : K) (b : AV K n) (d) : (x • b).1 d = x * b.1 d := rfl
@[simp] theorem pad_v (p d) : (pad p : AV K n).1 d = trunc (2 ^ n) d p := rfl
@[simp] theorem c_v (x : K) (d) : (c x : AV K n).1 d = x := rfl
@[simp] theorem sum_v (m f d) : (sum m f : AV K n).1 d = ∑ i ∈ range m, (f i).1 d := rfl
@[simp] theorem M_v (sw k m i d) : (M sw k m i : AV K n).1 d = pm n sw k m d i := rfl
def err (n : ℕ) (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (d : ℕ → K) (i j : ℕ) : K := trunc (2 ^ n) d (sp i j) - trunc (2 ^ n) d (sw i) * trunc (2 ^ n) d (sw j)
theorem mul_v (sw sp k m i j d) : (mul sw sp k m i j : AV K n).1 d = pm n sw k m d i * pm n sw k m d j + err n sw sp d (k + i) (k + j) := by
  simp only [mul, add_v, smul_v, c_v, pad_v, pm, err]; ring
end AV
open AV
def resid (r : V) (k : IP Msg Cell (α × List V)) : IP Msg Cell (α × List V) := k.bind fun a => .ret (a.1, r :: a.2)
def bindR (p : IP Msg Cell (α × List V)) (f : α → IP Msg Cell (β × List V)) : IP Msg Cell (β × List V) := p.bind fun a => (f a.1).bind fun b => .ret (b.1, a.2 ++ b.2)
variable (dK : Msg → ℕ → K) (s : Src K Cell) {n : ℕ} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ)
def mq (k t : ℕ) (v : AV K n) : IP Msg Cell (List K × AV K n) :=
  rounds (s.ch 1) 4 (fun rs v m r => M sw (k + 2 * rs.length) (dK m) 0 + r • (v + M sw (k + 2 * rs.length) (dK m) 1 + r • M sw (k + 2 * rs.length) (dK m) 1)) t [] v
namespace Sys
variable (Y : Sys K) (ni : ℕ) (fi : ℕ → ℕ × ℕ × ℕ)
noncomputable def mfront (k l : ℕ) (x : List K) (v : AV K n) : IP Msg Cell ((Mid K × AV K n) × List (AV K n)) :=
  (rounds (s.ch 1) 4 (fun rs v m r => let M := M sw (k + 2 * rs.length) (dK m); v + x.getD rs.length 0 • (M 0 + M 1) + r • (M 0 + r • M 1)) (ni + 13) [] v).bind fun a => send 6 fun m =>
  let M := M sw (k + 2 * (ni + 13)) (dK m); resid (a.2 + (mul sw sp (k + 2 * (ni + 13)) (dK m) 0 1 + M 2)) <| chal (s.ch 2) fun al => let p := a.1.drop ni
  .ret ((⟨0, a.1.take ni, tp (Y.w l) al p, fun x => tp (Y.t l) al p x + al ^ 3 * if Y.out x then eqT p x else 0, 0⟩,
    M 2 + al • (M 0 + al • M 1) + AV.c (ip 7 (tp (Y.c l) al p) (pf fi (a.1.take ni) (Y.ct l)))), [])
noncomputable def mslot (k l : ℕ) (a : Mid K) (v : AV K n) : IP Msg Cell ((Claim K × AV K n) × List (AV K n)) :=
  (mq dK s sw k (Y.ns l) v).bind fun b => .ret ((⟨0, folds b.1 a.U, push (range (2 ^ Y.ns l) ×ˢ range (2 ^ ni)) (fun x => eqT b.1 x.1 * eqT a.r x.2) fun x => Y.pl l (fi x.2).1 (fi x.2).2.1 (fi x.2).2.2 x.1⟩, b.2), [])
/-- kl l = number of the first pad of layer l -/
noncomputable def mlayers (kl : ℕ → ℕ) : ℕ → List K → AV K n → IP Msg Cell ((ℕ → Claim K × AV K n) × List (AV K n))
  | 0, x, v => bindR (Y.mfront dK s sw sp ni fi (kl 0) 0 x v) fun a => bindR (Y.mslot dK s sw ni fi (kl 0 + 2 * ni + 29) 0 a.1 a.2) fun c => .ret (fun _ => c, [])
  | l + 1, x, v => let k := kl (l + 1) + 2 * ni + 29
      bindR (Y.mfront dK s sw sp ni fi (kl (l + 1)) (l + 1) x v) fun a => send 2 fun m => (mq dK s sw (k + 1) 13 (M sw k (dK m) 0)).bind fun q => send 2 fun b =>
      resid (q.2 + mle q.1 a.1.UW • M sw (k + 27) (dK b) 0) <| bindR (Y.mslot dK s sw ni fi (k + 28) (l + 1) a.1 (a.2 + M sw k (dK m) 0)) fun c =>
      bindR (mlayers kl l (a.1.r ++ q.1) (M sw (k + 27) (dK b) 0)) fun o => .ret (fun j => if j = l + 1 then c else o j, [])
end Sys
/-- a, b are clear; c, d are padded -/
noncomputable def Slot.mtail (P : Slot K) (x : T3 K) (k : ℕ) (ν : List K) (κ : ℕ → K) (v : AV K n) : IP Msg Cell (((Cl2 K × List K) × AV K n) × List (AV K n)) :=
  (rounds (s.ch 2) 6 (fun rs v m r => let M := M sw (k + 3 * rs.length) (dK m); M 0 + r • (v + M 1 + M 2 + r • (M 1 + r • M 2))) P.n [] v).bind fun r => send 8 fun m =>
  let M := fun i => if i < 2 then AV.c (dK m i) else M sw (k + 3 * P.n - 2) (dK m) i
  resid (r.2 + (mle r.1 (P.om ν) • (AV.c (dK m 0 * dK m 1) + M 2) + mle r.1 κ • M 3)) <| chal (s.chv 1 2) fun t =>
  (mq dK s sw (k + 3 * P.n + 2) P.no (AV.sum (2 ^ 2) fun i => eqT (List.ofFn t) i • M i)).bind fun c =>
  .ret (((⟨0, fun u => mle c.1 fun b => ∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * mle r.1 fun p => P.F k p b u,
    push (range (2 ^ P.no) ×ˢ range (2 ^ P.ln)) (fun y => eqT c.1 y.1 * eqT [] y.2) fun y => P.pl y.2 y.1, fun u => mle c.1 fun b => mle [] fun j => x j b u⟩, c.1), c.2), [])
noncomputable def mbatch (t : Split K) (TF : ℕ → K) (k np : ℕ) (CL : ℕ → AV K n) (P : ℕ → Pair K) : IP Msg Cell (((ℕ → K) × K) × List (AV K n)) :=
  chal (s.ch 3) fun mu => (mq dK s sw k 11 (AV.sum np fun c => mu ^ c • CL c)).bind fun r => send (2 * np) fun a =>
  resid (r.2 + AV.sum np fun i => mu ^ (P i).c • mle r.1 (P i).U • (M sw (k + 22) (dK a) i + AV.c (mle r.1 (P i).pb))) <| chal (s.ch 3) fun nu => send 64 fun m =>
  resid ((AV.sum np fun i => nu ^ i • M sw (k + 22) (dK a) i) + AV.c (∑ c ∈ range 32, eqT (t.xc r.1) c * dK m c)) <| chal (s.chv 0 32) fun sg =>
  .ret ((fun i => ∑ j, sg j * ((∑ k ∈ range np, nu ^ k * (P k).w (i / 64)) * eqT (t.xg r.1) (i % 64)) ^ 2 ^ (j : ℕ), ∑ j, sg j * ∑ c ∈ range 32, TF c * dK m c ^ 2 ^ (j : ℕ)), [])
variable [Fintype Cell] (d : ℕ → K)
def SimR (R : α → β → Prop) (p : IP Msg Cell (α × List (AV K n))) (q : IP (ℕ → K) Cell β) : Prop :=
  ∀ ε φ, 0 ≤ ε → Safe ε φ q → Safe ε (fun a => (∀ r ∈ a.2, r.1 d = 0) → ∃ b, R a.1 b ∧ φ b) p
variable {d dK s sw sp} {R : α → β → Prop}
theorem r_ret {a b} (h : R a b) : SimR (Msg := Msg) (Cell := Cell) (n := n) d R (ret (a, [])) (ret b) := fun _ _ _ x _ => ⟨b, h, x⟩
theorem r_send {a b} {k : Msg → IP Msg Cell (α × List (AV K n))} {k'} (t : Msg → ℕ → K) (h : ∀ m, SimR d R (k m) (k' (t m))) : SimR d R (send a k) (send b k') := fun _ _ e x m => h m _ _ e (x _)
theorem r_chal [Fintype C] {π : Cell → Option C} {k : C → IP Msg Cell (α × List (AV K n))} {k'} (h : ∀ c, SimR d R (k c) (k' c)) : SimR d R (chal π k) (chal π k') := fun ε φ e x m => by
  refine le_trans (Nat.cast_le.mpr (card_le_card fun y hy => ?_)) (x 0)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  cases q : π y <;> simp only [q] at hy ⊢
  exacts [hy, fun z => hy (h _ _ _ e z)]
theorem r_chk {r : AV K n} {a b : K} {_ : Decidable (a = b)} {k : IP Msg Cell (α × List (AV K n))} {k'} (e : r.1 d = a + b) (h : SimR d R k k') : SimR d R (resid r k) (check (a = b) k') := fun ε φ z x => by
  by_cases c : a = b
  · exact (h ε φ z (by simpa [check, c] using x)).bind fun _ y w => y fun r m => w r (List.mem_cons_of_mem _ m)
  · exact (safe_true z _ fun _ => trivial).bind fun _ _ w => absurd (CharTwo.add_eq_zero.mp (e ▸ w r List.mem_cons_self)) c
theorem SimR.bind {R' : γ → δ → Prop} {p : IP Msg Cell (α × List (AV K n))} {q f g} (t : SimR d R p q) (h : ∀ a b, R a b → SimR d R' (f a) (g b)) : SimR d R' (bindR p f) (q.bind g) :=
  fun ε φ e x => (t _ _ e ((safe_bind _ _).mp x)).bind fun a y => by
    by_cases z : ∀ r ∈ a.2, r.1 d = 0
    · obtain ⟨b, r, y⟩ := y z; exact (h _ b r _ _ e y).bind fun _ u w => u fun r m => w r (List.mem_append_right _ m)
    · exact (safe_true e _ fun _ => trivial).bind fun _ _ w => absurd (fun r m => w r (List.mem_append_left _ m)) z
theorem r_rounds {π : Cell → Option K} {a b} {st : List K → AV K n → Msg → K → AV K n} {st' f g} (t : List K → Msg → ℕ → K) (e : ∀ rs v m r, (st rs v m r).1 d = st' rs (v.1 d) (t rs m) r)
    (h : ∀ x : List K × AV K n, SimR (n := n) d R (f x) (g (x.1, x.2.1 d))) : ∀ j rs v, SimR d R ((rounds π a st j rs v).bind f) ((rounds π b st' j rs (v.1 d)).bind g)
  | 0, _, _ => h _
  | j + 1, rs, v => r_send (t rs) fun m ε φ z x => by
      have cb : ∀ {M A B : Type} (k : K → IP M Cell A) (f : A → IP M Cell B), (chal π k).bind f = chal π fun c => (k c).bind f := fun k f => by
        simp only [chal, IP.bind]; congr; funext _; congr; funext y; cases π y <;> rfl
      rw [cb] at x ⊢
      exact r_chal (fun r => e rs v m r ▸ r_rounds t e h j _ _) ε φ z x
theorem r_mq {k j f g} {v : AV K n} (h : ∀ x : List K × AV K n, SimR (n := n) d R (f x) (g (x.1, x.2.1 d))) : SimR d R ((mq dK s sw k j v).bind f) ((qrounds id (s.ch 1) j (v.1 d)).bind g) :=
  r_rounds (fun rs m => pm n sw (k + 2 * rs.length) (dK m) d) (fun _ _ _ _ => by simp [quad, two0, CharTwo.sub_eq_add]) h _ _ _
theorem mslot_sim {Y : Sys K} {ni fi k l a} {v : AV K n} {z u w} (e : w = v.1 d) : SimR d (fun a b => b = ⟨a.2.1 d, a.1.U, a.1.w⟩) (Y.mslot dK s sw ni fi k l a v) (Y.pslot id s ni fi l ⟨z, a.r, a.U, a.UW, u⟩ w) := by
  subst e; unfold Sys.mslot Sys.pslot; exact r_mq fun _ => r_ret rfl
theorem mlayers_sim {Y : Sys K} {ni fi kl} (h : ∀ l, err n sw sp d (kl l + 2 * (ni + 13) + 0) (kl l + 2 * (ni + 13) + 1) = 0) (l) : ∀ x v,
    SimR d (fun a b => ∀ j, b j = ⟨(a j).2.1 d, (a j).1.U, (a j).1.w⟩) (Y.mlayers dK s sw sp ni fi kl l x (v : AV K n)) (Y.players id s ni fi l x (v.1 d)) := by
  have f : ∀ l x (v : AV K n), SimR d (fun a b => b = ⟨0, a.1.r, a.1.U, a.1.UW, a.2.1 d⟩) (Y.mfront dK s sw sp ni fi (kl l) l x v) (Y.pfront id s ni fi l x (v.1 d)) := fun l x v => by
    unfold Sys.mfront Sys.pfront
    refine r_rounds (fun rs m => pm n sw (kl l + 2 * rs.length) (dK m) d) (fun _ _ _ _ => rfl) (fun a => r_send (fun m => pm n sw (kl l + 2 * (ni + 13)) (dK m) d) fun m => ?_) _ _ _
    exact r_chk (by rw [add_v, add_v, mul_v, h, add_zero]; rfl) (r_chal fun _ => r_ret (by simp only [add_v, smul_v, c_v, M_v, id]))
  induction l with
  | zero => intro x v; rw [Sys.mlayers, Sys.players]; refine (f 0 x v).bind ?_; rintro a _ rfl; exact (mslot_sim rfl).bind fun _ _ y => r_ret fun _ => y
  | succ l ih =>
    intro x v; rw [Sys.mlayers, Sys.players]; refine (f _ x v).bind ?_; rintro a _ rfl
    refine r_send (fun m => pm n sw (kl (l + 1) + 2 * ni + 29) (dK m) d) fun m => r_mq (v := M sw _ (dK m) 0) fun q => r_send (fun m => pm n sw (kl (l + 1) + 2 * ni + 29 + 27) (dK m) d) fun b => r_chk rfl ?_
    exact (mslot_sim rfl).bind fun _ _ y => (ih _ (M sw _ (dK b) 0)).bind fun _ _ z => r_ret fun j => by split_ifs; exacts [y, z j]
theorem mtail_sim (P : Slot K) (x k ν κ) (v : AV K n) : SimR d (fun a b => b = ⟨a.2.1 d, a.1.1.U, a.1.1.w, a.1.1.pb⟩) (P.mtail dK s sw x k ν κ v) (P.tail id s x ν [] κ (v.1 d)) := by
  unfold Slot.mtail Slot.tail
  refine r_rounds (fun rs m => pm n sw (k + 3 * rs.length) (dK m) d) (fun _ _ _ _ => rfl) (fun _ => r_send (fun m i => (if i < 2 then AV.c (dK m i) else M sw (k + 3 * P.n - 2) (dK m) i : AV K n).1 d) fun m => ?_) _ _ _
  exact r_chk rfl (r_chal fun t => r_mq (v := AV.sum (2 ^ 2) fun i => eqT (List.ofFn t) i • if i < 2 then AV.c (dK m i) else M sw (k + 3 * P.n - 2) (dK m) i) fun _ => r_ret rfl)
theorem mbatch_sim (t TF k np P) (CL : ℕ → AV K n) : SimR d Eq (mbatch dK s sw t TF k np CL P) (batch id s t TF np np (fun c => (CL c).1 d) P) := by
  unfold mbatch batch
  refine r_chal fun mu => r_mq (v := AV.sum np fun c => mu ^ c • CL c) fun _ => r_send (fun m => pm n sw (k + 22) (dK m) d) fun _ => r_chk rfl (r_chal fun _ => r_send dK fun _ => r_chk rfl (r_chal fun _ => r_ret rfl))
end TowerProofs
