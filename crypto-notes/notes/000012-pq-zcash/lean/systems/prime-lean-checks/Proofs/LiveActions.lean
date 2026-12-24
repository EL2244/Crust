import Proofs.LiveCut
import HostPrograms.WalletHost
/-! Actions are built. -/
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {ob : Nat → Option (Obj Hi)}
theorem Ok.k_ {p : Pg α} {a : α} {f : α → Pg β} {R : β → Prop} {n k : Nat} (h1 : Ok E C p a) (h2 : Cost E p n) (h3 : Tot E C (f a) R (k - n))
    (hn : n ≤ k := by omega) : Tot E C (p >>= f) R k := (h1.tot h2).then (fun _ _ e => e ▸ h3) hn
theorem Hs.k_ {t : Tag} {l : List W} {a : W} {f : W → Pg β} {R : β → Prop} {k : Nat} (h1 : Hs E C t l a) (h2 : Tot E C (f a) R (k - 1))
    (hn : 1 ≤ k := by omega) : Tot E C (h t l >>= f) R k := (ok_h.mpr h1).k_ .h h2 hn
theorem Mk.fix {w : Wit Hi} {l r : Bld Hi} {P Q : Option (Obj Hi) → Prop} {R : Obj Hi → Prop} {n m k : Nat} (h1 : Mk c E C ob l P n) (h2 : Mk c E C ob r Q m)
    (h3 : ∀ x y, P x → Q y → Tot E C (step c w x y) R k) : Mk c E C ob (fix c w l r) (fun o => ∃ z, o = some z ∧ R z) (n + m + k) := h1.node h2 h3
theorem Mk.eq {b : Bld Hi} {z : Obj Hi} {n m : Nat} (h1 : Mk c E C ob b (fun o => ∃ y, o = some y ∧ y = z) n) (hn : n ≤ m := by omega) : Mk c E C ob b (· = some z) m :=
  h1.mono (fun _ ⟨_, a, b⟩ => b ▸ a) hn
theorem unit_ge (B : List Blk) : 2 ^ 28 ≤ unit c B := show 2 ^ 12 * 2 ^ 16 ≤ _ from
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 12 _)) (Nat.le_add_left (2 ^ 16) _)
structure LnF (c : Cfg) (E : Env) (C : Ev → Prop) (o : Order) (m : W) (e : Nat) (l : Ln) : Prop where
  v : l.it.o.v ≤ MAX
  cm : Ok E C l.it.o.cm l.cm
  tx : Ok E C o.x.txid l.t ∧ l.e0 = o.e0 l.it.o
  mk' : Ok E C (mkey l.it.o l.nk l.cm) l.mk'
  au : Hs E C .ak [l.avk, l.beta] l.au
  w : Hs E C (if l.fee then .fcw else .rk) [l.al, l.au] l.w
  ar : Ok E C (aRoot m (l.fee, l.w)) l.ar
  sp : l.it.role = .spend → Ok E C (l.acct.addr (l.it.own.getD 0)) (l.au, l.nk, l.it.o.pk) ∧ Hs E C .pk [l.au, l.nk] l.it.o.pk ∧
    Hs E C .sp [l.theta, l.cm] l.al ∧ Ok E C (nf l.mk' e) l.pair.1 ∧ Ok E C (nf l.mk' (e + 1)) l.pair.2
  ou : l.it.role = .out → Hs E C .ou [l.theta, l.it.o.rcm, l.it.o.pk, num l.it.o.v] l.al ∧ Ok E C (l.it.o.at l.t).cm l.pair.1 ∧ Hs E C .pad (padOf l.it.o l.w) l.pair.2
  d : l.it.role ≠ .fee → Ok E C (dRoot l.w l.t (asc l.pair)) l.d
  fe : l.it.role = .fee → Ok E C ((l.it.o.at l.t).fcw l.au l.it.em l.it.fm) l.w ∧ (∃ n, Ok E C ((l.it.o.at l.t).change o.fee e) n ∧ Ok E C n.cm l.pair.1) ∧
    Ok E C (fRoot l.w o.fee l.pair.1 o.x.vb e l.t) l.d
/-- What history holds of a spent note; k bounds its age. -/
structure Aged (c : Cfg) (E : Env) (C : Ev → Prop) (r : List W → W → W → Bool) (B : List Blk) (R : W → Nat → W) (now k : Nat) (l : Ln) : Prop where
  few : ∀ b ∈ B, (b.length + 2) * 2 ^ c.lgE ≤ 2 ^ c.dj
  hold : c.hold ≤ B.length % 2 ^ c.lgE ∨ l.e0 < c.ep B.length
  e0 : l.e0 ≤ c.emax ∧ now ≤ l.e0 + k
  cm : l.cm ∈ epw c B l.e0 ∧ (l.e0 < now → Room c r B (R l.cm l.e0) l.cm l.e0)
  nf : ∀ e, l.e0 ≤ e → e < now → ∃ x, Ok E C (nf l.mk' e) x ∧ Room c r B (R x e) x e ∧ x ∉ epw c B e
variable {o : Order} {m : W} {R : W → Nat → W} {l : Ln} {K : HHost Hi} {B : List Blk} {s : Hi.St} {bd : Nat → W} {Pos : W → Nat → Prop} {k : Nat}
theorem secret_mk (h1 : LnF c E C o m (K.now s) l) (hs : l.it.role = .spend) :
    Mk c E C ob (secret c l) (· = some (.secret l.cm l.it.o.pk l.it.o.v l.mk')) 4 :=
  (Mk.nil.fix .nil (k := 4) fun _ _ hx hy => by
    subst hx hy; simp only [step]
    exact Tot.need_ h1.v <| (h1.sp hs).2.1.k_ <| h1.cm.k_ .h <| h1.mk'.k_ .h <| .pure rfl).eq
variable (G : Fine E C) (hc : c.Ok) (L : HLaws c K E C B s bd Pos) (hn : K.now s < c.emax) (h1 : LnF c E C o m (K.now s) l)
include G L hn h1
theorem clearOne_mk (hs : l.it.role = .spend) (h2 : Aged c E C Hi.room B R (K.now s) k l) {e : Nat} (h3 : l.e0 ≤ e) (h4 : e < K.now s) :
    Mk c E C ob (clearOne c K B s R l e) (· = some (.clearHd l.cm (bd e) e (e + 1) (bd (e + 1)))) (3 * unit c B + 10) := by
  obtain ⟨x, a1, a2, a4⟩ := h2.nf e h3 h4
  have x0 : x ≠ 0 := G.ne0 (ok_h.mp a1)
  have := h2.e0
  obtain ⟨P, b1, b2⟩ := L.absent ob _ x e h4 (by omega) a2 x0 a4
  refine (Mk.pre (a1.tot .h) fun _ _ e' => ?_ : Mk _ _ _ _ _ _ (1 + (3 * unit c B + 9))).mono fun _ h => h
  rw [e']
  refine (Mk.fix (b1.node .nil (R := fun z => ∃ t, z = .seg (bd e) e (e + 1) (bd (e + 1)) t ∧ Ok E C (seq e [x]) t) (k := 2 * unit c B + 2) fun a _ ha hy => ?_)
    (secret_mk h1 hs) (k := 3) fun _ _ hx hy => ?_).eq
  · subst hy
    simp only [step, bind_assoc, pure_bind]
    refine (b2 a ha).then fun w _ ⟨q, e1, e2⟩ => ?_
    simp only [e1, pure_bind]
    refine e2.then fun y _ ey => ?_
    subst ey
    refine Tot.need_ ⟨x0, by show e < _; omega⟩ ?_
    simp only [seq, chain, List.foldlM_cons, List.foldlM_nil, bind_assoc, pure_bind]
    exact Tot.h_ fun t0 u0 => Tot.h_ fun t u => .pure ⟨t, rfl, by simpa using ⟨t0, u0, u⟩⟩
  · obtain ⟨_, rfl, t, rfl, ht⟩ := hx
    subst hy
    simp only [step, Nat.add_sub_cancel_left, List.range'_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    exact a1.k_ .h <| ht.k_ (n := 2) (Nat.le_refl _) <| Tot.need_ rfl <| .pure rfl
theorem aged_mk (hs : l.it.role = .spend) (h2 : Aged c E C Hi.room B R (K.now s) k l) : ∀ n, l.e0 + n < K.now s →
    Mk c E C ob (aged c K B s R l n) (· = some (.liveHd l.cm (l.e0 + n + 1) (bd (l.e0 + n + 1)))) ((n + 2) * (3 * unit c B + 10))
  | 0, h3 => by
    obtain ⟨P, b1, b2⟩ := L.member ob _ l.cm l.e0 h3 (by omega) (h2.cm.2 h3) h2.cm.1
    simp only [aged]
    refine ((clearOne_mk G L hn h1 hs h2 (Nat.le_refl _) h3).node b1 (k := 2 * unit c B) fun _ a hx ha => ?_).eq
    subst hx
    simp only [step, bind_assoc, pure_bind]
    refine (b2 a ha).then fun w _ ⟨q, e1, e2⟩ => ?_
    simp only [e1, pure_bind]
    exact e2.then fun y _ ey => Tot.need_ ⟨ey, by simp; omega⟩ <| .pure rfl
  | n + 1, h3 => by
    refine (Mk.fix (aged_mk hs h2 n (by omega)) (clearOne_mk G L hn h1 hs h2 (e := l.e0 + n + 1) (by omega) h3) (k := 0) fun _ _ hx hy => ?_).eq
      (by rw [Nat.add_right_comm n, Nat.succ_mul (n + 2)]; omega)
    subst hx hy; simp only [step]
    exact Tot.need_ (by simp) <| .pure rfl
theorem able_mk (hs : l.it.role = .spend) (h2 : Aged c E C Hi.room B R (K.now s) k l) :
    Mk c E C ob (able c K B s R l) (fun z => ∃ a, z = some (.liveHd l.cm (K.now s) a) ∧ Pos a (K.now s)) ((k + 1) * (3 * unit c B + 10)) := by
  have := h2.e0
  unfold able; split
  · refine ((secret_mk h1 hs).node .nil (k := 2 * unit c B) (R := fun z => ∃ a, z = .liveHd l.cm (K.now s) a ∧ Pos a (K.now s)) fun _ _ hx hy => ?_).mono
      (fun _ ⟨_, a, _, b, d⟩ => ⟨_, b ▸ a, d⟩) (by rw [Nat.succ_mul k]; omega)
    subst hx hy
    simp only [step, bind_assoc, pure_bind]
    exact (L.born _ _ _ h2.few (ok_h.mp h1.cm) h2.cm.1 ‹_› h2.hold).then fun w _ e => e.then fun y _ ey => .pure ⟨_, by rw [ey.1], ey.1 ▸ ey.2⟩
  · refine (aged_mk G L hn h1 hs h2 _ (by omega)).mono (fun _ e => ?_) (Nat.mul_le_mul_right _ (by omega))
    rw [show l.e0 + (K.now s - l.e0 - 1) + 1 = K.now s by omega] at e
    exact ⟨_, e, L.now.2.2.2⟩
def Ln.sv (l : Ln) : Int := if l.it.role = .spend then l.it.o.v else -l.it.o.v
include hc
theorem action_mk (hf : l.it.role ≠ .fee) (h2 : l.it.role = .spend → Aged c E C Hi.room B R (K.now s) k l) :
    Mk c E C ob (action c K B s R l) (fun z => ∃ A, z = some (.act (K.tip s (K.now s)) (.ofInt 72 l.sv) A) ∧ Ok E C (nm c .act [l.d]) A) ((k + 2) * (8 * unit c B)) := by
  have u := unit_ge (c := c) B
  have d0 : l.d ≠ 0 := G.ne0 (ok_h.mp (h1.d hf))
  have hw : Hs E C .rk [l.al, l.au] l.w := by simpa [Ln.fee, hf] using h1.w
  have ek : (k + 2) * (8 * unit c B) = 8 * (k * unit c B) + 16 * unit c B := by grind
  have ek' : (k + 1) * (3 * unit c B + 10) = 3 * (k * unit c B) + 3 * unit c B + 10 * k + 10 := by grind
  have : k * 2 ^ 28 ≤ k * unit c B := Nat.mul_le_mul_left _ u
  unfold action; simp only; split
  · rename_i hs
    obtain ⟨_, p1, p2, p3, p4⟩ := h1.sp hs
    have b := Mk.fix (ob := ob) (w := .spendRoot l.theta l.au l.nk l.t (decide (l.pair.2 < l.pair.1))) (Mk.fix (w := .spendAttach) (able_mk G L hn h1 hs (h2 hs))
      (secret_mk h1 hs) (k := 2) (R := fun z => ∃ a, z = .sph l.cm l.pair.1 l.pair.2 a l.it.o.pk l.it.o.v ∧ Pos a (K.now s)) fun _ _ hx hy => by
        obtain ⟨a, rfl, ha⟩ := hx; subst hy; simp only [step]
        exact Tot.need_ ⟨trivial, h1.v, hn⟩ <| p3.k_ .h <| p4.k_ .h <| .pure ⟨a, rfl, ha⟩) .nil (k := 10)
      (R := fun z => ∃ a A, z = .act a (.ofNat 72 l.it.o.v) A ∧ Pos a (K.now s) ∧ Ok E C (nm c .act [l.d]) A) fun _ _ hx hy => by
        obtain ⟨_, rfl, a, rfl, ha⟩ := hx; subst hy; simp only [step, dIn, rkIn, bind_assoc]
        exact p1.k_ <| Tot.need_ ⟨rfl, G.ne0 (ok_h.mp p3), G.ne0 (ok_h.mp p4)⟩ <| p2.k_ <| hw.k_ <| (h1.d hf).k_ .h <| (name_one hc d0).then fun A _ hA => .pure ⟨a, A, rfl, ha, hA⟩
    refine (Mk.pre b fun d _ ⟨⟨_, e, a, A, e', ha, hA⟩, q1, q2⟩ => ?_ : Mk _ _ _ _ _ _ (_ + ((k + 1) * (3 * unit c B + 10) + 4 + 2 + 0 + 10 + unit c B))).mono fun _ h => h
    subst e'
    rw [e]
    refine (L.lift ob (.act · (.ofNat 72 l.it.o.v) A) _ _ a _ (fun _ _ _ => rfl) ha (Tot.pure ⟨e, q1, q2⟩)).mono fun _ e => ⟨A, ?_, hA⟩
    rw [e, Ln.sv, if_pos hs]; rfl
  · rename_i hs
    have ho : l.it.role = .out := by revert hs hf; cases l.it.role <;> simp
    obtain ⟨p2, hcm, p4⟩ := h1.ou ho
    refine (Mk.fix (Mk.nil.fix .nil (k := 0) (R := (· = .ouh l.it.o.rcm l.it.o.pk l.it.o.v)) fun _ _ hx hy => by
      subst hx hy; simp only [step]; exact Tot.need_ h1.v (.pure rfl)) .nil (k := 11)
      (R := fun z => ∃ A, z = .act (K.tip s (K.now s)) (.ofInt 72 l.sv) A ∧ Ok E C (nm c .act [l.d]) A) fun _ _ hx hy => ?_).mono fun _ ⟨_, a, _, b, d⟩ => ⟨_, b ▸ a, d⟩
    obtain ⟨_, rfl, rfl⟩ := hx; subst hy; simp only [step, dOut, rkOut, bind_assoc]
    have hd := h1.d hf
    refine p2.k_ <| hw.k_ <| hcm.k_ .h <| p4.k_ <| Tot.need_ ⟨G.ne0 (ok_h.mp hcm), G.ne0 p4⟩ <| hd.k_ .h <| (name_one hc d0).then fun A _ hA => .pure ⟨A, ?_, hA⟩
    rw [Ln.sv, if_neg hs, BitVec.ofInt_neg]; rfl
end PrimeDesign
