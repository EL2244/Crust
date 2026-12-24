import TowerProofs.AccumulatingNode
/-! The same verifier as a computable term: every public table enters only through its extension (an evaluator).
Labels: send n = n 64-bit words (0: the nonce); coin (g + 64 n) = n coins behind g ground bits in all. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell S α β γ δ σ C : Type}
def chalL (lab : ℕ) (π : Cell → Option C) (k : C → IP Msg Cell α) : IP Msg Cell α :=
  send 0 fun _ => coin lab fun y => match π y with | none => rej | some c => k c
def roundsL (lab : ℕ) (π : Cell → Option C) (len : ℕ → ℕ) (st : List C → σ → Msg → C → σ) : ℕ → List C → σ → IP Msg Cell (List C × σ)
  | 0, rs, s => ret (rs, s)
  | n + 1, rs, s => send (len rs.length) fun m => chalL lab π fun r => roundsL lab π len st n (rs ++ [r]) (st rs s m r)
section Sim
variable [Fintype Cell]
def Sim (R : α → β → Prop) (p : IP Msg Cell α) (q : IP Msg Cell β) : Prop := ∀ ε φ, Safe ε φ q → Safe ε (fun a => ∃ b, R a b ∧ φ b) p
def OSim (p q : IOP Msg Cell S α) : Prop := ∀ ε Φ T, IOP.Safe ε Φ q T → IOP.Safe ε Φ p T
variable {R : α → β → Prop}
theorem sim_ret {a b} (h : R a b) : Sim (Msg := Msg) (Cell := Cell) R (ret a) (ret b) := fun _ _ x => ⟨b, h, x⟩
theorem sim_send {n n'} {k : Msg → IP Msg Cell α} {k'} (h : ∀ m, Sim R (k m) (k' m)) : Sim R (send n k) (send n' k') := fun _ _ x m => h m _ _ (x m)
theorem sim_chal [Fintype C] {n} {π : Cell → Option C} {k : C → IP Msg Cell α} {k'} (h : ∀ c, Sim R (k c) (k' c)) : Sim R (chalL n π k) (chal π k') := fun ε φ x m => by
  refine le_trans (Nat.cast_le.mpr (card_le_card fun y hy => ?_)) (x m)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  cases e : π y <;> simp only [e] at hy ⊢
  exacts [hy, fun z => hy (h _ _ _ z)]
theorem sim_check {p q : Prop} {_ : Decidable p} {_ : Decidable q} {k : IP Msg Cell α} {k'} (e : p → q) (h : q → Sim R k k') : Sim R (check p k) (check q k') :=
  fun _ _ x => safe_check fun a => h (e a) _ _ (by simpa [check, e a] using x)
theorem Sim.bind {R' : γ → δ → Prop} {p : IP Msg Cell α} {q f g} (s : Sim R p q) (h : ∀ a b, R a b → Sim R' (f a) (g b)) : Sim R' (p.bind f) (q.bind g) :=
  fun _ _ x => (s _ _ ((safe_bind _ _).mp x)).bind fun a ⟨b, r, y⟩ => h a b r _ _ y
theorem sim_rounds' [Fintype C] {lab len len'} {π : Cell → Option C} {st : List C → σ → Msg → C → σ} : ∀ n rs s,
    Sim (fun a b => a = b ∧ a.1.length = rs.length + n) (roundsL lab π len st n rs s) (rounds π len' st n rs s)
  | 0, _, _ => sim_ret ⟨rfl, rfl⟩
  | n + 1, rs, s => sim_send fun m => sim_chal fun r => by simpa [add_assoc, add_comm 1] using sim_rounds' n (rs ++ [r]) _
theorem sim_rounds [Fintype C] {R' : γ → δ → Prop} {lab len len' n s f g} {π : Cell → Option C} {st : List C → σ → Msg → C → σ}
    (h : ∀ a, a.1.length = n → Sim R' (f a) (g a)) : Sim R' ((roundsL lab π len st n [] s).bind f) ((rounds π len' st n [] s).bind g) :=
  (sim_rounds' n [] s).bind fun a _ x => x.1 ▸ h a (by simpa using x.2)
theorem Sim.andThen {p : IP Msg Cell α} {q} {f : α → IOP Msg Cell S γ} {g} (s : Sim R p q) (h : ∀ a b, R a b → OSim (f a) (g b)) : OSim (p.andThen f) (q.andThen g) :=
  fun _ _ _ x => (s _ _ ((safe_andThen _ _).mp x)).andThen fun a ⟨b, r, y⟩ => h a b r _ _ _ y
theorem OSim.bind {p q : IOP Msg Cell S α} (s : OSim p q) (f : α → IOP Msg Cell S β) : OSim (p.bind f) (q.bind f) :=
  fun _ _ _ x => (IOP.safe_bind _ _ _).mpr (s _ _ _ ((IOP.safe_bind _ _ _).mp x))
end Sim
variable [Field K] [DecidableEq K] (dK : Msg → ℕ → K) (s : Src K Cell) (X : ℕ)
abbrev Ev (K : Type) := List K → K
def Ext (n : ℕ) (e : Ev K) (t : ℕ → K) : Prop := ∀ r, r.length = n → e r = mle r t
def mleX (r : List K) (f : ℕ → K) : K := ip r.length (eqT r) f
/-- a tensor of pairs, first pair on the lowest bit, and the extension of its j-th conjugate -/
def ten : List (K × K) → ℕ → K
  | [], _ => 1
  | p :: l, i => (if i % 2 = 0 then p.1 else p.2) * ten l (i / 2)
def tenE (j : ℕ) : List (K × K) → Ev K
  | p :: l, r :: rs => ((1 + r) * p.1 ^ 2 ^ j + r * p.2 ^ 2 ^ j) * tenE j l rs
  | _, _ => 1
def eqP (r : List K) : List (K × K) := r.map fun x => (1 + x, x)
def qr (n : ℕ) (v : K) : IP Msg Cell (List K × K) := roundsL (1 + X + 64) (s.ch 1) (fun _ => 4) (fun _ v m r => quad v (dK m 0) (dK m 1) r) n [] v
def coreX (C : LC K) (n : ℕ) (τ o : ℕ → K) (Wt : List (K × K)) (v : K) : IP Msg Cell (K × List K × (ℕ → K)) :=
  send 14 fun m => chalL (3 + X + 64) (s.ch 3) fun ga =>
  (qr dK s X 3 (∑ j ∈ range 8, ga ^ j * if j < 7 then dK m j else v ^ 2 ^ 7 + ∑ j ∈ range 7, dK m j ^ 2 ^ (7 - j))).bind fun c =>
  send 508 fun m => let A := fun d => mle c.1 fun j => C.cj ga τ o (rev3 j) d
  check (A 0 ≠ 0) <| chalL (8 + X + 64) (s.ch 8) fun z =>
  (roundsL (2 + X + 64) (s.ch 2) (fun _ => 6) (fun _ v m r => cub v (dK m) r) n []
    (∑ d ∈ range 256, C.lag 8 z d * if d < 255 then LC.bv A c.2 (dK m) d else ∑ e ∈ range 255, LC.bv A c.2 (dK m) e)).bind fun r =>
  send 6 fun m => check (r.2 = (∑ j ∈ range 8, eqT c.1 j * tenE (rev3 j) Wt r.1) * (dK m 0 * dK m 1 + dK m 2)) (.ret (z, r.1, dK m))
/-- a pending claim: value, form, conjugates of the weight, public part -/
structure ClX (K : Type) where
  v : K
  U : Ev K
  w : ℕ → Ev K
  pb : Ev K
def ClX.Rep (nJ : ℕ) (x : ClX K) (v : K) (U w pb : ℕ → K) : Prop := x.v = v ∧ Ext 11 x.U U ∧ (∀ j, Ext nJ (x.w j) fun J => w J ^ 2 ^ j) ∧ Ext 11 x.pb pb
/-- evaluators of the layers: the deferred values NC, NW, NU and the block weights -/
structure SysE (K : Type) where
  C : ℕ → K → List K → K → List K → K
  W : ℕ → K → List K → List K → (ℕ → K) → K
  U : ℕ → K → List K → Ev K
  w : ℕ → K → List K → List K → ℕ → Ev K
def wtP (r q : List K) (sx th : K) : List (K × K) := eqP r ++ (eqP q ++ (1, sx) :: [32, 16, 8, 4, 2, 1].map fun i => (1, th ^ i))
def slotX (ns : ℕ → ℕ) (e : SysE K) (l : ℕ) (a : K × List K × List K × K × K) (v : K) : IP Msg Cell (ClX K) :=
  (qr dK s X (ns l) v).bind fun b => .ret ⟨b.2, fun r => e.U l a.2.2.2.1 a.2.2.1 (b.1 ++ r), e.w l a.1 a.2.1 b.1, fun _ => 0⟩
def frontX (C : LC K) (ne : ℕ) (e : SysE K) (l : ℕ) (τ o : ℕ → K) (Wt : List (K × K)) (v : K) : IP Msg Cell (K × List K × List K × K × K) :=
  (coreX dK s X C (ne + 13) τ o Wt v).bind fun a => chalL (2 + X + 64) (s.ch 2) fun al =>
    .ret (a.1, a.2.1.take ne, a.2.1.drop ne, al, a.2.2 2 + al * (a.2.2 0 + al * a.2.2 1) + e.C l al (a.2.1.drop ne) a.1 (a.2.1.take ne))
def layersX (C : LC K) (ne : ℕ) (ns : ℕ → ℕ) (e : SysE K) : ℕ → (τ o : ℕ → K) → List (K × K) → K → IP Msg Cell (ℕ → ClX K)
  | 0, τ, o, Wt, v => (frontX dK s X C ne e 0 τ o Wt v).bind fun a => (slotX dK s X ns e 0 a a.2.2.2.2).bind fun c => .ret fun _ => c
  | l + 1, τ, o, Wt, v => (frontX dK s X C ne e (l + 1) τ o Wt v).bind fun a => send 2 fun m => (qr dK s X 7 (dK m 0)).bind fun q =>
      send 128 fun b => check (q.2 = e.W (l + 1) a.2.2.2.1 a.2.2.1 q.1 (dK b)) <| (slotX dK s X ns e (l + 1) a (a.2.2.2.2 + dK m 0)).bind fun c =>
      check (1 + q.1.getD 6 0 ≠ 0) <| chalL (6 + X + 64) (s.ch 6) fun th =>
      (layersX C ne ns e l C.RV (C.lag 7 a.1) (wtP a.2.1 (q.1.take 6) (q.1.getD 6 0 / (1 + q.1.getD 6 0)) th) ((∑ z ∈ range 64, th ^ z * dK b z) / (1 + q.1.getD 6 0))).bind
        fun o => .ret fun j => if j = l + 1 then c else o j
def runX (C : LC K) (ne : ℕ) (ns : ℕ → ℕ) (e : SysE K) (top : Cell → Option (Sys.Top K ne)) (n : ℕ) : IP Msg Cell (ℕ → ClX K) :=
  chalL (8 + X + 64 * (17 + ne)) top fun c => layersX dK s X C ne ns e n (eqT (List.ofFn c.2.2.2.1)) (eqT (List.ofFn c.2.2.2.2))
    (wtP (List.ofFn c.2.2.1) (List.ofFn c.2.1) (c.1 ^ 64) c.1) 0
/-- evaluators of a lane: row weights, the program table TP, block weights, public words; tables and slot weights of the claims -/
structure SlotE (K : Type) where
  om : List K → Ev K
  F : List K → List K → List K → Ev K
  w : List K → List K → ℕ → Ev K
  pb : List K → List K → Ev K
  Tb : ℕ → Ev K
  kt : List K → List K → ℕ → Ev K
def tailX (n no : ℕ) (e : SlotE K) (ν rp : List K) (κ : Ev K) (v : K) : IP Msg Cell (ClX K) :=
  (roundsL (2 + X + 64) (s.ch 2) (fun _ => 6) (fun _ v m r => cub v (dK m) r) n [] v).bind fun r => send 8 fun m =>
  check (r.2 = e.om ν r.1 * (dK m 0 * dK m 1 + dK m 2) + κ r.1 * dK m 3) <| chalL (1 + X + 128) (s.chv 1 2) fun t =>
  (qr dK s X no (∑ k ∈ range (2 ^ 2), eqT (List.ofFn t) k * dK m k)).bind fun c => .ret ⟨c.2, e.F (List.ofFn t) r.1 c.1, e.w c.1 rp, e.pb c.1 rp⟩
def klaneX (ln n no : ℕ) (e : SlotE K) (A : Clms K) (c0 : Cell → Option ((Fin A.kv → K) × (Fin ln → K))) (c1 : Cell → Option ((Fin n → K) × K)) : IP Msg Cell (ClX K) :=
  chalL (4 + X + 64 * (A.kv + ln)) c0 fun c => send 2 fun V => (qr dK s X (A.off 8) (dK V 0)).bind fun a => chalL (5 + X + 64 * (n + 1)) c1 fun k =>
  (roundsL (3 + X + 64) (s.ch 3) (fun _ => 16) (fun rs v m x => v + (List.ofFn c.2).getD rs.length 0 * ∑ j ∈ range 8, dK m j + ∑ j ∈ range 8, dK m j * x ^ (j + 1)) ln []
    (a.2 + k.2 * dK V 0)).bind fun r => send (2 * (A.nf + 2)) fun f =>
  check (r.2 = ∑ i ∈ range (2 ^ A.kv), eqT (List.ofFn c.1) i * (e.Tb i a.1 * ∏ g ∈ range 8, (A.fa i g).elim (eqT (A.chunk a.1 g) 0) (dK f)) + k.2 * dK f A.nf
    + k.2 ^ 2 * dK f (A.nf + 1)) <| chalL (A.gbe + X + 64) (s.ch A.gbe) fun be =>
  tailX dK s X n no e (List.ofFn k.1) r.1 (fun p => ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * e.kt (List.ofFn c.1) a.1 m p)
    (∑ m ∈ range (A.nf + 1), be ^ (m + 1) * dK f m + dK f (A.nf + 1))
def plainX (ln n no : ℕ) (e : SlotE K) (cg : Cell → Option ((Fin n → K) × (Fin ln → K))) : IP Msg Cell (ClX K) :=
  chalL (5 + X + 64 * (n + ln)) cg fun c => (roundsL (1 + X + 64) (s.ch 1) (fun _ => 4)
    (fun rs v m r => v + (List.ofFn c.2).getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1)) ln [] 0).bind fun r =>
    tailX dK s X n no e (List.ofFn c.1) r.1 (fun _ => 0) r.2
section Leaf
variable {E : Type} [Field E] [DecidableEq E] (dE : Msg → ℕ → E) (se : ESrc E Cell) (B : Bridge K E)
def accX (A : Acc E) (ln : ℕ) : IP Msg Cell (AccOut E) :=
  chalL (64 * ((3 * ln + 4) / 2)) (se.cv ln) fun c => send 4 fun vv => (roundsL 128 se.c1 (fun _ => 6) (fun _ v m r => quad v (dE m 0) (dE m 1) r) A.nr [] (dE vv 0)).bind fun a =>
  send 4 fun T => chalL 128 se.c1 fun κ => (roundsL 128 se.c1 (fun _ => (3 * A.dg + 1) / 2 * 2)
    (fun rs v m x => v + (List.ofFn c.2).getD rs.length 0 * ∑ j ∈ range A.dg, dE m j + ∑ j ∈ range A.dg, dE m j * x ^ (j + 1)) ln []
    (a.2 + κ * dE vv 0)).bind fun r => send ((3 * A.nf + 4) / 2 * 2) fun tb => chalL 128 se.c1 fun be => check (r.2 = A.Q a.1 c.1 (dE T 0) κ (dE tb)) <|
  .ret ⟨a.1, r.1, dE T 0, ∑ m ∈ range (A.nf + 1), be ^ m * (dE tb m + A.fs a.1 m), fun i => ∑ m ∈ range (A.nf + 1), be ^ m * A.fc a.1 c.1 m i⟩
/-- Γ lam a k = extension of j ↦ psi (eq(a, j) Y^k) -/
def leafX (ln n no : ℕ) (e : SlotE K) (Γ : K → List E → ℕ → Ev K) (A : Acc E) (xs : ℕ → ℕ → ℕ) (cg : Cell → Option ((Fin n → K) × (Fin ln → K))) :
    IP Msg Cell (ClX K × List E × E) :=
  (accX dE se A ln).bind fun o => chalL (1 + X + 64) (s.ch 1) fun lam => chalL (5 + X + 64 * (n + ln)) cg fun c =>
  (roundsL (1 + X + 64) (s.ch 1) (fun _ => 8) (fun rs v m r => (v.1 + (List.ofFn c.2).getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1),
    quad v.2 (dK m 2) (dK m 3) r)) ln [] (0, B.psi lam o.FB)).bind fun r => send 6 fun y =>
  check (r.2.2 = ∑ k ∈ range 3, Γ lam o.rp k r.1 * dK y k) <| chalL (X + 192) (s.chv 0 3) fun t =>
  (tailX dK s X n no e (List.ofFn c.1) r.1 (fun p => ∑ i ∈ range A.nx, let x := o.CO i; ∑ k ∈ range 3, (∑ j : Fin 3, t j * B.co j (x * B.Y ^ k)) * eqT p (xs i k))
    (r.2.1 + ∑ j, t j * dK y j)).bind fun g => .ret (g, o.a, o.T)
def bridgeX (cb : Cell → Option (K × K)) (nl nb : ℕ) (TE : ℕ → Ev K) (wB : ℕ → K → List E → Ev K) (d : ℕ → List E × E) : IP Msg Cell Unit :=
  chalL (2 + X + 128) cb fun c => (qr dK s X nb (∑ l ∈ range nl, c.2 ^ l * B.psi c.1 (d l).2)).bind fun r =>
  check (r.2 = ∑ l ∈ range nl, c.2 ^ l * (wB l c.1 (d l).1 r.1 * TE l r.1)) (.ret ())
def lanesX (f : ℕ → IP Msg Cell (ClX K × List E × E)) : ℕ → IP Msg Cell (ℕ → ClX K × List E × E)
  | 0 => .ret fun _ => (⟨0, fun _ => 0, fun _ _ => 0, fun _ => 0⟩, [], 0)
  | l + 1 => (lanesX f l).bind fun g => (f l).bind fun o => .ret fun j => if j = l then o else g j
end Leaf
def batchX (xg xc : List K → List K) (TF : ℕ → K) (n : ℕ) (P : ℕ → ClX K) : IP Msg Cell (Ev K × K) :=
  chalL (3 + X + 64) (s.ch 3) fun mu => (qr dK s X 11 (∑ c ∈ range n, mu ^ c * (P c).v)).bind fun r => send (2 * n) fun a =>
  check (r.2 = ∑ k ∈ range n, mu ^ k * ((P k).U r.1 * (dK a k + (P k).pb r.1))) <| chalL (3 + X + 64) (s.ch 3) fun nu => send 64 fun m =>
  check (∑ k ∈ range n, nu ^ k * dK a k = ∑ c ∈ range 32, eqT (xc r.1) c * dK m c) <| chalL (X + 64 * 32) (s.chv 0 32) fun sg =>
  .ret (fun p => ∑ j, sg j * ((∑ k ∈ range n, (nu ^ k) ^ 2 ^ (j : ℕ) * (P k).w j (p.drop 6)) * tenE j (eqP (xg r.1)) (p.take 6)),
    ∑ j, sg j * ∑ c ∈ range 32, TF c * dK m c ^ 2 ^ (j : ℕ))
/-- a level with its labels and the extension of a column weight -/
structure LvX (K Cell S : Type) extends Lv K Cell S where
  (lp lf lq : ℕ)
  ge : ℕ → Ev K
namespace LvX
variable (L : LvX K Cell S)
def comX (k : Pd K → IOP Msg Cell S α) : IOP Msg Cell S α :=
  .commit 0 (if L.np = 0 then k ⟨fun _ => [], 0, 0⟩ else (chalL L.lp L.pin fun η => send (4 * L.np) fun m => .ret ⟨L.eta η, dK m, sh L.np (dK m)⟩).andThen k)
def foldX (P : Pd K) (v : K) : IP Msg Cell (List K × K × (ℕ → K)) :=
  roundsL L.lf L.fch (fun i => if i = 0 then 4 else 4 + 2 * L.np) (fun rs s m r => (quad s.1 (dK m 0) (dK m 1) r,
    fun p => s.2 p + (r - (P.eta p).getD rs.length 0) * (if rs = [] then P.de p else dK m (2 + p)))) L.R [] (v, P.al)
def qryX (l : ℕ) (P : Pd K) (zs : List K) (A : Ev K) (v : K) (al : ℕ → K) (k : Ev K → K → IOP Msg Cell S α) : IOP Msg Cell S α :=
  (chalL L.lq L.qch .ret).andThen fun w => let xs := L.ps w.1; L.reads l xs fun cs =>
    k (fun r => A (zs ++ r) + ∑ j, w.2 j * if (j : ℕ) < L.np then tenE 0 (eqP ((P.eta j).drop L.R)) r else (xs[j - L.np]?.map fun x : Fin L.c.n => L.ge x r).getD 0)
      (v + ∑ j, w.2 j * L.vl zs al cs j)
end LvX
def opnX : List (LvX K Cell S) → LvX K Cell S → ℕ → ℕ → Pd K → Ev K → K → IOP Msg Cell S (List (List K) × (ℕ → K))
  | [], L, l, _, P, A, v => (L.foldX dK P v).andThen fun a => .send (2 * L.c.k) fun m => L.qryX l P a.1 A a.2.1 a.2.2 fun A v =>
      ((qr dK s X L.nv v).bind fun b => check (b.2 = A b.1 * mleX b.1 (trunc L.c.k (dK m))) (.ret ())).andThen fun _ => .ret ([a.1], trunc L.c.k (dK m))
  | L' :: r, L, l, n, P, A, v => (L.foldX dK P v).andThen fun a => L'.comX dK fun P' =>
      L.qryX l P a.1 A a.2.1 a.2.2 fun A v => (opnX r L' n (n + 1) P' A v).bind fun o => .ret (a.1 :: o.1, o.2)
/-- The verifier of the node; lag = words absorbed after the pins and not read -/
def VX (C : LC K) (ne : ℕ) (ns : ℕ → ℕ) (e : SysE K) (top : Cell → Option (Sys.Top K ne)) (dp nl lag : ℕ) (xg xc : List K → List K) (TF : ℕ → K)
    (L0 : LvX K Cell S) (Ls : List (LvX K Cell S)) (mid : S → IP Msg Cell (ℕ → ClX K)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  L0.comX dK fun P => .send lag fun _ => (runX dK s X C ne ns e top dp).andThen fun c => .commit 1 <| .read 1 0 fun x => ((mid x).bind fun g =>
    batchX dK s X xg xc TF (nl + (dp + 1)) fun k => if k < nl then g k else c (k - nl)).andThen fun b =>
    (opnX dK s X Ls L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
end TowerProofs
