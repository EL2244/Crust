import SignerRow.RowSigner
import SignerRow.RecordRows
import SignerRow.RelationToRows
/-! THE DEVICE: its mask map, its public calls, call bounds, and that this signer meets the device conditions. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding PT SlotPrograms CompiledCircuits.BlakeRowVerifier TowerField
open CompiledCircuits (dg)
open LedgerRules.ChainCircuits (W4 encW decW tagCv hashT)
attribute [local irreducible] instFintypeQ fK fD
variable {α β ι : Type} (c : Par)
abbrev OmS (s : Sh) (Q : Type) := (((((((Fin s.NS → Q) × (Fin 54 → Q)) × Q) × (Fin (2 * s.LR) → Q)) × Q) × (Fin (s.w + 1) → Fin (s.t + 1) → Q)) × (Fin s.K0 → Q)) × (Fin (s.K0 + s.r) → Q)
def zb : ℕ := (c.s.NS + 7) / 8 * 8
def cf (i x : ℕ) : ℕ := zb c + 1024 * (i / 4) + 4 * x + i % 4
/-- masks and columns: symbol j is σ j, coefficient x of row i is element i % 4 of block zb / 4 + 256 (i / 4) + x; places that the prover does not read lie above -/
def decS (σ : ℕ → α) : OmS c.s α := let s := c.s; (((((((fun j => σ (if c.P.NW / 2 < j ∧ j + 2 * s.LR + 63 ≤ s.NS then j else zb c + 2048 + j), fun i => σ (s.NS - 1 - (1 + 2 * s.LR + i))), σ (c.P.NW / 2)),
  fun i => σ (s.NS - 1 - (1 + i))), σ (s.NS - 1)), fun i x => σ (cf c i x)), fun x => σ (cf c (s.w + 1) x)), fun x => σ (cf c (s.w + 2) x))
def nM : ℕ := (zb c + 2048 + c.s.NS) / 4
/-- word n of the stream of mask blocks -/
def wS {M} (g : Fin (M + 1) → Out) (n : ℕ) : K := (ol (g (.ofNat _ (n / 8)))).getD (n % 8) 0
noncomputable def decB (g : Fin (nM c + 1) → Out) : Om c := decS c (sym (wS g))
def ask1 (z : In) : OP In Ent Cell := .ask z fun x => .ret x.2
instance (b y) : Decidable (gr b y) := inferInstanceAs (Decidable (_ = _))
/-- nonces i .. i + n: the first answer with b zero bits, else the last -/
def srch (z : ℕ → In) (b : ℕ) : ℕ → ℕ → OP In Ent Cell
  | 0, i => ask1 (z i)
  | n + 1, i => (ask1 (z i)).bind fun y => if gr b y then .ret y else srch z b n (i + 1)
def stp (d : Leaf.Dg) (l : List K) (i z n : ℕ) : In := pnt 1 z n d (dg l (8 * i), dg l (8 * i + 4))
/-- blocks i .. i + r of the words l, in steps z, z + 1, ..; the last is ground, 2^(b + 7) nonces at most -/
def absorb (l : List K) (b : ℕ) : ℕ → ℕ → ℕ → Leaf.Dg → OP In Ent Cell
  | 0, i, z, d => srch (stp d l i z) b (2 ^ (b + 7) - 1) 0
  | r + 1, i, z, d => (ask1 (stp d l i z 0)).bind fun y => absorb l b r (i + 1) (z + 1) y.1.1
def askN (p : ℕ → In) : List ℕ → OP In Ent (ℕ → Out)
  | [] => .ret default
  | i :: l => .ask (p i) fun e => (askN p l).bind fun g => .ret (Function.update g i e.2.1)
theorem askN_eq (p) : ∀ l, askN p l = askL p l
  | [] => rfl
  | _ :: l => by rw [askN, askL, askN_eq p l]; congr!
/-- the digests of level k under the key D -/
def lev (D : Leaf.Dg) (h : ℕ → Leaf.Dg) : ℕ → OP In Ent (ℕ → Leaf.Dg)
  | 0 => .ret h
  | k + 1 => (lev D h k).bind fun g => (askN (fun i => pnt 3 (k + 1) i D (g (2 * i), g (2 * i + 1))) (List.range (c.s.t * 2 ^ (c.s.d - (k + 1))))).bind fun a => .ret fun i => (a i).1
def nbs (v : List (List K)) : ℕ := (v.map (nb ·.length)).sum
/-- THE PUBLIC CALLS on words: head (label, u), nodes, tops; then one ground message a round. A call shows its squeezes -/
def coW (x : List K) (h : ℕ → Leaf.Dg) (v : List (List K)) (y : Cell) : OP In Ent Cell :=
  if v = [] then (ask1 (stp (dg c.DK 0) x 0 0 0)).bind fun y => (lev c y.1.1 h c.s.d).bind fun g => absorb ((List.range c.s.t).flatMap fun i => (g i).l) 0 (c.nc - 1) 0 1 y.1.1
  else if v.length % 2 = 1 then .ret y else let m := v.getD (v.length - 2) []; absorb m (c.fr.getD (v.length / 2 - 1) default).2 (nb m.length - 1) 0 (1 + c.nc + nbs (v.take (v.length - 2))) y.1.1
noncomputable def coB (x : List K) (h : Cl c → Leaf.Dg) (v : List (List Q)) : Cell → OP In Ent Cell := coW c x (fun i => if l : i < _ then h ⟨i, l⟩ else default) (v.map enc)
/-- a request: the label, the coin al, nu -/
structure Req where
  (f al : W4)
  nu : Leaf.Dg
variable (net : UInt64) (chw : W4) (m : ℕ)
def tkB (a : Leaf.Dg × Leaf.Dg) : Leaf.Dg := encW (hashT net chw 201 [decW a.1, decW a.2])
/-- THE SIGNER: the program c.P under the label f, u = H_202(al, tk) -/
noncomputable def signerB : Dev c (Leaf.Dg × Leaf.Dg) Leaf.Dg Req (nM c) :=
  ⟨tkB net chw, (encW ·.f), fun e r => (encW (hashT net chw 202 [r.al, decW e])).l, fun a r => c.P.traceB m (tagCv net chw 201) (tagCv net chw 202) (decW a.1) (decW a.2) r.al, (·.nu), decB c, coB c⟩
/-- THE TEST of the device's side -/
def okD : Bool := (c.ok && c.hz) && (c.P.checkB m (tagCv net chw 201) (tagCv net chw 202) && c.P.fullB m (tagCv net chw 201) (tagCv net chw 202))
/-- private calls, and all calls, of one run -/
def priv : ℕ := nM c + 1 + 2 * (c.s.t * 2 ^ c.s.d)
def all : ℕ := (33 + c.s.LR) * (2 ^ (max c.s.gq (c.s.x + 3) + 7) + 31) + (c.s.d * (c.s.t * 2 ^ c.s.d) + c.nc + 129) + priv c
variable {c net chw m}
theorem decS_onto (o : c.ok = true) (z : c.hz = true) (ω : OmS c.s Q) : ∃ σ : ℕ → Q, ∀ τ : ℕ → Q, (∀ n < zb c + 2048 + c.s.NS, τ n = σ n) → decS c τ = ω := by
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, x⟩, d⟩, e⟩, f⟩, g⟩, h⟩ := ω
  have z := (of_decide_eq_true z).2; have y : c.s.NS ≤ zb c := by unfold zb; omega
  have k : c.s.K0 = c.s.t + 1 + c.s.m := rfl; have o := (Par.el o).1.2.2.2.2.2.1
  refine ⟨fun n => if zb c + 2048 ≤ n then ex a (n - (zb c + 2048)) else if zb c ≤ n then (let i := (n - zb c) / 1024 * 4 + (n - zb c) % 4; let j := (n - zb c) % 1024 / 4; if i ≤ c.s.w then ex (fun i => ex (f i) j) i else if i = c.s.w + 1 then ex g j else ex h j) else
    if n = c.P.NW / 2 then x else if n = c.s.NS - 1 then e else if c.s.NS - 1 - n ≤ 2 * c.s.LR then ex d (c.s.NS - 2 - n) else if c.s.NS - 1 - n ≤ 2 * c.s.LR + 61 then ex b (c.s.NS - 2 - 2 * c.s.LR - n) else ex a n, fun τ t => ?_⟩
  simp only [decS, cf, Prod.mk.injEq, funext_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨fun ⟨i, l⟩ => ?_, fun ⟨i, l⟩ => ?_⟩, ?_⟩, fun ⟨i, l⟩ => ?_⟩, ?_⟩, fun ⟨i, l⟩ ⟨j, m⟩ => ?_⟩, fun ⟨i, l⟩ => ?_⟩, fun ⟨i, l⟩ => ?_⟩
  on_goal 1 => split
  all_goals try dsimp only at *
  all_goals rw [t _ (by omega)]; split_ifs <;> first | omega | rfl | exact (congrArg _ (by omega)).trans (ex_lt _ l) | skip
  rw [show (zb c + 1024 * (i / 4) + 4 * j + i % 4 - zb c) / 1024 * 4 + (zb c + 1024 * (i / 4) + 4 * j + i % 4 - zb c) % 4 = i by omega, show (zb c + 1024 * (i / 4) + 4 * j + i % 4 - zb c) % 1024 / 4 = j by omega, ex_lt _ l, ex_lt _ m]
theorem unif_inv {A U : Type} [Fintype A] [Fintype U] [AddGroup U] {φ : A → U} (h : ∀ d, ∃ e : A → A, e.Involutive ∧ ∀ a, φ (e a) = φ a + d) : Unif φ := fun u => by
  rw [← card_univ (α := A), card_eq_sum_card_fiberwise (f := φ) (s := univ) (t := univ) fun _ _ => mem_univ _, sum_congr rfl (g := fun _ => #{a | φ a = u}) fun v _ => ?_]; · simp [mul_comm]
  obtain ⟨e, i, s⟩ := h (-v + u)
  exact card_equiv i.toPerm fun a => by simp only [mem_filter, mem_univ, true_and, Function.Involutive.coe_toPerm, s, ← add_assoc, add_eq_right, add_neg_eq_zero]
theorem sym_xor (f g : ℕ → K) : sym (fun n => f n ^^^ g n) = sym f + sym g := funext fun _ => val_xor (_, _) (_, _)
theorem decS_add (σ τ : ℕ → Q) : decS c (σ + τ) = decS c σ + decS c τ := rfl
attribute [local irreducible] CompiledCircuits.BlakeRowVerifier.val decS in
/-- uniform answers give uniform masks -/
theorem decB_unif (o : c.ok = true) (z : c.hz = true) : Unif (decB c) := unif_inv fun d => by
  obtain ⟨σ, h⟩ := decS_onto o z d
  choose u e using val_onto
  let k := fun n => if n % 2 = 0 then (u (σ (n / 2))).1 else (u (σ (n / 2))).2
  let x := fun (y : Leaf.Dg) n => (⟨y.a ^^^ k n, y.b ^^^ k (n + 1), y.c ^^^ k (n + 2), y.d ^^^ k (n + 3)⟩ : Leaf.Dg)
  refine ⟨fun g i => (x (g i).1 (8 * i), x (g i).2 (8 * i + 4)), fun g => by simp only [x, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero], fun g => ?_⟩
  rw [← h (sym fun n => k (8 * (n / 8 % (nM c + 1)) + n % 8)) fun n l => ?_]
  · refine (congrArg (decS c) (.trans (congrArg sym (funext fun n => ?_)) (sym_xor ..))).trans (decS_add ..)
    have : n % 8 < 8 := Nat.mod_lt _ (by omega)
    rw [wS, wS]; generalize n % 8 = j at this ⊢; interval_cases j <;> rfl
  rw [sym, Nat.mod_eq_of_lt (show 2 * n / 8 < nM c + 1 by unfold nM; omega), Nat.mod_eq_of_lt (show (2 * n + 1) / 8 < nM c + 1 by unfold nM; omega), Nat.div_add_mod, Nat.div_add_mod]
  simp only [k]; rw [if_pos (by omega), if_neg (by omega), show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega, e]
/-- all points that p may ask have φ; at most n on a branch -/
inductive Only (φ : In → Prop) : OP In Ent α → ℕ → Prop
  | ret {a n} : Only φ (.ret a) n
  | ask {z k n} : φ z → (∀ x, Only φ (k x) n) → Only φ (.ask z k) (n + 1)
namespace Only
variable {φ ψ : In → Prop} {p : OP In Ent α} {n m : ℕ}
theorem mono (h : Only φ p n) (i : ∀ z, φ z → ψ z) : ∀ {m}, n ≤ m → Only ψ p m := by
  induction h with
  | ret => exact fun _ => .ret
  | ask a _ ih => rintro (_ | _) l; omega; exact .ask (i _ a) fun x => ih x (by omega)
theorem bind {f : α → OP In Ent β} (h : Only φ p n) (k : ∀ a, Only φ (f a) m) : Only φ (p.bind f) (m + n) := by
  induction h with
  | ret => exact (k _).mono (fun _ => id) (by omega)
  | ask a _ ih => exact .ask a ih
theorem pub (h : Only φ p n) (i : ∀ z, φ z → ¬ (kind z = 2 ∨ kind z = 5)) : Pub p := by induction h; exacts [.ret, .ask (i _ ‹_›) ‹_›]
theorem len (h : Only φ p n) (f) : (p.calls f).length ≤ n := by
  induction h with
  | ret => exact Nat.zero_le _
  | ask _ _ ih => exact Nat.succ_le_succ (ih _)
theorem log {f} (h : Only (kind · = 1) p n) : ∀ D, ∀ x ∈ ro.log f p D, x ∈ D ∨ kind x.1 ≠ 3 := by
  induction h with
  | ret => exact fun _ _ => .inl
  | @ask z _ _ a _ ih => exact fun D x m => (ih _ _ x m).elim (fun m => (mem_insert.1 m).symm.imp_right fun y => by rw [y]; exact fun x => absurd (a.symm.trans x) (by omega)) .inr
theorem askL {ι} {p : ι → In} : ∀ l, (∀ i ∈ l, φ (p i)) → Only φ (askL p l) l.length
  | [], _ => .ret
  | _ :: l, h => .ask (h _ (.head _)) fun _ => ((askL l fun i m => h i (.tail _ m)).bind (m := 0) fun _ => .ret).mono (fun _ => id) (by omega)
theorem askN {p} (l) (h : ∀ i ∈ l, φ (p i)) : Only φ (askN p l) l.length := askN_eq p l ▸ askL l h
end Only
theorem absorb_only (l b) : ∀ r i z d, Only (kind · = 1) (absorb l b r i z d) (2 ^ (b + 7) + r)
  | 0, i, z, d => by
    have : ∀ n j, Only (kind · = 1) (srch (stp d l i z) b n j) (n + 1) := fun n => by
      induction n with
      | zero => exact fun _ => .ask (pnt_tag (by omega) ..).2 fun _ => .ret
      | succ n ih => exact fun _ => .ask (pnt_tag (by omega) ..).2 fun _ => by show Only _ (ite _ _ _) _; split; exacts [.ret, ih _]
    exact (this _ _).mono (fun _ => id) (by have := Nat.two_pow_pos (b + 7); omega)
  | r + 1, _, _, _ => .ask (pnt_tag (by omega) ..).2 fun _ => absorb_only l b r ..
theorem lev_only (D h) : ∀ k, Only (kind · = 3) (lev c D h k) (k * (c.s.t * 2 ^ c.s.d))
  | 0 => .ret
  | k + 1 => ((lev_only D h k).bind fun _ => (Only.askN _ fun _ _ => (pnt_tag (by omega) ..).2).bind (m := 0) fun _ => .ret).mono (fun _ => id) (by
    have := Nat.mul_le_mul_left c.s.t (Nat.pow_le_pow_right two_pos (Nat.sub_le c.s.d (k + 1))); rw [List.length_range, Nat.succ_mul k]; omega)
theorem co_nil (x h y) : Only (fun z => kind z = 1 ∨ kind z = 3) (coB c x h [] y) (c.s.d * (c.s.t * 2 ^ c.s.d) + c.nc + 129) :=
  .ask (.inl (pnt_tag (by omega) ..).2) fun _ => (((lev_only ..).mono (fun _ => .inr) le_rfl).bind fun _ => (absorb_only ..).mono (fun _ => .inl) le_rfl).mono (fun _ => id) (by omega)
theorem co_ne (x h) {v} (n : v ≠ []) (y) : ∃ k, Only (kind · = 1) (coB c x h v y) k := by rw [coB, coW, if_neg (by simpa)]; split; exacts [⟨0, .ret⟩, ⟨_, absorb_only ..⟩]
theorem co_calls (x h) : Calls (coB c x h) :=
  ⟨fun v y => if n : v = [] then n ▸ (co_nil ..).pub (by omega) else (co_ne _ _ n y).choose_spec.pub (by omega), fun _ _ n y D x m => ((co_ne _ _ n y).choose_spec.log D x m).imp_right .inl⟩
/-- message, nonce, coin in turn; the lengths of the messages -/
inductive Trn : PT Q Cell β → List ℕ → Prop
  | abort {l} : Trn .abort l
  | last {m q} : Trn (.send m (.ret q)) []
  | msg {m k l} : (∀ c, Trn (k c) l) → Trn (.send m (.send [] (.coin k))) (m.length :: l)
theorem Trn.ch {m L l} {f : Cell → Option α} {k : _ → PT Q Cell β} (a : m.length = L) (h : ∀ c, Trn (k c) l) : Trn (.send m (chal f k)) (L :: l) := a ▸ .msg fun y => by cases f y; exacts [.abort, h _]
theorem Trn.test {c l} {k : PT Q Cell β} (h : Trn k l) : Trn (check c k) l := by unfold PT.check; split; exacts [h, .abort]
theorem Trn.rP {L l st} {M : List Q → ℕ → Q} {f : Cell → Option Q} {k : _ → PT Q Cell β} (h : ∀ a, Trn (k a) l) : ∀ n rs v, Trn ((rP f st (fun rs => vec L (M rs)) n rs v).bind k) (.replicate n L ++ l)
  | 0, _, _ => h _
  | n + 1, rs, _ => cast (congrArg (Trn _ <| · :: _) (by simp [vec] : (vec L (M rs)).length = L)) (.msg fun y => by beta_reduce; cases f y; exacts [.abort, Trn.rP h n _ _])
theorem gp_trn (x) (M : Ms (CC c x)) : ∃ p, (FF c x).gp M = .coin p ∧ ∀ y, Trn (p y) (c.fr.map (·.1)) := have v : ∀ {n f}, (vec (K := Q) n f).length = n := by simp [vec]
  ⟨_, rfl, fun _ => (show (c.s.K0 + c.s.r) :: (.replicate 9 2 ++ (.replicate 6 2 ++ 2 :: (.replicate 7 2 ++ (.replicate 7 1 ++ (.replicate c.s.LR 2 ++ [3, c.s.K0]))))) = c.fr.map (·.1) by simp [Par.fr, Par.K1]) ▸
    .ch v fun _ => .rP (fun _ => .rP (fun _ => .ch v fun _ => .rP (fun _ => .rP (fun _ => .rP (fun _ => .test (.ch v fun _ => .test (.ch v fun _ => .last))) ..) ..) ..) ..) ..⟩
theorem fr_le (o : c.ok = true) : (∀ n ∈ c.fr, (0 < n.1 ∧ n.1 ≤ 128) ∧ n.2 ≤ max c.s.gq (c.s.x + 3)) ∧ c.fr.length = 33 + c.s.LR := by
  have := (Par.el o).1; have : c.s.K0 = c.s.t + 1 + c.s.m := rfl
  simp only [Par.fr, Par.K1, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate, List.length_cons, List.length_append, List.length_replicate, List.length_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega
theorem enc_len (m) : (enc m).length = 2 * m.length := by simp [enc, mul_comm]
theorem co_msg (x h) {H : List (List Q)} (a : H.length % 2 = 0) (m y) : coB c x h (H ++ [m]) y = .ret y ∧
    coB c x h (H ++ [m] ++ [[]]) y = absorb (enc m) (c.fr.getD (H.length / 2) default).2 (nb (2 * m.length) - 1) 0 (1 + c.nc + nbs (H.map enc)) y.1.1 := by
  refine ⟨by rw [coB, coW, if_neg (by simp), if_pos (by simp; omega)], ?_⟩
  rw [coB, coW, if_neg (by simp), if_neg (by simp; omega)]; simp [enc_len]
theorem plO_only (o : c.ok = true) {x h L} {p : PT Q Cell β} (sh : Trn p L) : ∀ H y, (∀ n ∈ L, n ≤ 128) → H.length % 2 = 0 → Only (kind · = 1) (plO (coB c x h) p H y) (L.length * (2 ^ (max c.s.gq (c.s.x + 3) + 7) + 31)) := by
  induction sh with
  | abort => exact fun _ _ _ _ => .ret
  | last => intro H y _ a; rw [plO, (co_msg x h a ..).1]; exact .ret
  | @msg m _ _ _ ih =>
    intro H y b a; have := b _ (.head _)
    rw [plO, (co_msg x h a ..).1, OP.bind, plO, (co_msg x h a ..).2, List.length_cons, Nat.succ_mul (List.length _)]
    refine ((absorb_only ..).mono (fun _ => id) (Nat.add_le_add (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right ?_ _)) ?_)).bind fun _ => ih _ _ _ (fun n m => b n (.tail _ m)) (by simp; omega)
    swap; unfold nb; omega
    rw [List.getD_eq_getElem?_getD]; cases e : c.fr[H.length / 2]?; exacts [Nat.zero_le _, ((fr_le o).1 _ (List.mem_of_getElem? e)).2]
section
variable {X Key Tk Rq Rl Sd : Type} {IM J : Rq → Type}
/-- at most a calls and n requests, to all devices together -/
inductive GmN.Bd : GmN ι X Rq Rl α → ℕ → ℕ → Prop
  | ret {x a n} : Bd (.ret x) a n
  | ask {z k a n} : (∀ e, Bd (k e) a n) → Bd (.ask z k) (a + 1) n
  | sign {i r k a n} : (∀ l, Bd (k l) a n) → Bd (.sign i r k) a (n + 1)
  | leak {i k a n} : (∀ x, Bd (k x) a n) → Bd (.leak i k) a n
theorem Gm.Bd.le {A : Gm Rq Rl α} {q n} (h : A.Bd q n) : ∀ {q' n'}, q ≤ q' → n ≤ n' → A.Bd q' n' := by
  induction h with
  | ret => exact fun _ _ => .ret
  | ask _ ih => rintro (_ | _) _ a b; omega; exact .ask fun e => ih e (by omega) b
  | sign _ ih => rintro _ (_ | _) a b; omega; exact .sign fun e => ih e a (by omega)
theorem Only.of {φ d q n} {p : OP In Ent β} {k : β → Gm Rq Rl α} (h : Only φ p d) (g : ∀ b, (k b).Bd q n) : (Gm.of k p).Bd (q + d) n := by
  induction h with
  | ret => exact (g _).le (by omega) le_rfl
  | ask _ _ ih => exact .ask ih
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
theorem cap_of {S : Sgn Key Rq Rl IM J Sd} {F : Key → Tk} {A : (ι → Tk) → GmN ι (Key × List Sd) Rq Rl α} {φ a n d} (h : ∀ e, (A e).Bd a n) (o : ∀ x r k, Only φ (S.run x r k) d) : S.Cap F A n (a + n * d) (a + n * d) := fun z => by
  have : ∀ x {A : GmN ι (Key × List Sd) Rq Rl α} {a n}, A.Bd a n → (∀ i t D, (S.only x i A t D).Bd (a + n * d) n) ∧ ∀ t R L D, Only (fun _ => True) (S.game x A t R L D) (a + n * d) := fun x A a n h => by
    induction h with
    | ret => exact ⟨fun _ _ _ => .ret, fun _ _ _ _ => .ret⟩
    | ask _ ih => rw [add_right_comm]; exact ⟨fun _ _ _ => .ask fun _ => (ih _).1 .., fun _ _ _ _ => .ask trivial fun _ => (ih _).2 ..⟩
    | leak _ ih => exact ⟨fun _ _ _ => by rw [Sgn.only]; split; exacts [.ret, (ih _).1 ..], fun _ _ _ _ => (ih _).2 ..⟩
    | @sign j _ _ _ _ _ ih =>
      rw [Nat.succ_mul, ← add_assoc]
      refine ⟨fun _ t _ => ?_, fun t _ _ _ => by rw [Sgn.game]; cases (t j).head?; exacts [.ret, ((o ..).mono (fun _ _ => trivial) le_rfl).bind fun _ => (ih _).2 ..]⟩
      rw [Sgn.only]; split; exact .sign fun _ => ((ih _).1 ..).le (by omega) le_rfl
      cases (t j).head?; exacts [.ret, ((o ..).of fun _ => (ih _).1 ..).le le_rfl (by omega)]
  exact ⟨fun _ e => (this _ (h e)).1 .., fun _ => ((this _ (h _)).2 ..).len _⟩
end
variable (t : okD c net chw m = true)
include t
attribute [local irreducible] Prog.ok Par.ok Prog.checkB Prog.fullB Fr.gp Fr.colH Fr.hon Fr.mask
theorem signerB_ok : (signerB c net chw m).OK := by
  simp only [okD, Bool.and_eq_true] at t; have b := (Par.el t.1.1).1; have z := of_decide_eq_true t.1.2; have : c.s.NS ≤ 6 * 64 := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨fun _ _ => full t.2.2 _ _ _ fun _ _ => rfl, decB_unif t.1.1 t.1.2, co_calls, t.1.1, t.1.2, by unfold nM zb; omega⟩
theorem run_only (a r k) : Only (fun _ => True) ((signerB c net chw m).sgn.run a r k) (all c) := by
  have o := (signerB_ok t).num.1; obtain ⟨s1, s2⟩ := fr_le o
  have z : ∀ x h M y, Only (fun _ => True) (plO (coB c x h) ((FF c x).gp (C := CC c x) M) [] y) ((33 + c.s.LR) * (2 ^ (max c.s.gq (c.s.x + 3) + 7) + 31)) := fun x h M y => by
    obtain ⟨q, eq, sh⟩ := gp_trn x M; rw [eq]; exact (plO_only o (sh y) [] y (List.forall_mem_map.2 fun n m => (s1 n m).1.2) rfl).mono (fun _ _ => trivial) (by rw [List.length_map, s2])
  rw [Sgn.run]; dsimp only [Dev.sgn, signerB, Dev.tree]
  refine ((Only.askL _ fun _ _ => trivial).bind fun g => (Only.askL _ fun _ _ => trivial).bind fun u => (Only.askL _ fun _ _ => trivial).bind fun h => (((co_nil _ _ default).mono (fun _ _ => trivial) le_rfl).bind (z _ _ _)).bind (m := 0) fun _ => .ret).mono (fun _ => id) ?_
  rw [length_toList, length_toList, card_fin, card_fin, all, priv]; omega
end TowerProofs.SqueezeOracle
