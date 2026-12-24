import DerivedMessageVariant
import ResidueFormRuns
import ClosedFormWeights
import FormatAllCoefficients
/-! The first form over typed points (role, place, round; the nonce is input; abs for long messages), with word
parsers and coin readers of the byte format, for the verifier on an expanded record (whole columns, one path a
column). Ideal oracle on points, one point a (round, nonce) with 32 words; no real hash, tags or offsets. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
abbrev DG := Fin 4 → K
abbrev OUT := Fin 32 → K
abbrev COL := (Fin 18 → K) × (Fin 5 → K)
inductive PA | sid | node (s p : ℕ) | root | abs (e : ℕ) | round (e : ℕ) deriving DecidableEq
inductive PP | sid (ws : List K) | leaf (p : ℕ) (sid : DG) (c : COL) | node (s p : ℕ) (sid l r : DG)
  | root (sid : DG) (top : List DG) | abs (e : ℕ) (st : DG) (ws : List K) | round (e x : ℕ) (st : DG) (ws : List K)
noncomputable instance : DecidableEq PP := Classical.decEq _
noncomputable instance : DecidableEq DG := Classical.decEq _
def dgP (o : OUT) : DG := fun i => o (i.castLE (by omega))
def prevA : ℕ → PA | 0 => .root | e + 1 => .round e
def fmtP (ht : ℕ) (long : ℕ → Bool) : Fmt PP PA DG OUT where
  ad | .sid _ => .sid | .leaf p _ _ => .node 0 p | .node s p _ _ _ => .node (s + 1) p | .root _ _ => .root
     | .abs e _ _ => .abs e | .round e _ _ _ => .round e
  slot
    | .leaf _ h _, .sid | .node _ _ h _ _, .sid | .root h _, .sid => some h
    | .node s p _ l r, .node s' p' => if s' = s ∧ p' / 2 = p then some (if p' % 2 = 0 then l else r) else none
    | .root _ t, .node s p => if s = ht then t[p]? else none
    | .abs e h _, a => if a = prevA e then some h else none
    | .round e _ h _, a => if a = (if long e then .abs e else prevA e) then some h else none
    | _, _ => none
  dg := dgP
  rk | .sid => 0 | .node s _ => s + 1 | .root => ht + 2 | .abs e => ht + 3 + 2 * e | .round e => ht + 4 + 2 * e
  down x a h e := by
    cases x
    case abs i _ _ => cases i <;> cases a <;> simp [prevA] at e ⊢ <;> omega
    case round i _ _ _ => cases q : long i <;> cases i <;> cases a <;> simp [prevA, q] at e ⊢ <;> omega
    all_goals cases a <;> simp at e ⊢ <;> omega
  rnd | .round e => e | _ => 0
  path | .round e => if long e then (.abs e, [prevA e]) else (prevA e, []) | a => (a, [])
def downA (p : ℕ) : ℕ → List PA | 0 => [.node 0 p] | s + 1 => .node (s + 1) (p / 2 ^ (s + 1)) :: downA p s
def lcP : PP → Option COL | .leaf _ _ c => some c | _ => none
def wsP : PP → List K | .round _ _ _ w | .abs _ _ w => w | _ => []
def wordsP (b : PP × (PA → RT PP PA OUT)) : List K := match b.1 with
  | .round e _ _ w => (match b.2 (.abs e) with | .node y _ _ => wsP y | .miss => []) ++ w
  | _ => []

/-! Words, bits, coins. -/
noncomputable def two' (w : ℕ → K) (k : ℕ) : LL := algebraMap K LL (w (2 * k)) + algebraMap K LL (w (2 * k + 1)) * AdjoinRoot.root fL
lemma two_ex (g : ℕ → LL) : ∃ w, ∀ k, two' w k = g k := by
  choose f hf using fun k => pk16_bij.2 (g k)
  refine ⟨fun i => pack fun j => ext (f (i / 2)) (8 * (i % 2) + j), fun k => (?_ : _ = pack16 (ext (f k))).trans (hf k)⟩
  simp only [two', pack16, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega, mul_zero, zero_add, mul_one]
noncomputable def bK : Module.Basis (Fin 64) (ZMod 2) K := (AdjoinRoot.powerBasis fK_irr.ne_zero).basis.reindex
  (finCongr ((AdjoinRoot.powerBasis_dim _).trans fK_deg))
/-- Bit n is the coefficient of X^n. -/
noncomputable def bit (x : K) (n : ℕ) : ZMod 2 := bK.repr x ⟨n % 64, by omega⟩
lemma bit_ex (φ : ℕ → ZMod 2) : ∃ x, ∀ n < 64, bit x n = φ n :=
  ⟨bK.equivFun.symm fun i => φ i, fun n h => by
    rw [bit, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp only [Nat.mod_eq_of_lt h]⟩
def cw (o : OUT) (i : ℕ) : K := o ⟨(if i < 2 then i else i + 2) % 32, by omega⟩
noncomputable def tb (g : ℕ) (o : OUT) : Fin (2 ^ g) := finFunctionFinEquiv fun b : Fin g => (bit (o 3) b : Fin 2)
noncomputable def rτ (w : ℕ → K) : (Fin 5 → LL) × (Fin 2 → LL) := (fun i => two' w i, fun i => two' w (5 + i))
noncomputable def rθ (w : ℕ → K) : Cube 2 ⊕ Unit → LL := Sum.elim (fun t => two' w (1 + ia t)) fun _ => two' w 5
noncomputable def rJ (l hb : ℕ) (w : ℕ → K) (i : Fin l) : Fin (2 ^ hb) :=
  finFunctionFinEquiv fun b : Fin hb => (bit (w (i / (64 / hb))) (hb * (i % (64 / hb)) + b) : Fin 2)
lemma Unif.pr {A V : Type} [Fintype A] [Fintype V] {f : A → V} (hf : Unif f) (Q : V → Prop) : pr (fun a => Q (f a)) = pr Q := by
  classical
  have : AesProofSig.pr (fun a => Q (f a)) = ∑ v, (if Q v then 1 else 0) * AesProofSig.pr (fun a => f a = v) := by
    simp only [pr_eq_sum, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]; congr 1; exact sum_congr rfl fun a _ => by simp
  simp only [this, hf _, ← sum_mul]; rw [pr_eq_sum, mul_one_div]
lemma fairW {C' C : Type} [Fintype C'] [AddCommGroup C'] [Fintype C] (g) (hg : g ≤ 64) (dec : (ℕ → K) → C') (e : C' ≃ C)
    (ha : ∀ a b, dec (a + b) = dec a + dec b) (h : ∀ c, ∃ w : ℕ → K, ∀ w', (∀ i < 30, w' i = w i) → dec w' = c) :
    Unif fun o : OUT => (tb g o, e (dec (cw o))) := by
  let f : OUT →+ (Fin g → ZMod 2) × C' := AddMonoidHom.mk' (fun o => (fun b => bit (o 3) b, dec (cw o))) fun a b =>
    Prod.ext (funext fun i => by simp [bit]) (ha (cw a) (cw b))
  refine Unif.comp (f := f) (pr_surj f fun ⟨t, c⟩ => ?_) ((finFunctionFinEquiv (m := 2)).prodCongr e)
  obtain ⟨w, hw⟩ := h c
  obtain ⟨x, hx⟩ := bit_ex fun n => if h : n < g then t ⟨n, h⟩ else 0
  refine ⟨fun i => if i.1 = 3 then x else w (if i.1 < 2 then i else i - 2), Prod.ext (funext fun b => ?_) (hw _ fun i hi => ?_)⟩
  · exact (hx b (by omega)).trans (dif_pos b.2)
  · simp only [cw]; split_ifs <;> first | omega | (congr 1; omega)
lemma two_add (a b k) : two' (a + b) k = two' a k + two' b k := by simp only [two', Pi.add_apply, map_add]; ring
lemma two_loc {w w' : ℕ → K} (h : ∀ i < 30, w' i = w i) (k) (hk : k < 15) : two' w' k = two' w k := by
  rw [two', two', h _ (by omega), h _ (by omega)]
def gb (g1 g : ℕ) (e : ℕ) : ℕ := [g1, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, g].getD e 0
def Cy (l hb g1 g : ℕ) : ℕ → Type
  | 0 => Fin (2 ^ g1) × (Fin (5 + 18 - 1) → K) | 1 => Fin (2 ^ 3) × (Fin 5 → LL) × (Fin 2 → LL) | 2 => Fin (2 ^ 3) × LL
  | 9 => Fin (2 ^ 0) × Unit | 12 => Fin (2 ^ 0) × LL × (Cube 2 ⊕ Unit → LL) | 19 => Fin (2 ^ g) × (Fin l → Fin (2 ^ hb))
  | 8 | 10 | 11 | 13 | 14 | 15 => Fin (2 ^ 0) × LL | _ => Fin (2 ^ 1) × LL
noncomputable def rdr (l hb g1 g : ℕ) : ∀ i, (OUT → Cy l hb g1 g i) ⊕ Cy l hb g1 g i
  | 0 => .inl fun o => (tb g1 o, fun i => cw o i) | 1 => .inl fun o => (tb 3 o, rτ (cw o)) | 2 => .inl fun o => (tb 3 o, two' (cw o) 0)
  | 9 => .inr (0, ()) | 12 => .inl fun o => (tb 0 o, two' (cw o) 0, rθ (cw o)) | 19 => .inl fun o => (tb g o, rJ l hb (cw o))
  | 8 | 10 | 11 | 13 | 14 | 15 => .inl fun o => (tb 0 o, two' (cw o) 0)
  | 3 | 4 | 5 | 6 | 7 | 16 | 17 | 18 | _ + 20 => .inl fun o => (tb 1 o, two' (cw o) 0)
lemma uL (g) (hg : g ≤ 64) : Unif fun o : OUT => (tb g o, two' (cw o) 0) := fairW g hg (two' · 0) (.refl _) (two_add · · 0)
  fun c => let ⟨w, h⟩ := two_ex fun _ => c; ⟨w, fun _ e => (two_loc e 0 (by omega)).trans (h 0)⟩
lemma uJ {l hb} (g) (hg : g ≤ 64) (s : (l, hb) = (15, 12) ∨ (l, hb) = (20, 10)) : Unif fun o : OUT => (tb g o, rJ l hb (cw o)) := by
  refine fairW g hg (fun w (i : Fin l) (b : Fin hb) => bit (w (i / (64 / hb))) (hb * (i % (64 / hb)) + b))
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv (m := 2)) (fun a b => by funext i j; simp [bit]) fun c => ?_
  choose w hw using fun k => bit_ex fun n =>
    if h : k * (64 / hb) + n / hb < l ∧ n % hb < hb then c ⟨_, h.1⟩ ⟨_, h.2⟩ else 0
  refine ⟨w, fun w' e => funext fun i => funext fun b => ?_⟩
  rcases s with s | s <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj s <;>
    rw [e _ (by omega), hw _ _ (by omega), dif_pos (by omega)] <;> congr 1 <;> exact Fin.ext (by simp only []; omega)
lemma rdr_fair {l hb g1 g} (h1 : g1 ≤ 64) (h2 : g ≤ 64) (s : (l, hb) = (15, 12) ∨ (l, hb) = (20, 10)) : ∀ i (I : Fintype (Cy l hb g1 g i)),
    (rdr l hb g1 g i).elim (fun f => ∀ P, pr (fun o => P (f o)) ≤ pr P) fun c0 => ∀ c, c = c0 := by
  have k : ∀ {C : Type} {J : Fintype C} {f : OUT → C}, @Unif _ _ _ J f → ∀ (I : Fintype C) P, pr (fun o => P (f o)) ≤ @pr _ I P :=
    fun {_ J _} u I P => by obtain rfl := Subsingleton.elim J I; exact (u.pr P).le
  have ia4 : ∀ t, (ia t).1 < 4 ∧ ∀ t', (ia t).1 = ia t' → t = t' := by decide +kernel
  intro i
  match i with
  | 0 => exact k (fairW g1 h1 (fun w (i : Fin (5 + 18 - 1)) => w i) (.refl _) (fun _ _ => rfl) fun c =>
      ⟨fun i => if h : i < 22 then c ⟨i, h⟩ else 0, fun _ e => funext fun i => (e _ (by omega)).trans (dif_pos i.2)⟩)
  | 1 => exact k (fairW 3 (by omega) rτ (.refl _) (fun _ _ => by simp only [rτ, two_add]; rfl) fun c => by
      obtain ⟨w, h⟩ := two_ex fun n => if h : n < 5 then c.1 ⟨n, h⟩ else c.2 ⟨(n - 5) % 2, by omega⟩
      refine ⟨w, fun _ e => Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩ <;> refine (two_loc e _ (by omega)).trans ((h _).trans ?_)
      · exact dif_pos i.2
      · fin_cases i <;> rfl)
  | 9 => exact fun _ c => Subsingleton.elim (α := Fin 1 × Unit) _ _
  | 12 => exact k (fairW 0 (by omega) (fun w => (two' w 0, rθ w)) (.refl _) (fun _ _ => Prod.ext (two_add _ _ _) (by
        funext y; rcases y with t | u <;> exact two_add _ _ _)) fun c => by
      classical
      obtain ⟨w, h⟩ := two_ex fun n => if n = 0 then c.1 else if h : ∃ t, 1 + (ia t).1 = n then c.2 (.inl h.choose) else c.2 (.inr ())
      refine ⟨w, fun _ e => Prod.ext ((two_loc e 0 (by omega)).trans (h 0)) (funext fun y => ?_)⟩
      rcases y with t | u
      · have := (ia4 t).1
        have x : ∃ t', 1 + (ia t').1 = 1 + (ia t).1 := ⟨t, rfl⟩
        refine (two_loc e _ (by omega)).trans ((h _).trans ?_)
        rw [if_neg (by omega), dif_pos x, (ia4 x.choose).2 t (by have := x.choose_spec; omega)]
      · refine (two_loc e 5 (by omega)).trans ((h _).trans ?_)
        rw [if_neg (by omega), dif_neg fun ⟨t, e⟩ => by have := (ia4 t).1; omega])
  | 19 => exact k (uJ g h2 s)
  | 2 | 8 | 10 | 11 | 13 | 14 | 15 | 3 | 4 | 5 | 6 | 7 | 16 | 17 | 18 | _ + 20 => exact k (uL _ (by omega))
def Ty (d : ℕ) : ℕ → Type
  | 0 => Unit | 1 => Fin 5 → K[X] | 2 => Fin 3 → LL | 9 => Cube 2 → LL | 19 => Fin d → LL
  | 8 | 10 | 11 | 12 | 13 | 14 | 15 => LL | _ => LL × LL
noncomputable def prs (d : ℕ) (Nb : ℕ → K[X]) : ∀ i, (ℕ → K) → Ty d i
  | 0, _ => () | 1, w => fun e => ∑ c ∈ range (d + 1), w (e.1 * (d + 1) + c) • Nb c | 2, w => fun i => two' w i.1
  | 9, w => fun t => two' w (ia t) | 10, w => two' w 4 | 19, w => fun i => two' w i.1
  | 8, w | 11, w | 12, w | 13, w | 14, w | 15, w => two' w 0
  | 3, w | 4, w | 5, w | 6, w | 7, w | 16, w | 17, w | 18, w | _ + 20, w => (two' w 0, two' w 1)

/-- The expanded record. ws e is the message of round e, ws 0 = (gid, statement, m). -/
structure Rec (l : ℕ) where
  sid : DG
  tops : List DG
  ws : ℕ → List K
  x : ℕ → ℕ
  col : Fin l → COL
  sib : Fin l → ℕ → DG
variable {Y : Type} [Fintype Y] {N l : ℕ} (long : ℕ → Bool) (H : PP → OUT) (σ : Rec l)
def ptOf (e : ℕ) (st : DG) : PP := if long e then .round e (σ.x e) (dgP (H (.abs e st ((σ.ws e).take 116)))) ((σ.ws e).drop 116)
  else .round e (σ.x e) st (σ.ws e)
def stP : ℕ → DG | 0 => dgP (H (.root σ.sid σ.tops)) | e + 1 => dgP (H (ptOf long H σ e (stP e)))
def pt (e : ℕ) : PP := ptOf long H σ e (stP long H σ e)
def upP (i : Fin l) (p : ℕ) : ℕ → PP
  | 0 => .leaf p σ.sid (σ.col i)
  | s + 1 => .node s (p / 2 ^ (s + 1)) σ.sid (if p / 2 ^ s % 2 = 0 then dgP (H (upP i p s)) else σ.sib i s)
      (if p / 2 ^ s % 2 = 0 then σ.sib i s else dgP (H (upP i p s)))
def fx23 (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3) : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3 := { pb with n1 := 2, n2 := 3 }
section closed
variable (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3) (k w : ℕ → ℕ → K)
/-! The verifier's weights and claim from coin words k e and message words w e. -/
noncomputable def vk : CoinsR LL (Fin N) Unit Unit 2 5 2 3 0 := ⟨(), rτ (k 1), two' (k 2) 0, fun i => two' (k (3 + i)) 0,
  two' (k 8) 0, fun s => two' (k (9 + s)) 0, rθ (k 11), fun s => two' (k (12 + s)) 0, .ofIsEmpty⟩
noncomputable def vm : FrontR LL 2 5 3 2 3 := (((fun i => two' (w 2) i, fun i => (two' (w (3 + i)) 0, two' (w (3 + i)) 1)),
  fun t => two' (w 9) (ia t)), (![two' (w 9) 4, two' (w 10) 0, two' (w 11) 0], fun s => two' (w (12 + s)) 0))
noncomputable def vρ (i : Fin 3) : LL := two' (k (15 + i)) 0
noncomputable def va (r : Fin 18 ⊕ Y) : LL := mle (vρ k) fun j => (fx23 pb).wt (vk k) (vm w).1.2 (r, j)
noncomputable def vy : LL := last 3 (vρ k) ((fx23 pb).Yv (vk k) (vm w) (two' (w 8) 0))
  fun i => (two' (w (15 + i)) 0, two' (w (15 + i)) 1)
/-- V from its d sent coefficients; the last one is derived. -/
noncomputable def vV (d : ℕ) (Nb : ℕ → K[X]) (a' : Fin 18 ⊕ Y → LL) (ρ : Fin 3 → LL) (y : LL) (V0 : Fin d → LL) : LL[X] :=
  ∑ i, V0 i • (Nb i).map (algebraMap K LL) + ((y - ∑ r, a' (.inr r) * ∑ j, eqv ρ j * pb.pubv r j -
    ∑ j, eqv ρ j * pb.rd (∑ i, V0 i • (Nb i).map (algebraMap K LL)) j) / eqv ρ fun _ => true) • (Nb d).map (algebraMap K LL)
end closed
/-- Verify on the expanded record, with oracle H. -/
def Ver (ht hb g1 g : ℕ) (Nb : ℕ → K[X]) (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3) : Prop :=
  let k := fun e => cw (H (pt long H σ e))
  let w := fun e i => (σ.ws e).getD i 0
  σ.sid = dgP (H (.sid (σ.ws 0))) ∧ (∀ e < 19, tb (gb g1 g e) (H (pt long H σ e)) = 0) ∧ (∀ i, vρ k i ≠ 0) ∧
  Function.Injective (rJ l hb (k 18)) ∧ ∀ i, ∃ p : Fin N, p.1 = rJ l hb (k 18) i ∧
    σ.tops[p.1 / 2 ^ ht]? = some (dgP (H (upP H σ i p ht))) ∧
    (∀ e, (prs (8 + l - 1) Nb 1 (w 1) e).eval (pb.x p) = (σ.col i).2 e + hank (fun j => k 0 j) (σ.col i).1 e) ∧
    (vV pb (8 + l - 1) Nb (va pb k w) (vρ k) (vy pb k w) fun j => two' (w 18) j).eval (algebraMap K LL (pb.x p)) =
      ∑ r, va pb k w (.inl r) * algebraMap K LL ((σ.col i).1 r)
/-- The log holds the verifier's calls. -/
def Logged (ht hb : ℕ) (lg : List (PP × OUT)) : Prop :=
  let has := fun x => (x, H x) ∈ lg
  has (.root σ.sid σ.tops) ∧ (∀ e < 19, has (pt long H σ e) ∧ (long e → has (.abs e (stP long H σ e) ((σ.ws e).take 116)))) ∧
  ∀ i, ∀ s ≤ ht, has (upP H σ i (rJ l hb (cw (H (pt long H σ 18))) i) s)
def chP : ℕ → List (PP × OUT) | 0 => [] | e + 1 => (pt long H σ e, H (pt long H σ e)) :: chP e
def upL (i : Fin l) (p : ℕ) : ℕ → List (PP × OUT)
  | 0 => [(upP H σ i p 0, H (upP H σ i p 0))] | s + 1 => (upP H σ i p (s + 1), H (upP H σ i p (s + 1))) :: upL i p s
lemma rd_lin (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3) (U V : LL[X]) (c : LL) (j) : pb.rd (U + c • V) j = pb.rd U j + c * pb.rd V j := by
  simp only [Pub.rd, coeff_add, coeff_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm]

attribute [local irreducible] two' tb rJ rτ rθ cw vV in
/-- Possession, no signer, one set: the log holds the calls of an accepting run, and the key extracted from the
table below its first coin point is no preimage of the statement in its first message. -/
theorem ls_P (ht hb g1 g : ℕ) (h0 : long 0 = false)
    (set : (N, l, hb, g1, g) = (3328, 15, 12, 10, 6) ∨ (N, l, hb, g1, g) = (1024, 20, 10, 0, 9))
    (Nb : ℕ → K[X]) (hN : ∀ i, (Nb i).degree = i) (pb : List K → Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3)
    (ly : Layout (Fin 4) 18 3 2 5) (q : List K → ℕ → B)
    (hc : ∀ b, Compiles (fx23 (pb b)) ly (q b) ∧ (pb b).d = 8 + l - 1 ∧ Function.Injective (pb b).x ∧ Function.Injective (pb b).hp ∧
      ∀ j, (pb b).rd ((Nb (8 + l - 1)).map (algebraMap K LL)) j = if j = fun _ => true then 1 else 0) (Q) (A : Alg PP OUT Q) :
    A.val (fun lg => ∃ (H : PP → OUT) (σ : Rec l), Logged long H σ ht hb lg ∧ Ver long H σ ht hb g1 g Nb (pb (σ.ws 0)) ∧
      let tab := readTab (fun p : Fin N => (PA.root, downA p ht)) lcP ((fmtP ht long).back lg (pt long H σ 0))
      ¬ ∀ i < 32, pk (key (q (σ.ws 0)) (ly.wire (pb (σ.ws 0)).d (extr (pb (σ.ws 0)).x (univ.filter fun p => (tab p).isSome)
        (fun p => ((tab p).getD 0).1) (fun p => ((tab p).getD 0).2) (fun j => cw (H (pt long H σ 0)) j)
        (prs (8 + l - 1) Nb 1 fun i => (σ.ws 1).getD i 0)))) i = q (σ.ws 0) i) []
      ≤ Q * (1 / 2 ^ 128) + Q.choose 2 * (1 / 2 ^ 256) := by
  classical
  have s : N ≤ 2 ^ hb ∧ g1 ≤ 64 ∧ g ≤ 64 ∧ ((l, hb) = (15, 12) ∨ (l, hb) = (20, 10)) := by
    rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := s <;> simp
  obtain ⟨ps, hp⟩ := parsers_ex (Pt := PP × (PA → RT PP PA OUT)) (Ty (8 + l - 1))
    fun i b => some (prs _ Nb i fun j => (wordsP b).getD j 0)
  obtain ⟨rs0, hr0⟩ := readers_ex (Out := OUT) (k := 2 ^ 10 * 2 ^ 1408) (by
    rw [Fintype.card_fun, card_K, Fintype.card_fin, ← pow_mul, ← pow_add]; exact pow_dvd_pow 2 (by omega))
  let rs : (C : Type) → ℕ → Option ((OUT → C) ⊕ C) := fun C i => if h : Cy l hb g1 g i = C then some (h ▸ rdr l hb g1 g i) else rs0 C i
  have r : ∀ i, rs (Cy l hb g1 g i) i = some (rdr l hb g1 g i) := fun i => dif_pos rfl
  have dg : ∀ h, pr (fun o => (fmtP ht long).dg o = h) ≤ 1 / 2 ^ 256 := fun h => by
    have := pr_surj (AddMonoidHom.mk' dgP fun _ _ => rfl) (fun y => ⟨fun i => y ⟨i % 4, by omega⟩, funext fun i =>
      congrArg y (Fin.ext (Nat.mod_eq_of_lt i.2))⟩) h
    rw [Fintype.card_fun, card_K, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this.le
  refine (Alg.val_mono (fun lg ⟨H, σ, ⟨l1, l2, l3⟩, ⟨_, t, hρ, hi, hJ⟩, hE⟩ => ?_) A []).trans
    (ls_calls (fmtP ht long) dg N l hb g1 g (Fin.castLEEmb s.1) set (fun x => fx23 (pb (wsP x))) ly (fun x => q (wsP x))
      (fun x => ⟨(hc _).1, rfl, rfl, (hc _).2.1, (hc _).2.2.1, (hc _).2.2.2.1⟩) (fun p => (PA.root, downA p ht)) lcP
      (fun x => vV (pb (wsP x)) (8 + l - 1) Nb) ps rs (fun C I i d => ?_) Q A)
  · by_cases h : Cy l hb g1 g i = C
    · subst h; exact ⟨_, r i, rdr_fair s.2.1 s.2.2.1 s.2.2.2 i I⟩
    · rw [show rs C i = rs0 C i from dif_neg h]; exact hr0 C i d
  by_cases u : (fmtP ht long).Uniq lg
  swap
  · exact .inl u
  have ad : ∀ e, (fmtP ht long).ad (pt long H σ e) = .round e := fun e => by unfold pt ptOf; split_ifs <;> rfl
  have ch : ∀ e < 19, (fmtP ht long).Chain lg (pt long H σ e, H (pt long H σ e)) (chP long H σ e) ∧ (chP long H σ e).length = e := by
    intro e
    induction e with
    | zero => exact fun _ => ⟨congrArg (fmtP ht long).rnd (ad 0), rfl⟩
    | succ e ih =>
      intro he
      obtain ⟨a, b⟩ := ih (by omega)
      refine ⟨⟨by rw [b]; exact congrArg (fmtP ht long).rnd (ad _), ?_, a⟩, congrArg (· + 1) b⟩
      cases c : long (e + 1)
      · refine ⟨_, [], ⟨(l2 e (by omega)).1, ?_, trivial⟩, rfl, ?_⟩ <;> simp only [ad] <;> simp [pt, ptOf, c, fmtP, prevA, stP]
      · refine ⟨_, [_], ⟨(l2 _ he).2 c, ?_, (l2 e (by omega)).1, ?_, trivial⟩, rfl, ?_⟩ <;> simp only [ad, List.map] <;>
          simp [pt, ptOf, c, fmtP, prevA, stP]
  have wd : ∀ e < 19, wordsP (pt long H σ e, (fmtP ht long).back lg (pt long H σ e)) = σ.ws e := fun e he => by
    cases c : long e
    · have : (fmtP ht long).back lg (pt long H σ e) (.abs e) = .miss := by
        rw [Fmt.back_eq]; cases e <;> simp [pt, ptOf, c, fmtP, prevA]
      simp only [pt, ptOf, c, Bool.false_eq_true, if_false] at this ⊢
      simp only [wordsP, this, List.nil_append]
    · have : (fmtP ht long).back lg (pt long H σ e) (.abs e) = _ := (fmtP ht long).links_read u [] (pt long H σ e) _
        ⟨(l2 e he).2 c, by simp [pt, ptOf, c, fmtP], trivial⟩
      simp only [pt, ptOf, c, if_true] at this ⊢
      simp only [wordsP, this, List.getLastD_nil, wsP, List.take_append_drop]
  have p : ∀ i, ∀ e < 19, ps (Ty (8 + l - 1) i) i (pt long H σ e, (fmtP ht long).back lg (pt long H σ e)) =
      some (prs _ Nb i fun j => (σ.ws e).getD j 0) := fun i e he => by rw [hp]; simp only [wd e he]
  have w0 : wsP (pt long H σ 0) = σ.ws 0 := by simp [pt, ptOf, h0, wsP]
  refine .inr ⟨_, _, (l2 18 (by omega)).1, (ch 18 (by omega)).1, ?_⟩
  rw [show ((chP long H σ 18).getLastD (pt long H σ 18, H (pt long H σ 18))).1 = pt long H σ 0 from rfl]
  simp only [w0]
  set k := fun e => cw (H (pt long H σ e))
  set w := fun e i => (σ.ws e).getD i 0
  obtain ⟨_, hd, _, _, hrd⟩ := hc (σ.ws 0)
  have nd : ∀ i, (Nb i).natDegree = i := fun i => natDegree_eq_of_degree_eq_some (hN i)
  refine ⟨_, _, rτ (k 1), [mc (fun i : Fin 3 => two' (w 2) i) (two' (k 2) 0), mc (two' (w 3) 0, two' (w 3) 1) (two' (k 3) 0),
      mc (two' (w 4) 0, two' (w 4) 1) (two' (k 4) 0),
      mc (two' (w 5) 0, two' (w 5) 1) (two' (k 5) 0),
      mc (two' (w 6) 0, two' (w 6) 1) (two' (k 6) 0),
      mc (two' (w 7) 0, two' (w 7) 1) (two' (k 7) 0),
      mc (two' (w 8) 0) (two' (k 8) 0), mc (fun t => two' (w 9) (ia t)) (), mc (two' (w 9) 4) (two' (k 9) 0),
      mc (two' (w 10) 0) (two' (k 10) 0), mc (two' (w 11) 0) (two' (k 11) 0, rθ (k 11)), mc (two' (w 12) 0) (two' (k 12) 0), mc (two' (w 13) 0) (two' (k 13) 0), mc (two' (w 14) 0) (two' (k 14) 0),
      mc (two' (w 15) 0, two' (w 15) 1) (two' (k 15) 0),
      mc (two' (w 16) 0, two' (w 16) 1) (two' (k 16) 0),
      mc (two' (w 17) 0, two' (w 17) 1) (two' (k 17) 0)],
    va (pb (σ.ws 0)) k w, vρ k, vy (pb (σ.ws 0)) k w, fun j => two' (w 18) j, rJ l hb (k 18), fun e => ?_, ⟨?_, ?_⟩, fun fn tl h => ?_, ?_, hi,
    fun i => ?_, hE⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun c hc => (natDegree_smul_le _ _).trans
      ((nd c).le.trans (hd ▸ Nat.lt_succ_iff.1 (mem_range.1 hc) : c ≤ (pb (σ.ws 0)).d))
  · unfold vV
    refine le_trans ((natDegree_add_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun c _ => ?_) ?_)) hd.ge <;>
      refine (natDegree_smul_le _ _).trans (natDegree_map_le.trans ((nd _).le.trans (by omega)))
  · show ∑ j, eqv _ j * (pb (σ.ws 0)).rd _ j = _ - ∑ r, _ * ∑ j, _ * (pb (σ.ws 0)).pubv r j
    unfold vV
    simp only [rd_lin, hrd, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [mul_div_cancel₀ _ (eqv_top _ hρ)]; ring
  · have a := (fx23 (pb (σ.ws 0))).cl_acc (vk k) fn (vm w) _ tl _ _ h
    simp only [Pub.trans, fx23, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append] at a
    exact a
  · exact ⟨p 0 0 (by omega), .inl ⟨_, r 0, Prod.ext (t 0 (by omega)) rfl,
      ⟨p 1 1 (by omega), .inl ⟨_, r 1, Prod.ext (t 1 (by omega)) rfl,
      ⟨p 2 2 (by omega), .inl ⟨_, r 2, Prod.ext (t 2 (by omega)) rfl,
      ⟨p 3 3 (by omega), .inl ⟨_, r 3, Prod.ext (t 3 (by omega)) rfl,
      ⟨p 4 4 (by omega), .inl ⟨_, r 4, Prod.ext (t 4 (by omega)) rfl,
      ⟨p 5 5 (by omega), .inl ⟨_, r 5, Prod.ext (t 5 (by omega)) rfl,
      ⟨p 6 6 (by omega), .inl ⟨_, r 6, Prod.ext (t 6 (by omega)) rfl,
      ⟨p 7 7 (by omega), .inl ⟨_, r 7, Prod.ext (t 7 (by omega)) rfl,
      ⟨p 8 8 (by omega), .inl ⟨_, r 8, Prod.ext (t 8 (by omega)) rfl,
      ⟨p 9 9 (by omega), .inr ⟨r 9, ⟨p 10 9 (by omega), .inl ⟨_, r 10, Prod.ext (t 9 (by omega)) rfl,
      ⟨p 11 10 (by omega), .inl ⟨_, r 11, Prod.ext (t 10 (by omega)) rfl,
      ⟨p 12 11 (by omega), .inl ⟨_, r 12, Prod.ext (t 11 (by omega)) rfl,
      ⟨p 13 12 (by omega), .inl ⟨_, r 13, Prod.ext (t 12 (by omega)) rfl,
      ⟨p 14 13 (by omega), .inl ⟨_, r 14, Prod.ext (t 13 (by omega)) rfl,
      ⟨p 15 14 (by omega), .inl ⟨_, r 15, Prod.ext (t 14 (by omega)) rfl,
      ⟨p 16 15 (by omega), .inl ⟨_, r 16, Prod.ext (t 15 (by omega)) rfl,
      ⟨p 17 16 (by omega), .inl ⟨_, r 17, Prod.ext (t 16 (by omega)) rfl,
      ⟨p 18 17 (by omega), .inl ⟨_, r 18, Prod.ext (t 17 (by omega)) rfl,
      ⟨p 19 18 (by omega), .inl ⟨_, r 19, Prod.ext (t 18 (by omega)) rfl,
      rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · obtain ⟨p', e, tp, c1, c2⟩ := hJ i
    have up : ∀ s ≤ ht, ∀ x, (fmtP ht long).slot x (.node s (p'.1 / 2 ^ s)) = some (dgP (H (upP H σ i p' s))) →
        (fmtP ht long).Links lg x (upL H σ i p' s) ∧ (upL H σ i p' s).map (fun e => (fmtP ht long).ad e.1) = downA p' s ∧
        ∀ d, ((upL H σ i p' s).getLastD d).1 = upP H σ i p' 0 := by
      intro s
      induction s with
      | zero => exact fun h x a => ⟨⟨e ▸ l3 i 0 h, by simpa [upP, fmtP] using a, trivial⟩, rfl, fun _ => rfl⟩
      | succ s ih =>
        intro h x a
        obtain ⟨b1, b2, b3⟩ := ih (by omega) (upP H σ i p' (s + 1)) (by
          by_cases z : p'.1 / 2 ^ s % 2 = 0 <;> simp [upP, fmtP, z, Nat.div_div_eq_div_mul, pow_succ])
        exact ⟨⟨e ▸ l3 i _ h, a, b1⟩, congrArg (_ :: ·) b2, fun d => by rw [upL, List.getLastD_cons, b3]⟩
    obtain ⟨b1, b2, b3⟩ := up ht le_rfl (.root σ.sid σ.tops) (by simpa [fmtP] using tp)
    exact ⟨p', _, _, σ.col i, Fin.ext e, ⟨l1, by simp [pt, ptOf, h0, fmtP, prevA, stP], b1⟩, congrArg (_, ·) b2.symm,
      by rw [b3]; rfl, c1, c2⟩

lemma list_ex (n : ℕ) (f : ℕ → K) : ∃ W : List K, W.length = n ∧ ∀ i < n, W.getD i 0 = f i :=
  ⟨(List.range n).map f, by simp, fun i h => by simp [h]⟩
lemma basis_ex {F : Type} [Field F] (Nb : ℕ → F[X]) (hN : ∀ i, (Nb i).degree = i) (d) (g : F[X]) (h : g.natDegree ≤ d) :
    ∃ c : ℕ → F, g = ∑ i ∈ range (d + 1), c i • Nb i := by
  obtain ⟨a, h1, h2⟩ := splitX 0 Nb (by simpa using hN) (d + 1) g (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega)))
  exact ⟨fun i => (a i).coeff 0, h2.trans (sum_congr rfl fun i _ => by
    rw [eq_C_of_natDegree_le_zero (h1 i), mul_comm, ← smul_eq_C_mul])⟩
/-- Words a round in the byte format. -/
def lenP (d : ℕ) (e : ℕ) : ℕ := [0, 5 * (d + 1), 6, 4, 4, 4, 4, 4, 2, 10, 2, 2, 2, 2, 2, 4, 4, 4, 2 * d].getD e 0
/-- Good outputs exist, for any J. -/
theorem good_ex {hb g1 g} (h1 : g1 ≤ 64) (h2 : g ≤ 64) (s : (l, hb) = (15, 12) ∨ (l, hb) = (20, 10)) (c : Fin l → Fin (2 ^ hb)) :
    ∃ o : ℕ → OUT, (∀ e < 19, tb (gb g1 g e) (o e) = 0) ∧ (∀ i, vρ (fun e => cw (o e)) i ≠ 0) ∧ rJ l hb (cw (o 18)) = c := by
  have sj : ∀ {C : Type} [Fintype C] {f : OUT → C}, Unif f → ∀ y, ∃ o, f o = y := fun {C _ f} u y => by_contra fun z => by
    have := u y; have _ : Nonempty C := ⟨y⟩
    rw [pr_false fun o e => z ⟨o, e⟩] at this; exact absurd this.symm (by positivity)
  obtain ⟨oJ, hJ⟩ := sj (uJ g h2 s) (0, c)
  choose o1 ho using fun e : Fin 18 => sj (uL (gb g1 g e) (by fin_cases e <;> simp [gb, h1])) (0, 1)
  refine ⟨fun e => if h : e < 18 then o1 ⟨e, h⟩ else oJ, fun e he => ?_, fun i => ?_, congrArg Prod.snd hJ⟩
  · by_cases h : e < 18
    · simp only [dif_pos h]; exact congrArg Prod.fst (ho ⟨e, h⟩)
    · obtain rfl : e = 18 := by omega
      exact congrArg Prod.fst hJ
  · have h : 15 + i.1 < 18 := by omega
    simp only [vρ, dif_pos h]
    exact (congrArg Prod.snd (ho ⟨_, h⟩)).trans_ne one_ne_zero
/-- The public words of round 0: gid is words 0..3, the statement words 4..7. -/
noncomputable def pwOf (ws : List K) (j : Cube 3) : K := if num j < 4 then ws.getD (4 + num j) 0 else if num j = 4 then 1 else 0
attribute [local irreducible] eL linInv pack16 wL frob unpack wd evF tblS pack om xin fcl fL' fB fC in
/-- The hypotheses of ls_P and honest_all hold for the format's own points, basis and forms (any input
coefficients that evaluate to the gates), with the statement read from round 0, and for every key. -/
theorem inst_P (hN : N ≤ 4096) (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2)
    (xc fc : ℕ → US × Fin 8 → B) (sx : ∀ u b, b.1 ∉ WcS Unit → xc u b = 0) (sf : ∀ u b, b.1 ∉ WcS Unit → fc u b = 0)
    (hx : ∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, xc u b * byt tw b = xin (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u)
    (hf : ∀ u tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, fc u b * byt tw b = fcl (fun i => byt tw (qbS i)) (fun u => byt tw (wbS u)) u) :
    ∃ (cf : Cube 3 → ℕ → K) (ly : Layout (Fin 4) 18 3 2 5), ∃ sA sB sC sL, ∀ ws wv,
      let pb := (layS wv (fun (_ : Unit) j => algebraMap K LL (pwOf ws j))
        (fun t b h => lvS (t, b, h) • fL' fun β => eL (xc (ixS (t, b, h)) β))
        (fun t b h => lvS (t, b, h) • fB (wbS (ixS (t, b, h))))
        (fun t b h => lvS (t, b, h) • fC (wbS (ixS (t, b, h))) (xc (ixS (t, b, h))))
        (fun _ => fL' fun β => pack16 fun i => fc i β) sA sB sC sL).toPub (n1 := 2) e (fun p : Fin N => om be 12 p)
          (8 + l - 1) fun j i => algebraMap K LL (cf j i)
      let q := fun i => unpack (ws.getD (4 + i / 8 % 4) 0) ⟨i % 8, by omega⟩
      (∀ (x : Fin l ⊕ Cube 3) j, pb.rd ((Nc (nx x) 0 (nx x)).map (algebraMap K LL)) j = if x = .inr j then 1 else 0) ∧
      (Compiles (fx23 pb) ly q ∧ pb.d = 8 + l - 1 ∧ Function.Injective pb.x ∧ Function.Injective pb.hp ∧
        ∀ j, pb.rd ((Nc (8 + l - 1) 0 (8 + l - 1)).map (algebraMap K LL)) j = if j = fun _ => true then 1 else 0) ∧
      ∀ key, (∀ i < 32, pk key i = q i) → ∃ F : Fin 18 → K[X], (∀ r, (F r).natDegree ≤ 8 + l - 1) ∧ (fx23 pb).Rel F := by
  obtain ⟨cf, hcf⟩ := cf_ex l (fun i => Nc i 0 i) cantor_deg
  obtain ⟨sA, sB, sC, sL, ly, h⟩ := format_all N l e cf xc fc sx sf hx hf
  have nb : ∀ i < 8, num (bits i) = i := by decide +kernel
  refine ⟨cf, ly, sA, sB, sC, sL, fun ws wv => ?_⟩
  intro pb q
  have p4 : pwOf ws (bits 4) = 1 := by simp [pwOf, nb]
  have eq : (fun i => unpack (pwOf ws (bits (i / 8 % 4))) ⟨i % 8, by omega⟩) = q := funext fun i => by
    rw [pwOf, nb _ (by omega), if_pos (by omega)]
  have rd : ∀ (x : Fin l ⊕ Cube 3) j, pb.rd ((Nc (nx x) 0 (nx x)).map (algebraMap K LL)) j = if x = .inr j then 1 else 0 := fun x j => by
    have := congrArg (algebraMap K LL) (hcf x j).2
    simp only [map_sum, map_mul, apply_ite (algebraMap K LL), map_one, map_zero, ← coeff_map] at this
    exact this
  refine ⟨rd, ⟨eq ▸ (h wv _ p4).1, rfl, points_inj N hN, (algebraMap K LL).injective.comp (points_inj 4 (by norm_num)), fun j => ?_⟩,
    fun key hk => ?_⟩
  · have := rd (.inr fun _ => true) j
    rw [show nx (.inr fun _ => true : Fin l ⊕ Cube 3) = 8 + l - 1 by simp [nx]; omega] at this
    simpa only [Sum.inr.injEq, eq_comm] using this
  have g := h (fun r j => pack fun i => wires key (64 * (r.1 - 6) + 8 * num j + i)) _ p4
  extract_lets z q' at g
  obtain ⟨g1, g2⟩ := g.2 key (fun i hi => (hk i hi).trans (congrFun eq i).symm) rfl 0
  let F : Fin 18 → K[X] := fun r => ∑ j, z.top 0 (e r) j • Nc (nx (.inr j : Fin l ⊕ Cube 3)) 0 (nx (.inr j : Fin l ⊕ Cube 3))
  have tr := tr_sym (n1 := 2) z e (fun p : Fin N => om be 12 p) (8 + l - 1) cf F
  have t : (fun w j => ∑ i ∈ range (8 + l - 1 + 1), cf j i * (F (e.symm w)).coeff i) = z.top 0 := by
    funext w j
    simp only [F, e.apply_symm_apply, finsetSum_coeff, coeff_smul, smul_eq_mul, mul_sum, mul_left_comm (cf j _)]
    rw [sum_comm]
    simp only [← mul_sum, (hcf _ j).2, Sum.inr.injEq, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [t, ← sy_top] at tr
  have pw : (frob ^ 2 ^ 2) ^ 2 = frob ^ 2 ^ 3 := by rw [← pow_mul]; rfl
  have ew : ∀ f, (fx23 pb).ew F (re (Lay.σ e) f) = z.ew (z.sy 0) f := fun f =>
    (tr ((frob ^ 2 ^ 2) ^ 2) 3 f).trans (congrArg (evF (z.sy 0) · 3 f) pw)
  exact ⟨F, fun r => natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (hcf _ j).1,
    fun a b c => (congrArg₂ (· * ·) (ew _) (tr frob 6 _)).trans ((g1 a b c).trans (tr frob 6 _).symm), fun x => (ew _).trans (g2 x)⟩
end AesProofSig
#print axioms AesProofSig.inst_P
#print axioms AesProofSig.good_ex
#print axioms AesProofSig.ls_P
