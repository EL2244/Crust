import MaskedHiding.LeafFedDefs
import MaskedHiding.LeafRoundDefs
import MaskedHiding.NonceRuleDefs
/-! The leaf written out: relation, table, steps 0-7.
h i = the eight coins of step i, counted from g.  Layers are numbered n = 3 - l in sending order. -/
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds

/-- a call: six pairs of bits, lowest first -/
abbrev Call := Fin 6 → Bool × Bool
/-- a position: six digits, top first -/
abbrev Pos := ∀ _ : Fin 6, Fin (3 + 1)
@[reducible] def mY : Fin 4 → ℕ
  | 0 => 4
  | _ => 3
/-- y < 320: digits in base 5, 4, 4, 4, top first -/
abbrev Y := ∀ t : Fin 4, Fin (mY t + 1)
def yv (y : Y) : ℕ := 64 * y 0 + 16 * y 1 + 4 * y 2 + y 3
def istar : Pos := fun _ => 3
def call0 : Call := fun _ => (false, false)
/-- the call 2c + u held at place p = 32 + c -/
def callOf (u : Fin 2) (p : ℕ) : Call :=
  fun t => ((2 * (p - 32) + u).testBit (2 * t), (2 * (p - 32) + u).testBit (2 * t + 1))
/-- data rows and the four ring rows -/
abbrev Rw (a : ℕ) := {r : Fin 2 × Y // yv r.2 < 8 * a ∨ (r.1 = 0 ∧ yv r.2 < 8 * a + 4)}
/-- rounds: Q, R(4,3), step 5, step 6 on y, step 6 on u -/
abbrev Rd := (Fin 4 × Fin 6) ⊕ (Fin 4 × Fin 6) ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 1
def dg : Rd → ℕ × ℕ
  | .inl _ => (2, 2)
  | .inr (.inl _) => (9, 0)
  | .inr (.inr (.inl t)) => (2 * mY t, 0)
  | .inr (.inr (.inr (.inl t))) => (2 * mY t, 0)
  | .inr (.inr (.inr (.inr _))) => (2, 0)
/-- padded words: Q₀, Q₁ and the non-constant monomials of each round -/
abbrev Wi := Fin 2 ⊕ Σ ρ : Rd, {e : Mo (dg ρ) // e ≠ 0}
abbrev Lin (K : Type) := Y → Fin 16 → K
def ipW {K : Type} [Field K] (J W : Lin K) : K := ∑ y, ∑ j, J y j * W y j

variable (F K : Type) [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K]
/-- shape, code, pads, circuit.  Forms have coefficients in K. -/
structure Prog extends Leaf F K where
  na : ℕ
  k : ℕ
  ϱ : ℕ
  q0 : ℕ                                   -- steps that give r and U
  ha : 2 ≤ na ∧ 8 * na + 4 ≤ 320
  hk : 96 ≤ k
  hϱ : 0 < ϱ
  hq : q = q0 + 40
  a1 : (∀ t : Fin 6, ∑ d : Fin (3 + 1), a (6 + t) d = 1) ∧ (∀ t : Fin 4, ∑ d : Fin (mY t + 1), a (13 + t) d = 1) ∧
    (∀ t : Fin 4, ∑ d : Fin (mY t + 1), a (18 + t) d = 1) ∧ ∀ t : Fin 1, ∑ d : Fin (1 + 1), a (22 + t) d = 1
  b : Basis (Fin 16) (ZMod 2) F
  bK : Basis (Fin 8) F K
  X : ℕ → F[X]
  hX : ∀ c, (X c).Monic ∧ (X c).natDegree = c
  num : Rw na ⊕ Fin 8 ⊕ Fin 8 → ℕ           -- i - 1 for row f_i
  pd : Wi ⊕ Fin 4 ↪ Fin k
  pdEq : (pd (.inl (.inl 0))).val = 31
  pd1 : ∀ i, i ≠ .inl (.inl 0) → 33 ≤ (pd i).val
  fw : ℕ → Fin 3 → Pos → Lin K              -- A_l, B_l, C_l on W(I)
  ft : ℕ → Fin 3 → Pos → Pos → K            -- and on T_{l-1}(I)
  gl : Fin 3 → Call → Pos → Fin 3 → Call → Lin K   -- layer 3: coefficient of Y^e, on all bits
  grp : Pos → Option (Fin 16)               -- glue groups
  chk : ℕ → Pos → Prop                      -- check positions of T_{l-1}
  pw : Fin 8 → Lin K                        -- public words of call 0
  data : ∀ y, 8 * na ≤ yv y →
    (∀ l c i, fw l c i y = 0) ∧ (∀ c I i e I', gl c I i e I' y = 0) ∧ ∀ w, pw w y = 0
  r0 : (Fin q0 → Ans K) → Fin 6 → K × K
  U0 : (Fin q0 → Ans K) → Pos → K
  U0g : ∀ c i i' g, grp i = some g → grp i' = some g → U0 c i = U0 c i'
  idle : (∀ c, U0 c istar = 0) ∧ (∀ l c i, ft l c i istar = 0) ∧ ∀ l, ¬ chk l istar

variable {F K} (P : Prog F K)
namespace Prog
abbrev Tb := Rw P.na → Fin P.k → F
/-- W(I, y, j) read off rows that vanish below place 32 -/
def bits (f : P.Tb) (I : Call) : Lin K := fun y j => ∑ r : Rw P.na, ∑ p : Fin P.k,
  if r.1.2 = y ∧ callOf r.1.1 p = I then algebraMap (ZMod 2) K (P.b.repr (f r p) j) else 0
/-- the witness held by the data rows of u -/
def wit (u : P.Tb) : Call → Lin K := P.bits fun r p => if p.val < 32 ∨ 8 * P.na ≤ yv r.1.2 then 0 else u r p

def form (η : K) (W : Call → Lin K) (l : ℕ) (T : Call → Pos → K) (c : Fin 3) (I : Call) (i : Pos) : K :=
  ipW (P.fw l c i) (W I) + ∑ i', P.ft l c i i' * T I i' +
    if l = 3 then ∑ e : Fin 3, η ^ e.val * ∑ I', ipW (P.gl c I i e I') (W I') else 0
/-- low l = T_{l-1}, with η put for Y -/
def low (η : K) (W : Call → Lin K) : ℕ → Call → Pos → K
  | 0 => 0
  | l + 1 => fun I i => P.form η W l (low η W l) 0 I i * P.form η W l (low η W l) 1 I i
      + P.form η W l (low η W l) 2 I i
def abc (η : K) (W : Call → Lin K) (l : ℕ) := P.form η W l (P.low η W l)
def Mv (η : K) : K := η ^ 3 + η + 1
structure Valid (x : Fin 8 → K) (W : Call → Lin K) : Prop where
  off : ∀ η I i, P.grp i = none → P.low η W 4 I i = 0
  chk : ∀ η l I i, l ≤ 3 → P.chk l i → P.low η W l I i = 0
  glue : ∀ I g, ∃ q : Fin 2 → K, ∀ η,
    ∑ i, (if P.grp i = some g then P.low η W 4 I i else 0) = Mv η * (q 0 + η * q 1)
  pub : ∀ w, ipW (P.pw w) (W call0) = x w

def bit (b : Bool) : K := if b then 1 else 0
def wQ (_ : Fin 6) (y : K × K) (d : Bool × Bool) : K := (1 + y.1 + bit d.1) * (1 + y.2 + bit d.2)
def eqQ (r : Fin 6 → K × K) (I : Call) : K := ∏ t, wQ t (r t) (I t)
def phQ (r : Fin 6 → K × K) : Phase K fun _ : Fin 6 => Bool × Bool :=
  ⟨call0, fun _ d => (bit d.1, bit d.2), fun t => wQ t (r t), fun t => wQ t (r t)⟩
section
variable {n : ℕ} (m : Fin n → ℕ) (j : ℕ)
/-- Λ_d(x) for secret tables, Λ_d(x) / a_d for the public one -/
def wS (t : Fin n) (y : K × K) (d : Fin (m t + 1)) : K := P.Λ (m t + 1) d y.1
def wP (t : Fin n) (y : K × K) (d : Fin (m t + 1)) : K := P.Λ (m t + 1) d y.1 / P.a (j + t) d
def phR : Phase K fun t => Fin (m t + 1) :=
  ⟨fun _ => 0, fun _ d => (algebraMap F K (P.ω d), 0), fun t d => P.a (j + t) d, fun _ _ => 1⟩
end
def xs (c : ℕ → Ans K) (b : ℕ) {n : ℕ} (t : Fin n) : K × K := (c (b + t) 0, c (b + t) 1)

/-! one layer; c = coins from its first Q on, S = (U, J) -/
section layer
variable (η : K) (l : ℕ) (c : ℕ → Ans K) (S : (Pos → K) × (Call → Lin K))
def nu (i : Pos) : K := ∏ t, P.wS (fun _ => 3) t (xs c 6 t) (i t)
def uu : K := ∑ i : Pos, (∏ t, P.wP (fun _ => 3) 6 t (xs c 6 t) (i t)) * S.1 i
def om (a : K) (k : Fin 3) (i : Pos) : K := ![c 12 0, P.uu c S * a, P.uu c S] k * P.nu c i
def pc (w : Fin 8) : K := c 12 2 * c 12 3 ^ (w.val % 2) * c 12 4 ^ (w.val / 2 % 2) * c 12 5 ^ (w.val / 4)
/-- steps 3 and 4: the new U and J -/
def next (a : K) : (Pos → K) × (Call → Lin K) :=
  (fun i' => ∑ k, ∑ i, P.om c S a k i * P.ft l k i i' + if P.chk l i' then c 12 1 * P.nu c i' else 0,
   fun I y j => ∑ I', eqQ (xs c 0) I' * S.2 I' y j + ∑ k, ∑ i, P.om c S a k i * P.fw l k i y j +
    if l = 3 then (∑ k, ∑ i, P.om c S a k i * ∑ I', eqQ (xs c 0) I' * ∑ e : Fin 3, η ^ e.val * P.gl k I' i e I y j
      + if I = call0 then ∑ w, pc c w * P.pw w y j else 0) / eqQ (xs c 0) I else 0)
variable (W Wx : Call → Lin K)     -- the witness, and the witness extended by the ring rows
def valQ (j : ℕ) (x : Fin 6 → K × K) (I : Call) : K :=
  ∑ i, S.1 i * (fold wQ x j (P.abc η W l 0 · i) I * fold wQ x j (P.abc η W l 1 · i) I
    + fold wQ x j (P.abc η W l 2 · i) I) + ∑ y, ∑ b, fold wQ x j (S.2 · y b) I * fold wQ x j (Wx · y b) I
def til (r : Fin 6 → K × K) (k : Fin 3) (i : Pos) : K := ∑ I, eqQ r I * P.abc η W l k I i
def valR (r : Fin 6 → K × K) (pad : K) (j : ℕ) (x : Fin 6 → K × K) (i : Pos) : K :=
  fold (P.wP (fun _ => 3) 6) x j S.1 i *
    (fold (P.wS fun _ => 3) x j (fun i => P.til η l W r 0 i + if i = istar then pad else 0) i *
      fold (P.wS fun _ => 3) x j (P.til η l W r 1) i + fold (P.wS fun _ => 3) x j (P.til η l W r 2) i)
end layer

variable (h : ℕ → Ans K)
def eta : K := h P.q0 0
def lc (n : ℕ) (j : ℕ) : Ans K := h (P.q0 + 1 + 13 * n + j)
def rr : ℕ → Fin 6 → K × K
  | 0 => P.r0 fun i => h i
  | n + 1 => xs (P.lc h n) 0
def st (a : Fin 4 → K) : ℕ → (Pos → K) × (Call → Lin K)
  | 0 => (P.U0 fun i => h i, 0)
  | n + 1 => P.next (P.eta h) (3 - n) (P.lc h n) (st a n) (a (Fin.ofNat 4 n))
/-- Q₀, Q₁ (0 if the sum is no multiple of M) -/
def Qs (r : Fin 6 → K × K) (U : Pos → K) (W : Call → Lin K) : Fin 2 → K :=
  if e : ∃ q : Fin 2 → K, ∀ η, ∑ I, eqQ r I * ∑ i, U i * P.low η W 4 I i = Mv η * (q 0 + η * q 1)
  then e.choose else 0
def tA (W : Call → Lin K) (n : Fin 4) : K :=
  ∑ i, P.nu (P.lc h n) i * P.til (P.eta h) (3 - n) W (xs (P.lc h n) 0) 0 i

/-! steps 5 and 6; s = coins from the first Q of layer 0 on -/
section tail
variable (s : ℕ → Ans K)
def val5 (J Wt : Lin K) (j : ℕ) (x : Fin 4 → K × K) (y : Y) : K :=
  ∑ b, fold (P.wP mY 13) x j (J · b) y * fold (P.wS mY) x j (Wt · b) y
def wt (u : Fin 2) (y : Y) (p : ℕ) : K :=
  if p < 32 then 0 else (∏ t, P.wS mY t (xs s 13 t) (y t)) * eqQ (xs s 0) (callOf u p)
def frob (g : ℕ → K) : K := ∑ i₀ : Fin 4, ∑ i₁ : Fin 4,
  s 17 (Fin.castAdd 4 i₀) * s 17 (Fin.natAdd 4 i₁) * g (2 ^ ((i₀ : ℕ) + 4 * i₁))
def w6 (u : Fin 2) (p : ℕ) (y : Y) : K := frob s fun e => P.wt s u y p ^ e
def fx (f : P.Tb) (u : Fin 2) (p : Fin P.k) (y : Y) : K :=
  if e : yv y < 8 * P.na ∨ (u = 0 ∧ yv y < 8 * P.na + 4) then algebraMap F K (f ⟨(u, y), e⟩ p) else 0
def val6 (f : P.Tb) (j : ℕ) (x : Fin 4 → K × K) (y : Y) : K :=
  ∑ u, ∑ p : Fin P.k, fold (P.wP mY 18) x j (P.w6 s u p) y * fold (P.wS mY) x j (P.fx f u p) y
def w7 (p : ℕ) (u : Fin 2) : K := fold (P.wP mY 18) (xs s 18) 4 (P.w6 s u p) fun _ => 0
def val7 (f : P.Tb) (j : ℕ) (x : Fin 1 → K × K) (i : ∀ _ : Fin 1, Fin (1 + 1)) : K :=
  ∑ p : Fin P.k, fold (P.wP (fun _ => 1) 22) x j (fun i => P.w7 s p (i 0)) i *
    fold (P.wS fun _ => 1) x j (fun i => fold (P.wS mY) (xs s 18) 4 (P.fx f (i 0) p) fun _ => 0) i
def al (p : ℕ) : K := ∑ u : Fin 2, P.Λ 2 u (s 22 0) / P.a 22 u * P.w7 s p u
def ga (r : Rw P.na) : K := (∏ t, P.wS mY t (xs s 18 t) (r.1.2 t)) * P.Λ 2 r.1.1 (s 22 0)
end tail

/-- the polynomial of a round; f = rows from place 32 on, id = idle pads -/
def poly (u f : P.Tb) (id : Fin 4 → K) : Rd → K × K → K :=
  let S := P.st h fun n => P.tA h (P.wit u) n + P.nu (P.lc h n) istar * id n
  let s := P.lc h 3
  fun
  | .inl (n, t) => (phQ (P.rr h n)).h (P.valQ (P.eta h) (3 - n) (S n) (P.wit u) (P.bits f)) (xs (P.lc h n) 0) t
  | .inr (.inl (n, t)) => (P.phR (fun _ => 3) 6).h
      (P.valR (P.eta h) (3 - n) (S n) (P.wit u) (xs (P.lc h n) 0) (id n)) (xs (P.lc h n) 6) t
  | .inr (.inr (.inl t)) => (P.phR mY 13).h
      (P.val5 ((S 4).2 call0) fun y b => ∑ I, eqQ (xs s 0) I * P.bits f I y b) (xs s 13) t
  | .inr (.inr (.inr (.inl t))) => (P.phR mY 18).h (P.val6 s f) (xs s 18) t
  | .inr (.inr (.inr (.inr t))) => (P.phR (fun _ => 1) 22).h (P.val7 s f) (xs s 22) t
def tv (u f : P.Tb) (id : Fin 4 → K) : Wi → K
  | .inl i => P.Qs (P.rr h 0) (P.U0 fun i => h i) (P.wit u) i
  | .inr ⟨ρ, e⟩ => cof (dg ρ) (P.poly h u f id ρ) e.1
def facR : ∀ ρ : Rd, Mo (dg ρ) → K
  | .inl (n, t) => (phQ (P.rr h n)).fac (xs (P.lc h n) 0) t
  | .inr (.inl (n, t)) => (P.phR (fun _ => 3) 6).fac (xs (P.lc h n) 6) t
  | .inr (.inr (.inl t)) => (P.phR mY 13).fac (xs (P.lc h 3) 13) t
  | .inr (.inr (.inr (.inl t))) => (P.phR mY 18).fac (xs (P.lc h 3) 18) t
  | .inr (.inr (.inr (.inr t))) => (P.phR (fun _ => 1) 22).fac (xs (P.lc h 3) 22) t
/-- λ at the pads -/
def fac : Wi ⊕ Fin 4 → K
  | .inl (.inl i) => P.eta h ^ i.val * Mv (P.eta h)
  | .inl (.inr ⟨ρ, e⟩) => P.facR h ρ e.1
  | .inr n => P.lc h n 12 0 * P.nu (P.lc h n) istar
/-- the verifier's v at step 7, from the statement x and the words (s, a, padded words) -/
def vv (x : Fin 8 → K) (pb : ((Fin 16 → K) × (Fin 4 → K)) × (Wi → K)) : K :=
  ∑ i, P.fac h (.inl i) * pb.2 i + ∑ n : Fin 4, P.lc h n 12 0 * pb.1.2 n + ∑ w, pc (P.lc h 0) w * x w
  + ∑ b, fold (P.wP mY 13) (xs (P.lc h 3) 13) 4 ((P.st h pb.1.2 4).2 call0 · b) (fun _ => 0) * pb.1.1 b
  + frob (P.lc h 3) fun e => ∑ b, algebraMap F K (P.b b) * pb.1.1 b ^ e

/-! step 0 -/
variable {L : Type} [Field L] [Algebra F L] (ξ : Fin P.ϱ → L × L)
def XL (c : ℕ) : L[X] := (P.X c).map (algebraMap F L)
def zz (i : ℕ) : L[X] := ∑ j, C ((ξ j).1 * (ξ j).2 ^ i) * P.XL j
/-- symbols of the w rows over F from those of data and ring rows, π and μ -/
def rows (o : Rw P.na → F) (π μ : K) : Rw P.na ⊕ Fin 8 ⊕ Fin 8 → F :=
  Sum.elim o (Sum.elim (P.bK.repr π) (P.bK.repr μ))
/-- g = f₀ + ∑ z_i f_i -/
def gpoly (x : P.Tb × (Fin P.k → K) × (Fin P.k → K) × (Fin (P.k + P.ϱ - 1) → L)) : L[X] :=
  ∑ p, C (x.2.2.2 p) * P.XL p + ∑ i, P.zz ξ (P.num i) *
    ∑ p : Fin P.k, C (algebraMap F L (P.rows (x.1 · p) (x.2.1 p) (x.2.2.1 p) i)) * P.XL p
end Prog
end MaskedHiding.LeafRounds
