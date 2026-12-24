import MaskedHiding.TraceDefs
/-! The leaf at fed coins.  DEFINITIONS ONLY.  Here true values are arbitrary functions of what they may read. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace LeafRounds

/-- bit planes, data and ring rows, places, padded words, layers, places of f₀ -/
structure Shape where
  Bt : Type
  Rw : Type
  Pl : Type
  Wi : Type
  La : Type
  P0 : Type
  [f1 : Fintype Bt] [f2 : Fintype Rw] [f3 : Fintype Pl] [f4 : Fintype Wi] [f5 : Fintype La] [f6 : Fintype P0]
  ring : Rw → Prop
  low : Pl → Prop              -- places below 32
  p31 : Pl
  p32 : Pl
  l31 : low p31
  l32 : ¬ low p32
  pd : Wi ⊕ La ↪ Pl            -- pads of words, idle pads
  pd32 : ∀ i, pd i ≠ p32
  pdl : ∀ i, low (pd i) → pd i = p31
attribute [instance] Shape.f1 Shape.f2 Shape.f3 Shape.f4 Shape.f5 Shape.f6

variable (s : Shape) (F L K In : Type) [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K]
  [Algebra F L] [Algebra (ZMod 2) K]
abbrev Tb := s.Rw → s.Pl → F
/-- rows (read at mask places only), π, μ, f₀ -/
abbrev Mask := Tb s F × (s.Pl → K) × (s.Pl → K) × (s.P0 → L)
/-- s, the a_l, the padded words -/
abbrev Pub := ((s.Bt → K) × (s.La → K)) × (s.Wi → K)
/-- symbols of a column: data and ring rows, π, μ (eight rows each, as one word), f₀ -/
abbrev Col := (s.Rw → F) × K × K × L

/-- all that program, coins and statement fix; J is the set of points -/
structure Fed (J : Type) where
  b : Basis s.Bt (ZMod 2) F
  dat : In → Tb s F
  ev : J → s.Pl → F                        -- X_c at a point
  ev0 : J → s.P0 → L
  wt : s.Rw → s.Pl → K                     -- ρ(y) eq(r, 2c + u)
  tA : In → Tb s F → s.La → K              -- folded A_l without the idle pad
  ν : s.La → K
  tv : In → Tb s F → (s.La → K) → s.Wi → K  -- true values: rows from place 32 on, idle pads
  fac : s.Wi ⊕ s.La → K                    -- λ at the pads
  α : s.Pl → K
  α0 : ∀ p, s.low p → α p = 0
  γ : s.Rw → K
  v : Pub s K → K
  β : K
  G : Mask s F L K →+ (s.P0 → L)           -- g from all rows
  G0 : ∀ τ, ∃ f0, G (0, 0, 0, f0) = τ
  back : J → (s.P0 → L) → (s.Rw → F) → K → K → L
  hback : ∀ f π μ f0 j, ∑ p, ev0 j p * f0 p = back j (G (f, π, μ, f0)) (fun r => ∑ p, ev j p * f r p)
    (∑ p, ev j p • π p) (∑ p, ev j p • μ p)

variable {s F L K In} {J T : Type} (c : Fed s F L K In J) (pt : T → J) (md : Option K) (u : In)
  (x : Mask s F L K)
def dot (a b : s.Pl → K) : K := ∑ p, a p * b p
def tab : Tb s F := fun r p => if s.low p ∨ s.ring r then x.1 r p else c.dat u r p
def hi : Tb s F := fun r p => if s.low p then 0 else tab c u x r p
def lam (p : s.Pl) : K := ∑ i, if s.pd i = p then c.fac i else 0
def Sv (f : Tb s F) (j : s.Bt) : K := ∑ r, ∑ p, c.b.repr (f r p) j • c.wt r p
def idle (l : s.La) : K := x.2.1 (s.pd (.inr l))
def av (l : s.La) : K := c.tA u (hi c u x) l + c.ν l * idle x l
def wv (i : s.Wi) : K := c.tv u (hi c u x) (idle x) i + x.2.1 (s.pd (.inl i))
def pub : Pub s K := ((Sv c (hi c u x), av c u x), wv c u x)
def ψ (f : Tb s F) (p : s.Pl) : K := ∑ r, f r p • c.γ r
def v0 : K := dot c.α (ψ c (tab c u x)) + dot (lam c) x.2.1                      -- v°
def e2 : K := dot (lam c) (ψ c (tab c u x))
/-- md = none: the prover.  md = some β°: P*(β°). -/
def e1 : K := dot c.α x.2.1 + dot (lam c) x.2.2.1 + md.elim 0 fun β0 => (c.v (pub c u x) + v0 c u x) / β0
def e3 : K := dot c.α x.2.2.1
def χ (p : s.Pl) : K := ψ c (tab c u x) p + c.β * x.2.1 p + c.β ^ 2 * x.2.2.1 p
def gv : s.P0 → L := c.G (tab c u x, x.2)
def col (j : J) : Col s F L K := (fun r => ∑ p, c.ev j p * tab c u x r p, ∑ p, c.ev j p • x.2.1 p,
  ∑ p, c.ev j p • x.2.2.1 p, ∑ p, c.ev0 j p * x.2.2.2 p)

/-- completeness: the verifier's v equals v° -/
def Complete : Prop := ∀ x, c.v (pub c u x) = v0 c u x

/-- good coins; the spans are over all ring places from 32 on and all rows -/
structure Good : Prop where
  β : c.β ≠ 0
  α : c.α s.p32 ≠ 0
  ν : ∀ l, c.ν l ≠ 0
  lam : lam c s.p31 ≠ 0
  R1 : Submodule.span (ZMod 2) (Set.range fun q : {q : s.Rw × s.Pl // s.ring q.1 ∧ ¬ s.low q.2} =>
    c.wt q.1.1 q.1.2) = ⊤
  R2 : Submodule.span F (Set.range c.γ) = ⊤
/-- places below 31 interpolate the opened points -/
def Interp : Prop := ∀ a : T → F, ∃ h : s.Pl → F, (∀ p, h p ≠ 0 → s.low p ∧ p ≠ s.p31) ∧
  ∀ t, ∑ p, c.ev (pt t) p * h p = a t

variable (s F L K T) in
abbrev Blk := (((((Pub s K × K) × K) × K) × ({p // p ≠ s.p31} → K)) × (T → (s.Rw → F) × K)) × (s.P0 → L)
instance : Nonempty (Blk s F L K T) := ⟨0⟩
/-- the nine blocks of the view; `pub` holds the first three -/
def blocks : Blk s F L K T := ((((((pub c u x, e2 c u x), e1 c md u x), e3 c x), fun p => χ c u x p.1),
  fun t => ((col c u x (pt t)).1, (col c u x (pt t)).2.1)), gv c u x)

variable (s F L K T) in
abbrev Vw := ((Pub s K × (s.P0 → L)) × (K × K × K)) × (s.Pl → K) × (T → Col s F L K)
def view : Vw s F L K T :=
  (((pub c u x, gv c u x), (e2 c u x, e1 c md u x, e3 c x)), χ c u x, fun t => col c u x (pt t))

/-- the simulator's formulas: χ(31), then μ and f₀ at the opened points -/
def fill (B : Blk s F L K T) : Vw s F L K T :=
  let pb := B.1.1.1.1.1.1; let e2 := B.1.1.1.1.1.2; let e1 := B.1.1.1.1.2; let e3 := B.1.1.1.2
  let χ : s.Pl → K := fun p => if h : p ≠ s.p31 then B.1.1.2 ⟨p, h⟩ else
    (e2 + c.β * c.v pb + c.β ^ 2 * e1 + c.β ^ 3 * e3
      + ∑ q : {p // p ≠ s.p31}, (lam c q.1 + c.β * c.α q.1) * B.1.1.2 q) / lam c s.p31
  (((pb, B.2), (e2, e1, e3)), χ, fun t =>
    let o := B.1.2 t
    let m := (∑ p, c.ev (pt t) p • χ p + ∑ r, o.1 r • c.γ r + c.β * o.2) / c.β ^ 2
    (o.1, o.2, m, c.back (pt t) B.2 o.1 o.2 m))
/-- the simulator: uniform blocks, then the formulas; no input -/
def sim [Finite F] [Finite L] [Finite K] [Finite T] : Law (Vw s F L K T) := (unif (Blk s F L K T)).map (fill c pt)
end LeafRounds
end MaskedHiding
