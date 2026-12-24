import MaskedHiding.LeafGPolynomial
import MaskedHiding.WitnessGameDefs
/-! The written-out leaf as fed data, its messages in rounds, and its interactive oracle protocol.  DEFINITIONS ONLY. -/
open Finset Classical Module Polynomial
noncomputable section
namespace MaskedHiding.LeafRounds
open Reproofs Law
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K)
  {L : Type} [Field L] [Algebra F L] {J : Type}

@[reducible] def Prog.shape : Shape where
  Bt := Fin 16
  Rw := Rw P.na
  Pl := Fin P.k
  Wi := Wi
  La := Fin 4
  P0 := Fin (P.k + P.ϱ - 1)
  ring r := 8 * P.na ≤ yv r.1.2
  low p := p.val < 32
  p31 := ⟨31, by have := P.hk; omega⟩
  p32 := ⟨32, by have := P.hk; omega⟩
  l31 := by simp
  l32 := by simp
  pd := P.pd
  pd32 i e := by
    by_cases k : i = .inl (.inl 0)
    · have := P.pdEq; rw [← k, e] at this; simp at this
    · have := P.pd1 i k; rw [e] at this; simp at this
  pdl i l := by
    by_cases k : i = .inl (.inl 0)
    · exact Fin.ext (k ▸ P.pdEq)
    · have := P.pd1 i k; omega

/-- points pF, statement x, coins ξ of step 0 and h of the later steps; an input is a table, of which
the data rows from place 32 on are read; g is sent by its coefficients -/
def Prog.fed (pF : J → F) (x : Fin 8 → K) (ξ : Fin P.ϱ → L × L) (h : ℕ → Ans K) :
    Fed P.shape F L K P.Tb J where
  b := P.b
  dat := id
  ev j p := (P.X p).eval (pF j)
  ev0 j p := algebraMap F L ((P.X p).eval (pF j))
  wt r p := P.wt (P.lc h 3) r.1.1 r.1.2 p
  tA u _ := P.tA h (P.wit u)
  ν n := P.nu (P.lc h n) istar
  tv := P.tv h
  fac := P.fac h
  α p := P.al (P.lc h 3) p
  α0 p := P.al_low _ p
  γ := P.ga (P.lc h 3)
  v := P.vv h x
  β := P.lc h 3 23 0
  G := AddMonoidHom.mk' (fun m n => (P.gpoly ξ m).coeff n) fun a b => by
    funext n; rw [P.gpoly_add, coeff_add]; rfl
  G0 := P.g_onto ξ
  back j g o π μ := ∑ n, g n * algebraMap F L (pF j) ^ n.val
    - ∑ i, (P.zz ξ (P.num i)).eval (algebraMap F L (pF j)) * algebraMap F L (P.rows o π μ i)
  hback f π μ f0 j := P.g_back ξ (pF j) f π μ f0

/-- number of steps (from g) answered before a padded word is sent -/
def Prog.time : Wi → ℕ
  | .inl _ => P.q0
  | .inr ⟨.inl (n, t), _⟩ => P.q0 + 1 + 13 * n + t
  | .inr ⟨.inr (.inl (n, t)), _⟩ => P.q0 + 1 + 13 * n + (6 + t)
  | .inr ⟨.inr (.inr (.inl t)), _⟩ => P.q + (13 + t)
  | .inr ⟨.inr (.inr (.inr (.inl t))), _⟩ => P.q + (18 + t)
  | .inr ⟨.inr (.inr (.inr (.inr t))), _⟩ => P.q + (22 + t)
variable (L) in
abbrev Prog.Wds := (Pub P.shape K × (P.shape.P0 → L)) × (K × K × K)
/-- the words sent after i steps; all others are put to 0 -/
def Prog.sel (i : ℕ) (w : P.Wds L) : P.Wds L :=
  ((((if i = P.q + 17 then w.1.1.1.1 else 0, fun n => if i = P.q0 + 1 + 13 * n + 12 then w.1.1.1.2 n else 0),
    fun k => if i = P.time k then w.1.1.2 k else 0), if i = 0 then w.1.2 else 0), if i = P.q + 23 then w.2 else 0)

variable (L J) in
/-- How answers are read, step 8, and the data of the compiler.  Calls are numbered from the commitment:
call 0 gives ξ, ζ, call i + 1 is step i, call q + 24 gives β. -/
structure Sched (Val M T Nn Sn St V : Type) [AddCommGroup V] where
  pF : J ↪ F
  co : Val → Ans K
  xi : Val → Fin P.ϱ → L × L
  grd : ℕ → Val → Prop                  -- the ground bits vanish
  xt : List Val → Val → Prop            -- any further test after β (divisors of step 8)
  tp : ℕ                                -- calls made when the points are known
  n : ℕ
  htp : P.q + 25 ≤ tp ∧ tp ≤ n
  pts : List Val → T ↪ J                -- one point a stratum
  up : List Val → (P.shape.Pl → K) → M
  up2 : List Val → (P.shape.Pl → K) → (P.shape.P0 → L) → (T → Col P.shape F L K) → M
  cap : ℕ → Nn → Prop
  num : ℕ → Sn
  nxt : Val → St
  key : Law (V →+ Col P.shape F L K)
  salt : Law V
  y0 : {y // grd (P.q + 24) y ∧ ∀ l, ¬ InL (co y l)}

variable {P} {Val M T Nn Sn St V : Type} [AddCommGroup V] (Z : Sched P L J Val M T Nn Sn St V)
namespace Sched
def hOf (cs : List Val) (j : ℕ) : Ans K := (cs.reverse[j + 1]?).elim 0 Z.co
def xiOf (cs : List Val) : Fin P.ϱ → L × L := (cs.reverse[0]?).elim 0 Z.xi
abbrev Msg (_ : Sched P L J Val M T Nn Sn St V) := P.Wds L ⊕ M ⊕ (J → Option (Col P.shape F L K))
/-- the message after the answers cs: nothing but the commitment, words of steps 0-7, words of step 8
before and after the points, the opened columns -/
def out (cs : List Val) (v : Vw P.shape F L K T) : Z.Msg :=
  if cs = [] then .inl 0 else if cs.length ≤ P.q + 24 then .inl (P.sel (cs.length - 1) v.1)
  else if cs.length < Z.tp then .inr (.inl (Z.up cs v.2.1))
  else if cs.length < Z.n then .inr (.inl (Z.up2 cs v.2.1 v.1.1.2 v.2.2))
  else .inr (.inr (Function.extend (Z.pts (pre cs Z.tp)) (fun t => some (v.2.2 t)) fun _ => none))
variable [Finite F] [Finite L] [Finite K]
/-- md = none: the prover on u; md = some β°: P*(β°) -/
def prover (x : Fin 8 → K) (md : Option K) (u : P.Tb) :
    Prover (Mask P.shape F L K) Z.Msg Val J (Col P.shape F L K) where
  mask := unif _
  msg m cs := Z.out cs (view (P.fed Z.pF x (Z.xiOf cs) (Z.hOf cs)) (Z.pts (pre cs Z.tp)) md u m)
  col m := col (P.fed Z.pF x 0 0) u m
def iop (x : Fin 8 → K) : Iop P.Tb (Mask P.shape F L K) Z.Msg Val Nn Sn St J (Col P.shape F L K) V where
  R u := P.Valid x (P.wit u)
  P := Z.prover x none
  Ps y := Z.prover x (some (Z.co y 0)) 0
  n := Z.n
  s := P.q + 24
  opens ms j := ms.head?.bind fun m => m.elim (fun _ => none) (Sum.elim (fun _ => none) fun o => o j)
  cap := Z.cap
  pass cs y := Z.grd cs.length y ∧ (∀ i, cs.length = i + 1 → P.Ok i (Z.hOf cs) (Z.co y)) ∧
    (P.q + 24 < cs.length → Z.xt cs y)
  go _ := True
  ps y := Z.grd (P.q + 24) y ∧ ∀ l, ¬ InL (Z.co y l)
  y0 := Z.y0
  num := Z.num
  nxt := Z.nxt
  key := Z.key
  salt := Z.salt
/-- the call that gives β absorbs (e₂, e₁, e₃) alone, under an injective encoding -/
def AbsorbsE {Wd Dg Rc : Type} (H : Hsh Z.Msg Val Nn St Wd J (Col P.shape F L K) V Dg Rc) : Prop :=
  ∃ enc : K × K × K ↪ Wd, ∀ k d m ms o, ms.length = P.q + 24 →
    H.ab k d (m :: ms) o = enc (m.elim Prod.snd 0)
/-- salts in K⁵, a Hankel key on m + 4 words (m = 2a + 3), distinct step numbers -/
structure Built (Z : Sched P L J Val M T Nn Sn St (Fin 5 → K)) : Prop where
  key : ∃ pack : (Fin (2 * P.na + 3) → K) ≃+ Col P.shape F L K, Z.key =
    (unif (Fin (2 * P.na + 3 + 5 - 1) → K)).map fun θ => pack.toAddMonoidHom.comp (hankel θ)
  salt : Z.salt = unif _
  num : ∀ i < Z.n, ∀ j < Z.n, Z.num i = Z.num j → i = j
end Sched
end MaskedHiding.LeafRounds
