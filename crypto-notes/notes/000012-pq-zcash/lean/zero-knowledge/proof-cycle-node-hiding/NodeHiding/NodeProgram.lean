import NodeHiding.ProofDraws
import NodeHiding.HidingDefinitions
/-! Registry, objects, Check, the fold, the node program and its premises.
Tables and points are indexed by naturals as in the proof-system definitions; entry p of the restriction of 𝖬 to n bits is entry pos n p.
Salts have e words (e = 8 in the design). -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law

/-- the first e unpadded sum rounds on w and M from c, round e at coin + π e: point, messages, c -/
def foldP {F : Type} [Field F] (G : List (F × F) → F) (n : ℕ) (w M π : ℕ → F) (c : F) :
    ℕ → (ℕ → F) × List (F × F) × F
  | 0 => (0, [], c)
  | e + 1 =>
    let s := foldP G n w M π c e
    let h := hS n 1 (fun _ => w) (fun _ => M) s.1 e
    let m := (h.coeff 0, h.coeff 2)
    let t := G (m :: s.2.1) + π e
    (Function.update s.1 e t, m :: s.2.1, m.1 + t * (s.2.2 + m.2) + t ^ 2 * m.2)

/-- an object; the rank follows from the id -/
structure Obj (Id Rt F Pf : Type) where
  id : Id
  root : Rt
  acc : (ℕ → F) × F
  pf : Pf

/-- children and data -/
abbrev Inp (Id Rt F Pf Dt : Type) := List (Obj Id Rt F Pf) × Dt
/-- π, κ°, k°, s°; an id reads the first n° entries of π -/
abbrev Pads (K F : Type) (e : ℕ) := (Fin 54 → F) × (Fin (4 + e - 1) → K) × (Fin 4 → K) × (Fin e → K)

/-- A registry.  All hashes are any functions; the key is fixed inside them. -/
structure Reg (K F Id Rt Pf Dt Z : Type) (e : ℕ) where
  rank : Id → ℕ
  slots : Id → List (Set Id)
  hides : Id → Prop
  n : Id → ℕ
  M : ℕ → F
  agg : Id → ℕ → Rt → (ℕ → F) × F → Fin 4 → K
  wid : Id → K
  wrk : ℕ → K
  wt : Id → (Fin 8 → K) → Pf → Bool → ℕ → F          -- the weights of the two claims that V° leaves
  V : Id → (Fin 8 → K) → Pf → (Bool → F) → Prop      -- V° run with values for them
  app : Id → List Rt → Dt → Rt → Prop                -- the application step passes and outputs the root
  H'' : Id → (ℕ → F) → Fin 4 → K
  H' : (Fin 4 → K) × (Fin e → K) → Z
  G : Id × Rt → Inp Id Rt F Pf Dt → (Fin (4 + e - 1) → K) → (Fin 4 → K) → Z → List (F × F) → F
  n_le : ∀ i, n i ≤ 54
  slot_le : ∀ i, ∀ S ∈ slots i, ∀ j ∈ S, rank j ≤ rank i ∧ n j ≤ n i
  pos : ℕ → ℕ → ℕ
  pos_ok : ∀ i j, n j ≤ n i → ∀ p < 2 ^ n j, ∃! q, q < 2 ^ n i ∧ pos (n i) q = pos (n j) p

/-- the layout in which a restriction is an initial segment -/
theorem pos_first {Id : Type} (n : Id → ℕ) : ∀ i j, n j ≤ n i → ∀ p < 2 ^ n j, ∃! q, q < 2 ^ n i ∧ q = p :=
  fun _ _ h p l => ⟨p, ⟨l.trans_le (Nat.pow_le_pow_right two_pos h), rfl⟩, fun _ e => e.2⟩

namespace Reg
variable {K F Id Rt Pf Dt Z : Type} [Field K] [Field F] {e : ℕ} (R : Reg K F Id Rt Pf Dt Z e)

/-- x = (1, H_agg, id, rank, 0) -/
def hdr (i : Id) (r : Rt) (acc : (ℕ → F) × F) : Fin 8 → K :=
  let h := R.agg i (R.rank i) r acc
  ![1, h 0, h 1, h 2, h 3, R.wid i, R.wrk (R.rank i), 0]
/-- the restriction of 𝖬 to n bits -/
def tab (n p : ℕ) : F := R.M (R.pos n p)
/-- ⟨w, 𝖬⟩ on n bits -/
def val (n : ℕ) (w : ℕ → F) : F := ∑ p ∈ range (2 ^ n), w p * R.tab n p
/-- weights on n bits, moved to their places among n' bits -/
def lift (n n' : ℕ) (w : ℕ → F) (q : ℕ) : F := ∑ p ∈ range (2 ^ n), if R.pos n' q = R.pos n p then w p else 0
def wts (o : Obj Id Rt F Pf) := R.wt o.id (R.hdr o.id o.root o.acc) o.pf
/-- header and V° with the true values of its claims -/
def Runs (o : Obj Id Rt F Pf) : Prop :=
  R.V o.id (R.hdr o.id o.root o.acc) o.pf fun b => R.val (R.n o.id) (R.wts o b)
def Check (o : Obj Id Rt F Pf) : Prop := R.Runs o ∧ o.acc.2 = ext (R.n o.id) o.acc.1 (R.tab (R.n o.id)) 0
/-- the three claims of a child, on n' bits: its accumulator, then the two of V° -/
def claims (n' : ℕ) (o : Obj Id Rt F Pf) : List ((ℕ → F) × F) :=
  let up := R.lift (R.n o.id) n'
  [(up (eqn (R.n o.id) o.acc.1), o.acc.2), (up (R.wts o false), R.val (R.n o.id) (R.wts o false)),
    (up (R.wts o true), R.val (R.n o.id) (R.wts o true))]

variable (st : Id × Rt) (inp : Inp Id Rt F Pf Dt)
def Valid : Prop := R.hides st.1 ∧ List.Forall₂ (fun S o => o.id ∈ S ∧ R.Check o) (R.slots st.1) inp.1 ∧
  R.app st.1 (inp.1.map Obj.root) inp.2 st.2
/-- the children fill the slots, have no higher rank and run -/
def KidsRun : Prop := List.Forall₂ (fun S o => o.id ∈ S ∧ R.rank o.id ≤ R.rank st.1 ∧ R.Runs o) (R.slots st.1) inp.1

/-- 𝗐 and the rounds, for the coins G and the pad π -/
def foldG (G : List (F × F) → F) (π : ℕ → F) : (ℕ → F) × (ℕ → F) × List (F × F) × F :=
  let cl := inp.1.flatMap (R.claims (R.n st.1))
  let w := fun p => ∑ i ∈ range cl.length, G [] ^ i * (cl.getD i 0).1 p
  (w, foldP G (R.n st.1) w (R.tab (R.n st.1)) π (∑ i ∈ range cl.length, G [] ^ i * (cl.getD i 0).2) (R.n st.1))
def fold (d : Pads K F e) :=
  let π := nat fun i : Fin (R.n st.1) => nat d.1 i
  R.foldG st inp (R.G st inp d.2.1 d.2.2.1 (R.H' (R.H'' st.1 π + d.2.2.1 + hankel d.2.1 d.2.2.2, d.2.2.2))) π
def pt (d : Pads K F e) : ℕ → F := if R.slots st.1 = [] then 0 else (R.fold st inp d).2.1
def acc (i : Id) (p : ℕ → F) : (ℕ → F) × F := if R.slots i = [] then (0, R.tab (R.n i) 0) else (p, ext (R.n i) p (R.tab (R.n i)) 0)
/-- the assertion 𝗐~(𝗉) v = c -/
def Final (d : Pads K F e) : Prop :=
  let o := R.fold st inp d
  ext (R.n st.1) o.2.1 o.1 0 * ext (R.n st.1) o.2.1 (R.tab (R.n st.1)) 0 = o.2.2.2
def pub (d : Pads K F e) : Fin 8 → K := R.hdr st.1 st.2 (R.acc st.1 (R.pt st inp d))
end Reg

inductive Kind | kidsRun | defines | final | applies

/-- the node programs: their assertions on values, by kind, and the table written -/
structure Prog (K F Id Rt Pf Dt As W : Type) (e : ℕ) where
  kind : Id → As → Kind
  holds : Id × Rt → Inp Id Rt F Pf Dt → Pads K F e → As → Prop
  table : Id × Rt → Inp Id Rt F Pf Dt → Pads K F e → W

variable {K F Id Rt Pf Dt Z As W Ω Msg C J : Type} [Field K] [Field F] {a e : ℕ}
/-- PremS: on checked children each assertion ("the part ends" is one) follows from its part; those
of the child check and the application step read no draw -/
def PremS (R : Reg K F Id Rt Pf Dt Z e) (P : Prog K F Id Rt Pf Dt As W e) : Prop := ∀ st inp d s, R.hides st.1 →
  (∀ o ∈ inp.1, R.Check o) → (match P.kind st.1 s with
    | .kidsRun => R.KidsRun st inp
    | .defines => True
    | .final => R.Final st inp d
    | .applies => R.app st.1 (inp.1.map Obj.root) inp.2 st.2) → P.holds st inp d s
/-- PremC: the circuit premise; the rest of it is the definitions of claims, foldP and prec -/
def PremC (R : Reg K F Id Rt Pf Dt Z e) (P : Prog K F Id Rt Pf Dt As W e) (Sat : Id → (Fin 8 → K) → W → Prop) : Prop :=
  ∀ st inp d, R.hides st.1 → (∀ s, P.holds st inp d s) → Sat st.1 (R.pub st inp d) (P.table st inp d)

/-- registry, programs, proofs, hashes; out gives the wire bytes or a stop from x and the record -/
structure Node (K F Id Rt Pf Dt Z As W Ω Msg C J : Type) (a e : ℕ) where
  R : Reg K F Id Rt Pf Dt Z e
  P : Prog K F Id Rt Pf Dt As W e
  I : Id → IOP (Fin 8 → K) W Ω Msg C J (Fin a → K)
  h : Id → Hsh (Fin 8 → K) Msg C J K Z a e
  out : Id → (Fin 8 → K) → PRec Msg C J K Z a e → Option Pf

/-- The record of an attempt is acc and the record of the proof.  res: none is a stop; else the step
ends, with the object if Check passes. -/
def Node.two (N : Node K F Id Rt Pf Dt Z As W Ω Msg C J a e) :
    Two (Id × Rt) (Inp Id Rt F Pf Dt) (Pads K F e) (Dr Ω J K a e) (ℕ → F)
      (((ℕ → F) × F) × PRec Msg C J K Z a e) (Option (Obj Id Rt F Pf)) where
  Valid := N.R.Valid
  pt := N.R.pt
  att st inp d₁ d₂ := (N.R.acc st.1 (N.R.pt st inp d₁),
    prec (N.I st.1) (N.h st.1) (N.R.pub st inp d₁) (N.P.table st inp d₁) d₂)
  res st rc := (N.out st.1 (N.R.hdr st.1 st.2 rc.1) rc.2).map fun π =>
    (some ⟨st.1, st.2, rc.1, π⟩).filter fun o => N.R.Check o

/-- the premises of the hiding theorem; hid is what the zero condition gives for the proof system -/
structure Node.Prem [Finite K] [Finite Ω] [Nonempty Ω] (N : Node K F Id Rt Pf Dt Z As W Ω Msg C J a e) : Prop where
  hid : ∀ i, N.R.hides i → Hid' (N.I i)
  S : PremS N.R N.P
  C : PremC N.R N.P fun i => (N.I i).R
end NodeHiding
