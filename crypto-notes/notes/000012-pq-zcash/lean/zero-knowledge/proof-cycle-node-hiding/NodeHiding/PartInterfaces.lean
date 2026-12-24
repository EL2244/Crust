import MaskedHiding.Sweep
import Reproof.Divergences
/-! The two interfaces between the parts. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law

/-- Hiding of the proof: fed any coins, the (cut) messages have one law for all valid
tables; all columns are sealed before the first coin; each column is uniform. -/
structure Hid {X W Ω Msg C J A : Type} [AddCommGroup A] [Finite A] (I : IOP X W Ω Msg C J A) : Prop where
  pwi : I.PWI fun _ _ => True
  rnd : ∀ j, I.rnd j = 0
  leaf : ∀ x w j, I.R x w → (I.coins x w).map (fun r => I.leaf x w r [] j) = unif A

/-- An attempt as a function of statement (id, root), input, fold draws D₁ and proof draws D₂.
pt: the point of acc; att: the record; res: what the attempt releases (none: a stop or a failed Check). -/
structure Two (St In D₁ D₂ Pt Rc Ob : Type) where
  Valid : St → In → Prop
  pt : St → In → D₁ → Pt
  att : St → In → D₁ → D₂ → Rc
  res : St → Rc → Option Ob

/-- the two levels: L₁ is the ideal law of the point, L₂ that of the record -/
structure Two.Ok {St In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
    (T : Two St In D₁ D₂ Pt Rc Ob) (L₁ : St → Law Pt) (L₂ : St → Pt → Law Rc) (δ₁ δ₂ : ℝ) : Prop where
  point : ∀ st i, T.Valid st i → KLle ((unif D₁).map (T.pt st i)) (L₁ st) δ₁
  proof : ∀ st i d₁, T.Valid st i → KLle ((unif D₂).map (T.att st i d₁)) (L₂ st (T.pt st i d₁)) δ₂

/-- one attempt on uniform draws -/
def Two.one {St In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
    (T : Two St In D₁ D₂ Pt Rc Ob) (st : St) (i : In) : Law Rc :=
  (unif D₁).bind fun d₁ => (unif D₂).map (T.att st i d₁)

/-- a step: up to cap attempts with all new draws; all records and the result -/
def Two.step {St In D₁ D₂ Pt Rc Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
    (T : Two St In D₁ D₂ Pt Rc Ob) (cap : ℕ) (st : St) (i : In) : Law (List Rc × Option Ob) :=
  retry (T.one st i) (T.res st) cap
end NodeHiding
