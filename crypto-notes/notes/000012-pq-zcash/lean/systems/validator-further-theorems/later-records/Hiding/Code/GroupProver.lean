import Hiding.Code.FastForms
import Hiding.Code.BodyChecks
import Hiding.Code.Owe
import Acceptance.WalletRows.Payer
/-! The groups' prover from its parts, on a closer cl. -/
namespace ByteValidator
open Mk
def apT (f : List ByteArray) : ApTab := .can (Raws.of f).b0.k.hm
def mkB (cl : Cfg → List ByteArray → Bundle → Pg 0 (List Str)) : Prover theN.Files where
  core := coreF
  sim := simF
  ok := okB
  plain := plainB
  places := placesS
  lax c f := laxU c (.of f)
  pack f J y j := (packQ (tbOf f J[j]!.1.br J[j]!.1.step) J y j).pg
  wire _ ty m g pc y := (wireQ ty m g pc y).pg
  check f x s := (checkQ (tbOf f x.br x.step) x s).pg
  chap f ty m g pc w := (chapQ (apT f) ty m g pc w).pg
  wrap := wrapZ
  owed b c f := oweU b c (.of f)
  close := cl
  room c f := roomU c (.of f)
end ByteValidator
