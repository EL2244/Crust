import tools.PartAdvice
/-! The advice for the circuits of the pool, with several seats a signature check. -/
namespace Tools
open CompiledCircuits CompiledCircuits.DerivationTables
variable [S : Shp] (a : Nat → Adv)
/-- f, v, xb: the frames, the layouts of the children's verifiers and the wide blocks with a second output half -/
def adP (f : Nat → Ad) (v : Nat → Lay) (xb : Nat → Nat → Bool) : AdP where
  f := f
  a i := (a i).get "app"
  w i n := (a i).get s!"row{n}"
  r i n := (a i).get s!"sig{n}"
  ds _ := []
  cl := noAd
  o := noAd
  q := (a 5).inner
  j := free
  v := v
  xb := xb
  k1 _ _ := true
  k2 _ _ := true
  part i n := let k := (kids i).length; if n = 0 then (a i).get "join" else if n ≤ k then (a i).copy "kid" (n - 1) else if n = k + 1 then (a i).get "end" else (a i).copy "slots" (n - k - 2)
end Tools
