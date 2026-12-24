import Validator.ValidatorProofs.GlueIface
import Validator.ValidatorProofs.Alg
import Validator.ValidatorProofs.LeafWords
import Validator.ValidatorParts.Census
/-! What the join takes from the leaf. -/
open Finset Polynomial
namespace ByteValidator
def LeafV : Prop := ∀ {X} (M : Mods X) c fl, let T := fl.tb; M.keep fl = T.keep → T.ok → T.census → T.nO ≤ 160 → T.NPW = 113 → T.NP3 ≤ 1024 →
  ∃ L : LeafI M c fl, L.ports = portsAt ∧ ∀ i : Item, i.Ok T.nco → T.okW i → let G := T.gw T.pre i; let o := i.oct T
    Low (G.w[·]!) i.st (o.places.getD · 0) ∧
    (∀ b : Body, Alg T (G.w[·]!) b.c1 b.rt b.m → b.c1.length = 1903 → L.chk i.st.norm o.ctx b.c1 b.rt (b.ms 6)) ∧
    ∀ q < 40, ∀ m1 m6 u, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) m1 m6 u → T.keep o.ctx m1 m6 (o.places.getD q 0) u
end ByteValidator
