import Games.Layer.Cca
/-! Indistinguishability under chosen plaintexts, with one challenge. `Games/VCVio/Cpa.lean` proves it equal to the experiment of VCVio. -/
open Sylvanite
namespace Games
variable {Q M PK SK C T : Type} {R : Q → Type}

/-- As `cca`, without decryptions. -/
def Cipher.cpa (X : Cipher Q R M PK SK C) (first : PK → Comp Q R (M × M × T)) (second : T → C → Comp Q R Bool) (b : Bool) : Comp Q R Bool :=
  X.keygen.bind fun k => (first k.1).bind fun o => (X.encrypt k.1 (if b then o.1 else o.2.1)).bind (second o.2.2)

end Games
