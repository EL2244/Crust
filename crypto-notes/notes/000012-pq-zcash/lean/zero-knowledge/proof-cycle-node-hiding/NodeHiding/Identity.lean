import NodeHiding.IdentityAssembly
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F) (P : Circ F)
theorem ident {x : Fin 8 → K} {W : ℕ → ℕ → K} (h : Sat S P x W) (G : ℕ → F) (c : ℕ → Coin F) :
    runc S P x c (sent S P W G c) (ss S W c) = dot (W' S P c) (ff W c) + dot (GG S c) G := ident' h G c
end NodeHiding
