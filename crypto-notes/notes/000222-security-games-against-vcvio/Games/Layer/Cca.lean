import Games.Layer.Subst
/-! Indistinguishability under chosen ciphertexts, which `Games/VCVio/Cca.lean` proves equal to the experiment of VCVio. -/
open Sylvanite
namespace Games
variable {Q M PK SK C T : Type} {R : Q → Type}

/-- An encryption scheme whose algorithms may ask the oracle `R`. -/
structure Cipher (Q : Type) (R : Q → Type) (M PK SK C : Type) where
  keygen : Comp Q R (PK × SK)
  encrypt : PK → M → Comp Q R C
  decrypt : SK → C → Comp Q R (Option M)

open Classical in
/-- Passes queries on and decrypts all ciphertexts but `barred`. -/
noncomputable def Cipher.opener (X : Cipher Q R M PK SK C) (sk : SK) (barred : Option C) :
    ∀ q : Q ⊕ C, Comp Q R (SumR R (fun _ => Option M) q)
  | .inl q => .ask q
  | .inr c => if some c = barred then .pure none else X.decrypt sk c

/-- `first` names two messages, and `second` sees the encryption of the first one if `b` holds, else of the second one. -/
noncomputable def Cipher.cca (X : Cipher Q R M PK SK C) (first : PK → Comp (Q ⊕ C) (SumR R fun _ => Option M) (M × M × T))
    (second : T → C → Comp (Q ⊕ C) (SumR R fun _ => Option M) Bool) (b : Bool) : Comp Q R Bool :=
  X.keygen.bind fun k => ((first k.1).subst (X.opener k.2 none)).bind fun o =>
    (X.encrypt k.1 (if b then o.1 else o.2.1)).bind fun c => (second o.2.2 c).subst (X.opener k.2 (some c))

end Games
