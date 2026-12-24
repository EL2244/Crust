import PathHiding.Definitions.FunctionalEncryption
import Shared.Cryptography.Indist

/-! # Keys and ciphertexts indexed by any finite sets -/

noncomputable section
namespace PathHiding.FunctionalEncryption
open Complexity Cryptography

variable {τ q q' : ℕ} {ε ε' : ℝ} {MK FK C ι κ ι' κ' : Type} (F : FunctionalEncryption τ MK FK C)

/-- Keys for all the circuits `f i` and encryptions of all the messages `x j`, under one random master key. -/
def publish [Finite ι] [Finite κ] (f : ι → Gates (Fin τ) Unit τ) (x : κ → Str τ) : Law ((ι → FK) × (κ → C)) :=
  F.setup.bind fun k => (Law.pi fun i => F.keyGen k (f i)).prod (Law.pi fun j => F.enc k (x j))

theorem publish_map [Finite ι] [Finite κ] [Finite ι'] [Finite κ'] (f : ι → Gates (Fin τ) Unit τ) (x : κ → Str τ)
    (u : ι' ≃ ι) (v : κ' ≃ κ) :
    (F.publish f x).map (fun p => (fun i => p.1 (u i), fun j => p.2 (v j))) =
      F.publish (fun i => f (u i)) fun j => x (v j) := by
  rw [publish, publish, Law.bind_map]
  refine congrArg F.setup.bind (funext fun k => ?_)
  rw [← Law.pi_map_comp (fun i => F.keyGen k (f i)) u.injective, ← Law.pi_map_comp (fun j => F.enc k (x j)) v.injective,
    Law.map_prod_map]

variable {F} [Bits FK] [Bits C]

theorem Secure.mono (h : F.Secure q ε) (hq : q' ≤ q) (hε : ε ≤ ε') : F.Secure q' ε' :=
  fun m hm n hn f x x' same => (h m (hm.trans hq) n (hn.trans hq) f x x' same).mono hq hε

theorem Secure.publish [Fintype ι] [Fintype κ] (h : F.Secure q ε) (keys : Fintype.card ι ≤ q)
    (messages : Fintype.card κ ≤ q) {f : ι → Gates (Fin τ) Unit τ} {x x' : κ → Str τ}
    (same : ∀ i j, (f i).run (x j) = (f i).run (x' j)) : F.publish f x ≈[q, ε] F.publish f x' := by
  have u := Fintype.equivFin ι
  have v := Fintype.equivFin κ
  have numbered : F.publish (fun i => f (u.symm i)) (fun j => x (v.symm j)) ≈[q, ε]
      F.publish (fun i => f (u.symm i)) fun j => x' (v.symm j) := h _ keys _ messages _ _ _ fun _ _ => same _ _
  simpa only [publish_map, Equiv.symm_apply_apply] using
    numbered.map_proj (f := fun p => (fun i => p.1 (u i), fun j => p.2 (v j)))
      ((IsProj.pi fun i => (IsProj.apply (u i)).comp IsProj.id.fst).prodMk
        (IsProj.pi fun j => (IsProj.apply (v j)).comp IsProj.id.snd))

end PathHiding.FunctionalEncryption
