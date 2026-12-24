import StatelessSigner.LayerHop
import StatelessSigner.WholeInputBound
/-! The forgery game with random functions as a game over seeds. -/
open Finset BigOperators Classical Function
namespace HashSigs
open QuantumForgery SeedDerive
namespace Par
variable {Γ Out Y κ ν β : Type} {π : Par Γ (ν → β) Out Y} {O M Msg X Wd N : Type}
  (e : π.Enc κ O M Msg X Wd N) (mk : List (ν → β) → Msg) [Inhabited Γ] [Inhabited β] [Nonempty Out]
  [Finite Γ] [Fintype κ] [Fintype ν] [Fintype β] [Fintype O] [Fintype M] [Nonempty M]
  [Fintype Msg] [Fintype Out] [Fintype Y] [Fintype X] [Nonempty X] [Fintype Wd] [Fintype N]
local notation "K" => κ → β
/-- The forgery game, key by key. -/
@[reducible] noncomputable def Enc.base (Q : ℕ) : Game where
  F := (K → Wd × N → β) × (X → Out)
  Sd := K
  X := Option (O × M)
  Y := X ⊕ K × Wd
  A := π.AL κ N
  O := M × K × K × π.Body
  nO := ⟨(Classical.arbitrary _, default, default, ⟨default, default, default, default, default⟩)⟩
  use f s x := e.game mk (fun _ : Unit => s, f) (x.elim (.key ()) fun y => .sign () y.1 y.2)
  ev f y := e.game mk (fun _ : Unit => default, f) (y.elim .H fun z => .L z.1 z.2)
  win f s o Xs := π.Vf (e.H mk f.2) (e.H8 f.2) (e.vk mk (fun _ : Unit => s, f) ()) o.1 o.2 ∧
    ∀ c, some (c, o.1) ∉ Xs
  lim Xs := Set.ncard {y | some y ∈ Xs} ≤ Q
  lim0 := by simp
def gB {U : Type} : Qy U (Option (O × M)) (X ⊕ K × Wd) → QL U O M X Wd K
  | .use u none => .key u
  | .use u (some y) => .sign u y.1 y.2
  | .corrupt u => .corrupt u
  | .ev (.inl x) => .H x
  | .ev (.inr z) => .L z.1 z.2

end Par
end HashSigs
