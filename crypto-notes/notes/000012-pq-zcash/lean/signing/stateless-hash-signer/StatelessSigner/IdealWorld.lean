import StatelessSigner.RandomFunctionGame
import HashSignerSecurity.RomLens
/-! The ideal world of the forgery bound: independent cells. -/
open Finset BigOperators Classical
namespace HashSigs.RandomFunctionGame
@[ext] structure Om (t : Ty) (Q : ℕ) where
  seed : t.U → t.Seed
  B11 : t.Seed → t.K × t.K × t.P
  B9 : t.K → t.Sec → t.Val
  B12 : t.K → t.O × t.M → t.R
  H : t.P × t.Ad × t.Msg → t.Out
  H8 : t.P × t.R × t.Out × t.M → t.Out
  k1 : t.U → t.K
  k2 : t.U → t.K
  p : t.U → t.P
  S : t.U → t.Sec → t.Val
  R : t.U → t.O × t.M → t.R
  V : t.U → t.Ad → t.Out
  L : t.U → Fin Q → t.Out
variable {t : Ty} {Q : ℕ}
abbrev Hist (t : Ty) := List (Qry t × Ans t)
def Om.world (ω : Om t Q) : World t := (ω.seed, ω.B11, ω.B9, ω.B12, ω.H, ω.H8)
def cor (θ : Hist t) (u : t.U) : Prop := asked θ (.corrupt u)
noncomputable def ins {α : Type} (l : List α) (x : α) : List α := if x ∈ l then l else l ++ [x]
/-- The new points signed by u before its corruption, oldest first. -/
noncomputable def lst : Hist t → t.U → List (t.R × t.M)
  | [], _ => []
  | (.sign u' _ m, .sig _ _ r _) :: θ, u => if u' = u ∧ ¬ cor θ u then ins (lst θ u) (r, m) else lst θ u
  | _ :: θ, u => lst θ u
variable [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)
def covd (ω : Om t Q) (u : t.U) (s : t.Sec) : Prop := ∃ j, s ∈ A.sel (ω.L u j)
/-- Hidden cell of key u when the whole list is opened. -/
def hidc (ω : Om t Q) (u : t.U) (c : t.Ad ⊕ t.Sec) : Prop :=
  A.hid (ω.V u) c ∧ ∀ s, c = .inr s → ¬ covd A ω u s
def ptH (ω : Om t Q) (i : t.U × t.Ad) : t.P × t.Ad × t.Msg :=
  (ω.p i.1, i.2, mk (A.msg (ω.V i.1) (ω.S i.1) i.2))
def listedAt (ω : Om t Q) (θ : Hist t) (i : t.U × Fin Q) (x : t.P × t.R × t.Out × t.M) : Prop :=
  (lst θ i.1)[i.2.1]? = some (x.2.1, x.2.2.2) ∧ ω.p i.1 = x.1 ∧ ω.V i.1 A.top = x.2.2.1
noncomputable def h8 (ω : Om t Q) (θ : Hist t) := ovr (listedAt A ω θ) (fun i => ω.L i.1 i.2) ω.H8

def Good (ω : Om t Q) : Prop :=
  Function.Injective ω.seed ∧ Function.Injective ω.k1 ∧ Function.Injective ω.k2 ∧
  Function.Injective ω.p ∧ Function.Injective fun u => ω.V u A.top

def bad1 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ u, ¬ cor θ u ∧ q = .b11 (ω.seed u)
def bad2 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ u, ¬ cor θ u ∧ q = .b9 (ω.k1 u)
def bad3 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ u, ¬ cor θ u ∧ q = .b12 (ω.k2 u)
def bad4 (ω : Om t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.O × t.M,
  (¬ cor θ i.1 ∧ ¬ asked θ (.sign i.1 i.2.1 i.2.2)) ∧
  (Function.Injective ω.p ∧ ∃ vk, q = .ev8 (ω.p i.1, ω.R i.1 i.2, vk, i.2.2))

/-- Overwrite the backgrounds at honest points; the other cells keep the overwritten values. -/
noncomputable def psi (θ : Hist t) (ω : Om t Q) : Om t Q where
  seed := ω.seed
  B11 := ovr (fun u s => ω.seed u = s) (fun u => (ω.k1 u, ω.k2 u, ω.p u)) ω.B11
  B9 := ovr (fun u k => ω.k1 u = k) ω.S ω.B9
  B12 := ovr (fun u k => ω.k2 u = k) ω.R ω.B12
  H := ovr (fun i x => ptH A mk ω i = x) (fun i => ω.V i.1 i.2) ω.H
  H8 := h8 A ω θ
  k1 u := (ω.B11 (ω.seed u)).1
  k2 u := (ω.B11 (ω.seed u)).2.1
  p u := (ω.B11 (ω.seed u)).2.2
  S u := ω.B9 (ω.k1 u)
  R u := ω.B12 (ω.k2 u)
  V u T := ω.H (ptH A mk ω (u, T))
  L u j := match (lst θ u)[j.1]? with
    | some y => ω.H8 (ω.p u, y.1, ω.V u A.top, y.2)
    | none => ω.L u j

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
set_option synthInstance.maxSize 2000 in
instance : Finite (Om t Q) := Finite.of_injective
  (fun ω : Om t Q => (ω.world, ω.k1, ω.k2, ω.p, ω.S, ω.R, ω.V, ω.L)) (by
    intro a b h
    simp only [Om.world, Prod.mk.injEq] at h
    ext1 <;> tauto)
noncomputable instance : Fintype (Om t Q) := Fintype.ofFinite _
instance : Nonempty (Om t Q) := ⟨by constructor <;> exact Classical.arbitrary _⟩

/-- The draws are good except with small chance. -/
def PartGood (Q : ℕ) : Prop := pr (fun ω : Om t Q => ¬ Good A ω) ≤
  crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out)
end HashSigs.RandomFunctionGame
