import ThreeXors.Background.Probability.HybridOverSubspaces
import ThreeXors.IndependentFactors.CopyAndOpen.AffineMapsAndPosts

/-! # Opening tables that are given

An opening is easier to build in two parts. The values of the boxes come from keys that are given, and the posts use
further keys and look uniform for every value of the given ones (`Open.Over`). If the values look uniform too, then this
realizes the opening (`Over.holds`). -/

noncomputable section

namespace Pke.IndependentFactors.Open

open Pke.Keys Classical

variable {X Cell Name : Type} [Fintype X] [Fintype Cell]

/-- A realization of an opening for given values `value κ b`. Each box has one further key, and its posts look uniform
even when `b` is fixed. -/
structure Over (ο : Open X Cell Name) {B : Cell → Type} (value : ∀ κ, B κ → Table X) (s : ℕ) (ε : ℝ) : Type 1 where
  /-- The further key of a box. The other fields are those of `Open.Maps`, with the given key as one more argument. -/
  Key : Cell → Type
  [finite : ∀ κ, Finite (Key κ)] [nonempty : ∀ κ, Nonempty (Key κ)]
  post : ∀ κ, B κ → Key κ → ο.Post κ → Table X
  pair : ∀ κ, B κ → Key κ → Name → ο.Comp → Fin 2 → Table X
  rest : ∀ κ, B κ → Key κ → Name → ο.Posts → Table X
  cof : ∀ κ, B κ → Key κ → Name → ο.L → Table X
  post_mem : ∀ κ b k i, post κ b k i ∈ Bl (ο.win κ i)
  pair_mem : ∀ κ b k x c a, pair κ b k x c a ∈ Bl (ο.pair κ x c a)
  rest_mem : ∀ κ b k x po, ο.Valid po → rest κ b k x po ∈ ο.rest κ x
  cof_mem : ∀ κ b k x l, cof κ b k x l ∈ ο.cof κ x l
  rest_posts : ∀ κ b k x, TableAffine X (rest κ b k x)
  identity : ∀ κ b k x (po : ο.Posts), po κ = post κ b k → value κ b =
    (∑ c, pair κ b k x c 0) * (∑ c, pair κ b k x c 1) + rest κ b k x po + ∑ l, ο.total po l * cof κ b k x l
  hides : ∀ κ b, law (post κ b) ≈[s, ε] ο.unif κ

attribute [instance] Over.finite Over.nonempty

variable {B : Cell → Type} {value : ∀ κ, B κ → Table X} {s : ℕ} {ε δ : ℝ}

/-- If the given values look uniform, then they also do so beside the posts, and the opening is secure. -/
theorem Over.holds {ο : Open X Cell Name} (ν : ο.Over value s ε) [∀ κ, Finite (B κ)] [∀ κ, Nonempty (B κ)]
    (mem : ∀ κ b, value κ b ∈ Bl (ο.D κ)) (hides : ∀ κ, law (value κ) ≈[s, δ] unifOn (Bl (ο.D κ))) :
    ο.Holds s (δ + ε) :=
  ⟨{ Key κ := B κ × ν.Key κ
     value κ k := value κ k.1
     post κ k := ν.post κ k.1 k.2
     pair κ k := ν.pair κ k.1 k.2
     rest κ k := ν.rest κ k.1 k.2
     cof κ k := ν.cof κ k.1 k.2
     value_mem κ _ := mem κ _
     post_mem κ _ := ν.post_mem κ _ _
     pair_mem κ _ := ν.pair_mem κ _ _
     rest_mem κ _ := ν.rest_mem κ _ _
     cof_mem κ _ := ν.cof_mem κ _ _
     rest_posts κ _ := ν.rest_posts κ _ _
     identity κ _ := ν.identity κ _ _
     hides κ := indist_law_pair (hides κ) (ν.hides κ) }⟩

end Pke.IndependentFactors.Open
