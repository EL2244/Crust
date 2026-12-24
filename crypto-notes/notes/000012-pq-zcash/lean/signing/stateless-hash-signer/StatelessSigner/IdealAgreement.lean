import StatelessSigner.GoodParts
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
variable {t : Ty} {Q : ℕ} [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)

theorem top_pub (V : t.Ad → t.Out) : ¬ A.hid V (.inl A.top) := fun h => by
  obtain ⟨c, h1, h2, _⟩ := A.hid_up V _ h
  exact A.top_open V c h1 h2
theorem covd_F {ω : Om t Q} {u s} (h : covd A ω u s) : A.isF s := by
  obtain ⟨j, h⟩ := h; exact A.sel_F _ _ h
theorem open_pub {ω : Om t Q} {u T} (h : ∀ c ∈ A.kids T, ¬ hidc A ω u c) :
    ¬ A.hid (ω.V u) (.inl T) := fun k => by
  obtain ⟨c, h1, h2, h3⟩ := A.hid_up _ _ k
  exact h c h1 ⟨h2, fun s hs hc => h3 s hs (covd_F A hc)⟩


theorem hidc_congr {ω ω' : Om t Q} (hL : ω'.L = ω.L)
    (hV : ∀ u T, ¬ A.hid (ω.V u) (.inl T) → ω'.V u T = ω.V u T) : hidc A ω' = hidc A ω := by
  funext u c
  simp only [hidc, covd, hL, A.hid_congr _ _ (hV u)]


theorem cor_cons (q : Qry t) (a : Ans t) (θ : Hist t) (u) :
    cor ((q, a) :: θ) u ↔ q = .corrupt u ∨ cor θ u := asked_cons _ _ _
theorem ne_of_cor {q : Qry t} {a θ u u'} (h : ¬ cor ((q, a) :: θ) u) (k : q = .corrupt u' ∨ cor θ u') :
    u' ≠ u := fun e => h ((cor_cons _ _ _ _).2 (e ▸ k))
theorem ncor_tail {e : Qry t × Ans t} {θ u} (h : ¬ cor (e :: θ) u) : ¬ cor θ u :=
  fun k => h ((asked_cons _ _ _).2 (Or.inr k))

variable {ω : Om t Q} {θ : Hist t} {q : Qry t} {a : Ans t}
theorem upd2 {α β γ : Type} (f : α → β → γ) (a a' : α) (b b' : β) (v : γ) (h : ¬ (a' = a ∧ b' = b)) :
    update f a (update (f a) b v) a' b' = f a' b' := by
  by_cases k : a' = a
  · subst k; simp [update_of_ne (fun e => h ⟨rfl, e⟩)]
  · simp [update_of_ne k]
theorem setV {i : t.U × t.Ad} (v) (h2 : hidc A ω i.1 (.inl i.2)) (u T)
    (k : ¬ A.hid (ω.V u) (.inl T)) : ((lV i).set ω v).V u T = ω.V u T :=
  upd2 _ _ _ _ _ _ fun e => k (by rw [e.1, e.2]; exact h2.1)
end HashSigs.RandomFunctionGame
