import RangeAvoidance.Encoding.Identities
import RangeAvoidance.Layers.Encodable
import RangeAvoidance.Proximity

/-!
# Encoding the solutions of quadratic constraints (Sections 10.4 and 10.5)

Merlin encodes the extension of each table and the quotient of each constraint. Arthur tests that these are close to
polynomials of low degree, and checks the identities.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α : Type} {e : α → Tree} {h : α → ℕ} {F β γ κ J : α → Type} [∀ p, Coded (F p)] [∀ p, Field (F p)]
  [∀ p, Algebra F2 (F p)] {b : ∀ p, ℕ → F p}

@[ptime] theorem ptime_site {a : ∀ p, Str (h p)} {s : α → Str 3} (hF : Arithmetic e b) (hh : PTime e h) (ha : PTime e a)
    (hs : PTime e s) : PTime e fun p => site (b p) (a p) (s p) := ptime_point hF (by ptime) (ha.finAppend hs)

variable [∀ p, Coded (β p)] [∀ p, Coded (γ p)] [∀ p, Coded (κ p)] [∀ p, Finite (κ p)]
  [∀ p, Coded (J p)] [∀ p, Finite (J p)] (hF : Arithmetic e b) (hh : PTime e h) (hb : ∀ p, Independent (b p) (h p + 3))
  (hκ : Listed e κ) (hJ : Listed e J) (c : ∀ p, J p → Constraint (h p) (κ p) (F p))
  (hc : PTime (ext e fun p => J p × F p × Around (h p) (κ p → F p)) fun x => c x.1 x.2.1 x.2.2.1 x.2.2.2)

include hF hh hb hκ hJ hc

/-- The quotients are computed in layers: extend the tables to a second coset, divide there, and extend back. -/
theorem inLayers_quotient : InLayers e fun p (u : Str (h p) → κ p → F p) (a : Str (h p)) i =>
    ((c p i).quotient (b p) u).eval (site (b p) a 0) := by
  have ⟨_, mul, inv, _, _⟩ := hF
  have extend := ((encodable_extension hF hh hb 0).inLayers.map (fun _ x => x 1) (by ptime)).each hh hκ
  have back := ((encodable_extension hF hh hb 1).inLayers.map (fun _ x => x 0) (by ptime)).each hh hJ
  refine ((extend.thenLocal hh
    (fun p a v i => c p i (site (b p) a 1) v * ((vanishing (b p) (h p)).eval (site (b p) a 1))⁻¹)
    (.lam (hJ.pull _ ptree_ext) (.mul (by ptime) (by ptime) ?_))).andThen back hh).congr fun p u a => funext fun i => ?_
  · exact PTime.substAlong (f := fun p (x : F p) => x⁻¹) inv _ (ptree_ext.pull _ ptree_ext) (by ptime)
  · simp only [Constraint.quotient, Constraint.extended_site]
    rfl

/-- Suppose that `U T` solves the constraints and shows `G T`, and that every solution shows a value of `G`. Then `G` has an
encoding. -/
theorem encodable_of_constraints [∀ p, Nonempty (β p)] (quadratic : ∀ p i, (c p i).IsQuadratic)
    {G : ∀ p, (Str (h p) → β p) → Str (h p) → γ p} {U : ∀ p, (Str (h p) → β p) → Str (h p) → κ p → F p} (hU : InLayers e U)
    (out : ∀ p, (κ p → F p) → γ p) (hout : PTime (ext e fun p => κ p → F p) fun x => out x.1 x.2)
    (solves : ∀ p T i, (c p i).Holds (b p) (U p T)) (shows : ∀ p T a, out p (U p T a) = G p T a)
    (sound : ∀ p u, (∀ i, (c p i).Holds (b p) u) → ∃ T, ∀ a, out p (u a) = G p T a) : Encodable e G := by
  have ⟨_, _, _, _, _⟩ := hF
  have tables := (hU.pair (hU.andThen (inLayers_quotient hF hh hb hκ hJ c hc) hh) hh).map
    (fun _ x => Sum.elim x.1 x.2) (by ptime)
  refine ((encodable_extension hF hh hb 0).each hh (hκ.sum hJ)).of_check tables hh
    (fun p a v => ∀ i s, c p i (site (b p) a s) (fun j k => v j (.inl k) s) =
      (vanishing (b p) (h p)).eval (site (b p) a s) * v none (.inr i) s)
    (fun p x => out p fun k => x (.inl k) 0) (by ptime <;> exact PTree.self.snd.fst) (by ptime)
    (fun p T a i s => ?_) (fun p T a => ?_) fun p S often => ?_
  · have identity := (solves p T i).identity (quadratic p i) (hb p) (site (b p) a s)
    rw [Constraint.extended_site,
      ← extension_eval (p := (c p i).quotient (b p) (U p T)) (hb p) 0 (natDegree_extension_lt _ _ _)] at identity
    rw [around_none]
    exact identity
  · simp only [eval_extension (hb p)]
    exact shows p T a
  · simp only [eval_extension (hb p)]
    refine sound p (fun a k => S a (.inl k)) fun i => (quadratic p i).holds (hb p)
      (natDegree_extension_lt (b p) 0 fun a => S a (.inr i)) (often.trans_le (Law.pr_mono _ fun a check s => ?_))
    rw [Constraint.extended_site]
    rw [around_none] at check
    exact check i s

end RangeAvoidance
