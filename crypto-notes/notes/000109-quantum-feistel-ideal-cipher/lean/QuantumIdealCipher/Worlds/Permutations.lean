import QuantumIdealCipher.Worlds.Interfaces

/-! # An ideal cipher is a uniformly random oracle

The oracles of an invertible shape correspond one to one to the families of permutations. Three of the four ideal
objects of the theorems are of this kind. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {n : ℕ} {K X V : Type} (inv : σ.invertible = true)
include inv

theorem Point.entry_point_not (z : Point σ V) (a : σ.Block V) :
    (z.entry a).point (!z.back) = ⟨!z.back, z.tag, Sum.elim (fun l => z.word (.inl l)) a⟩ := by
  refine Point.ext rfl rfl (funext fun i => ?_)
  cases i <;> simp [Point.entry, Entry.point, Shape.asked, inv]

theorem Point.entry_answer_not (z : Point σ V) (a : σ.Block V) :
    (z.entry a).answer (!z.back) = fun l => z.word (.inr l) := by
  funext l
  simp [Point.entry, Entry.answer, Shape.answered, inv]

/-- A backward query undoes a forward one, and conversely. -/
theorem Oracle.answer_not (O : Oracle σ V) (back tag key x) :
    O.answer ⟨!back, tag, Sum.elim key (O.answer ⟨back, tag, Sum.elim key x⟩)⟩ = x := by
  have consistent := O.consistent ⟨back, tag, Sum.elim key x⟩ (!back)
  rwa [Point.entry_point_not inv ⟨back, tag, _⟩, Point.entry_answer_not inv ⟨back, tag, _⟩] at consistent

/-- A family of permutations as an oracle. -/
def Oracle.ofPerms (π : σ.Tag × (Fin σ.keyWords → V) → Equiv.Perm (σ.Block V)) : Oracle σ V where
  answer z :=
    let chosen := π (z.tag, fun l => z.word (.inl l))
    (if z.back then chosen.symm else chosen) fun l => z.word (.inr l)
  consistent z back := by
    rcases Bool.eq_or_eq_not back z.back with rfl | rfl
    · rw [z.entry_point, z.entry_answer]
    · rw [z.entry_point_not inv, z.entry_answer_not inv]
      cases z.back <;> simp

section
variable (key : K ≃ σ.Tag × (Fin σ.keyWords → V)) (block : X ≃ σ.Block V)

/-- An oracle as a cipher, whose keys are a tag and some words, and whose blocks are words. -/
def Oracle.asCipher (O : Oracle σ V) (z : Bool × K × X) : X :=
  block.symm (O.answer ⟨z.1, (key z.2.1).1, Sum.elim (key z.2.1).2 (block z.2.2)⟩)

theorem Oracle.asCipher_not (O : Oracle σ V) (back : Bool) (k : K) (x : X) :
    O.asCipher key block (!back, k, O.asCipher key block (back, k, x)) = x := by
  simp [asCipher, O.answer_not inv]

/-- The oracles are the families of permutations. -/
def Oracle.equivPerms : Oracle σ V ≃ (K → Equiv.Perm X) where
  toFun O k :=
    { toFun x := O.asCipher key block (false, k, x)
      invFun y := O.asCipher key block (true, k, y)
      left_inv := O.asCipher_not inv key block false k
      right_inv := O.asCipher_not inv key block true k }
  invFun E := .ofPerms inv fun k => block.symm.trans ((E (key.symm k)).trans block)
  left_inv O := by
    refine Oracle.ext (funext fun ⟨back, tag, word⟩ => ?_)
    have whole : Sum.elim (fun l => word (.inl l)) (fun l => word (.inr l)) = word := Sum.elim_comp_inl_inr word
    cases back <;> simp [ofPerms, asCipher, whole]
  right_inv E := by
    ext k x
    simp [ofPerms, asCipher]

end

/-- An ideal cipher, whose keys are a tag and some words, and whose blocks are words. -/
def Interface.ofCipher [Finite K] [Finite X] [AddCommGroup X] (key : K ≃ σ.Tag × (Fin σ.keyWords → Word n))
    (block : X ≃+ σ.Block (Word n)) : Interface σ n id (idealCipher K X) where
  registers :=
    { toFun p := ((p.1.1, (key p.1.2.1).1), Sum.elim (Sum.elim (key p.1.2.1).2 (block p.1.2.2)) (block p.2))
      invFun u :=
        ((u.1.1, key.symm (u.1.2, fun l => u.2 (.inl (.inl l))), block.symm fun l => u.2 (.inl (.inr l))),
          block.symm fun l => u.2 (.inr l))
      left_inv p := by simp
      right_inv u := Prod.ext (by simp) (funext (by rintro ((_ | _) | _) <;> simp)) }
  function := Oracle.asCipher key block.toEquiv
  law_eq φ := by
    rw [idealCipher, Law.ex_map, ← ex_unif_equiv (Oracle.equivPerms inv key block.toEquiv)]
    refine Law.ex_congr _ fun O => congrArg φ (funext fun ⟨back, k, x⟩ => ?_)
    cases back <;> rfl
  reply O p := by
    refine Prod.ext rfl (funext ?_)
    rintro (_ | _) <;> simp [Oracle.reply, Oracle.asCipher]

end QuantumIdealCipher
