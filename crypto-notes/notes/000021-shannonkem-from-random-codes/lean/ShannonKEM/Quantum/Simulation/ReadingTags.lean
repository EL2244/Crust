import ShannonKEM.Quantum.Simulation.TagEnds
/-!
# Decapsulation from the tag

After the change of the tags, every valid ciphertext carries its message. So a search through all
messages has only one candidate.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
variable {P : Params} {u : ℕ} {split : Fin u ⊕ Fin P.m ≃ Fin 1088} {seed : Seed}
  {H H' : P.Hash} {G : Pads P u}

theorem restOf_carrier (x : P.Point) (rest) : restOf split (carrier split G x rest) = rest :=
  funext fun _ => by rw [restOf, carrier, Equiv.symm_apply_apply, Sum.elim_inl]

theorem messageOf_encrypt (agree : Agree 5 H' (changeTags split seed H G)) (y) (x : P.Point) :
    messageOf split G (encrypt H' (seed ⧺ y) x) = x ∘ inr := by
  have salt : saltOf (encrypt H' (seed ⧺ y) x) = x ∘ inl := rfl
  have second := isSecond_coinsInput (seed := seed) H' x
  rw [messageOf, salt, tagEnd_encrypt, agree _ second.fields.1, changeTags, ite_eq_left second, restOf_carrier,
    coinsInput, pointOf_hashInput]
  simp only [carrier, Equiv.symm_apply_apply, Sum.elim_inr]
  exact Chain.add_add_cancel _ _

/-- **Decapsulation with changed tags.** The search for the message has only one candidate. -/
theorem recoverBySearch_eq (Δ : Changes P) (y) (ct : P.Ciphertext) :
    recoverBySearch (addToRows (changeTags split seed H G) seed Δ) (seed ⧺ y) ct =
      if encrypt (addToRows (changeTags split seed H G) seed Δ) (seed ⧺ y)
        (saltOf ct ⧺ messageOf split G ct) = ct
      then some (preKey (addToRows (changeTags split seed H G) seed Δ) (seed ⧺ y)
        (saltOf ct ⧺ messageOf split G ct)) else none := by
  have carried := messageOf_encrypt (split := split) (seed := seed) (H := H) (G := G)
    (H' := addToRows (changeTags split seed H G) seed Δ) (fun _ use => addToRows_of_use _ _ _ (by omega)) y
  generalize addToRows (changeTags split seed H G) seed Δ = H' at carried ⊢
  unfold recoverBySearch
  generalize found : List.find? _ _ = result
  cases result with
  | none =>
    exact (ite_eq_right fun h =>
      List.find?_eq_none.1 found (messageOf split G ct) (by simp) (decide_eq_true h)).symm
  | some μ =>
    have valid : encrypt H' (seed ⧺ y) (saltOf ct ⧺ μ) = ct := by simpa using List.find?_some found
    have message : messageOf split G ct = μ := by rw [← valid, carried]; rfl
    rw [message, ite_eq_left valid]
    rfl

end ShannonKEM.KEM.Simulation
