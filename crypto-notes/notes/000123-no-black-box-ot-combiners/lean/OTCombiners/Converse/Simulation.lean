import OTCombiners.Converse.Efficiency
import OTCombiners.Background.Negligible
/-!
# Reductions with coins

A reduction reads inputs and tapes for all runs from its coins, and plays both parties with the help of the candidates.
Fixing the coins in the best way turns it into a reduction with advice.
-/
noncomputable section
namespace OTCombiners
open Complexity

variable {m K n : ℕ} {s : Shape}

/-- An adversary without a time bound has no use for coins. -/
theorem OT.BrokenOnAverage.exists_brokenBy {P : OT s} {p : Party} {Z : RandomAdversary} (h : P.BrokenOnAverage p Z) :
    ∃ z, P.BrokenBy p z := by
  choose best le using fun κ => (Z κ).exists_ex_le fun z => P.advantage p z κ + P.error κ
  refine ⟨fun v => best v.κ v, NonNegligible.of_le h fun κ _ => (le κ).trans_eq ?_⟩
  cases p <;> rfl

/-- **Uniform reductions break no more than reductions with advice.** The best coins are good advice. -/
theorem brokenBy_subset_broken (ℛ : Set (UniformReduction (Call m ⊕ View))) (candidates : Fin m → OT s)
    (Z : View → Bool) : brokenBy ℛ candidates (fun _ => .pure Z) ⊆ broken candidates Z := by
  intro j
  simp only [brokenBy, broken, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨p, R, -, h⟩
  choose coins best using fun κ => (unif (Tape (R.coins κ))).exists_ex_le fun coins => (candidates j).advantage p
    (fun v => R.algorithm.run (Sum.elim (call candidates) fun v => [Z v]) (List.ofFn coins, v)) κ +
      (candidates j).error κ
  refine ⟨p, ⟨R.algorithm, fun κ => List.ofFn (coins κ), R.fast, by simpa using polyBounded_of_polyTime R.few⟩,
    NonNegligible.of_le h fun κ _ => (best κ).trans_eq ?_⟩
  cases p <;> rfl

/-- **So a combiner with uniform reductions is a combiner in the sense of Definition 4.1.** -/
theorem IsUniformCombiner.isCombiner {𝒜 ℬ : Set (Finset (Fin m))} {C ℛ} (h : IsUniformCombiner 𝒜 ℬ s C ℛ)
    (h𝒜 : IsAdversaryStructure 𝒜) (hℬ : IsAdversaryStructure ℬ) : IsCombiner 𝒜 ℬ s C :=
  ⟨h.fast, fun candidates correct Z => (h.secure candidates correct fun _ => .pure Z).imp
    (fun secure attack mem => secure attack (h𝒜.closed (brokenBy_subset_broken ℛ candidates Z) mem))
    fun secure attack mem => secure attack (hℬ.closed (brokenBy_subset_broken ℛ candidates Z) mem)⟩

namespace Converse

/-! ## Inputs from coins -/

/-- The three input bits and the two tapes of the run `r`. -/
def draw (n : ℕ) (coins : Bitstring) (r : Fin K) : Inputs n :=
  ((fun b => (piece (2 * n + 3) r coins).getD b.toNat false, fit ((piece (2 * n + 3) r coins).drop 3)),
    ((piece (2 * n + 3) r coins).getD 2 false, fit ((piece (2 * n + 3) r coins).drop (3 + n))))

theorem draw_bijective :
    Function.Bijective fun coins : Tape (K * (2 * n + 3)) => (draw n (List.ofFn coins) : Fin K → Inputs n) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun e => ?_, ?_⟩
  · let written (r : Fin K) : Bitstring :=
      (e r).bit false :: (e r).bit true :: (e r).choice :: (List.ofFn (e r).1.2 ++ List.ofFn (e r).2.2)
    have length (r) : (written r).length = 2 * n + 3 := by simp [written]; omega
    refine ⟨fit (join (2 * n + 3) written), funext fun r => ?_⟩
    simp only [draw, ofFn_fit, pad_of_eq (length_join _), piece_join, pad_of_eq (length r)]
    refine Prod.ext (Prod.ext (funext (Bool.rec rfl rfl)) (funext fun i => ?_)) (Prod.ext rfl (funext fun i => ?_))
    · simp [written, fit, List.getElem?_append_left]
    · simp [written, fit, Nat.add_comm 3 n]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_pow, ← pow_mul]
    ring

theorem draw_view (κ : ℕ) (coins : Bitstring) (r : Fin K) : ∀ p l, (draw n coins r).view κ p l = match p with
    | .alice => ⟨κ, [(piece (2 * n + 3) r coins).getD 0 false, (piece (2 * n + 3) r coins).getD 1 false],
        pad n ((piece (2 * n + 3) r coins).drop 3), l⟩
    | .bob => ⟨κ, [(piece (2 * n + 3) r coins).getD 2 false], pad n ((piece (2 * n + 3) r coins).drop (3 + n)), l⟩
  | .alice, _ => congrArg (View.mk _ _ · _) ofFn_fit
  | .bob, _ => congrArg (View.mk _ _ · _) ofFn_fit

/-! ## Polynomial time with the candidates and the adversary as an oracle -/

variable {α : Type} {e : α → Complexity.Tree} {candidates : α → Fin m → OT s} {Z : α → View → Bool}

theorem oTime_pi {Q β : Type} [Coded Q] [Coded β] [Inhabited β] {O : α → Q → Bitstring} {f : α → Fin K → β}
    (h : ∀ r, OTime e (f · r) O) : OTime e f O := by
  have list : OTime e (fun a => List.ofFn (f a)) O := by
    induction K with
    | zero => exact PTime.nil.oTime
    | succ K ih =>
      simp only [List.ofFn_succ]
      exact ((h 0).pair (ih fun r => h r.succ)).apply (fun _ p => p.1 :: p.2) (by polytime)
  exact (list.apply (fun _ l (r : Fin K) => l.getD r default) (by polytime)).congr fun a => by simp

theorem oTime_output (j : Fin m) {v : α → View} (hv : PTime e v) :
    OTime e (fun a => [(candidates a j).output (v a)]) fun a => Sum.elim (call (candidates a)) fun v => [Z a v] :=
  OTime.ask_of_short (O := fun a => Sum.elim (call (candidates a)) fun v => [Z a v])
    (q := fun a => .inl (j, .inr (v a))) (by polytime) ((Bounded.const Bool).psize_list (.const 1))

theorem oTime_adversary {v : α → View} (hv : PTime e v) :
    OTime e (fun a => [Z a (v a)]) fun a => Sum.elim (call (candidates a)) fun v => [Z a v] :=
  OTime.ask_of_short (O := fun a => Sum.elim (call (candidates a)) fun v => [Z a v])
    (q := fun a => .inr (v a)) (by polytime) ((Bounded.const Bool).psize_list (.const 1))

theorem oTime_next (hs : s.IsPolyTime) (j : Fin m) {v : α → View} (hv : PTime e v) :
    OTime e (fun a => List.ofFn ((candidates a j).next (v a)))
      fun a => Sum.elim (call (candidates a)) fun v => [Z a v] :=
  have length : PTime e fun a => s.length (v a).κ := by have := hs.length; polytime
  OTime.ask_of_short (O := fun a => Sum.elim (call (candidates a)) fun v => [Z a v])
    (q := fun a => .inl (j, .inl (v a))) (by polytime)
    ((Bounded.const Bool).psize_list (length.pbound.of_le fun _ => List.length_ofFn.le))

/-- **Playing both parties.** -/
theorem oTime_view (hs : s.IsPolyTime) (j : Fin m) (p : Party) (r : Fin K) {κ : α → ℕ} {coins : α → Bitstring}
    (hκ : PTime e κ) (hc : PTime e coins) :
    OTime e (fun a => (candidates a j).view (κ a) p (draw _ (coins a) r))
      fun a => Sum.elim (call (candidates a)) fun v => [Z a v] := by
  obtain ⟨_, _, _⟩ := id hs
  have view (q : Party) {I : Type} {c : I → Complexity.Tree} {κ : I → ℕ} {coins : I → Bitstring}
      {l : I → List Bitstring} (_ : PTime c κ) (_ : PTime c coins) (_ : PTime c l) :
      PTime c fun a => (draw (s.tape (κ a)) (coins a) r).view (κ a) q (l a) := by
    cases q <;> simp only [draw_view] <;> polytime
  have messages : PTime e fun a => s.messages (κ a) := by polytime
  have length : PTime e fun a => s.length (κ a) := by polytime
  have transcript := OTime.recurrence_of_small (O := fun a => Sum.elim (call (candidates a)) fun v => [Z a v])
    (σ := fun a => (candidates a j).transcript (κ a) (draw _ (coins a) r))
    (fun a i l => l ++ [List.ofFn ((candidates a j).next ((draw _ (coins a) r).view (κ a) (speaker i) l))])
    (fun _ _ _ => rfl) messages PTime.nil
    ((oTime_next (candidates := fun x : Σ _ : Σ _ : α, ℕ, List Bitstring => candidates x.1.1) hs j
      (v := fun x => (draw _ (coins x.1.1) r).view (κ x.1.1) (speaker x.1.2) x.2) ?_).apply
      (fun x next => x.2 ++ [next]) (by polytime))
    (b := fun a => s.messages (κ a) * (s.length (κ a) * 4 + 1 + 1) + 1)
    ((messages.pbound.mul (((length.pbound.mul (.const 4)).add (.const 1)).add (.const 1))).add (.const 1))
    fun a i hi => (codeLength_eq _).ge.trans <| codeLength_list_le (by simpa using hi) fun x hx =>
      codeLength_bitstring_le (OT.length_of_mem_transcript _ _ _ x hx).le
  · exact transcript.apply (fun a l => (draw _ (coins a) r).view (κ a) p l) (view p hκ.weaken hc.weaken .var)
  · have views (q) := view q (hκ.weaken (ι := fun _ => ℕ)).weaken hc.weaken.weaken (.var (ι := fun _ => List Bitstring))
    refine PTime.congr (PTime.ite (c := fun x => x.1.2 % 2 = 0) (by polytime) (views .bob) (views .alice)) fun x => ?_
    rw [speaker]
    split_ifs <;> rfl

end Converse
end OTCombiners
