import ThreeXors.Paper.Translation.Descriptions
import ThreeXors.Paper.Translation.LocalMaps
import ThreeXors.Paper.Translation.Tuples

/-! # The assumptions in the form that the proof uses

An attacker in the proof reads one string of bits. That string is a rearrangement of what the attacker in the statements reads. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography Bridges
variable {V : Attackers} {k d : ℕ} {P : Str k → F2} {allowed : ℕ → ℕ → Prop}

/-! ## Goldreich's function -/

theorem HardToInvert.on_strings {m : ℕ → ℕ} (h : HardToInvert P m (Above allowed)) :
    InFull.GoldreichIsOneWay P (fun u => m (2 ^ u)) allowed :=
  eventually_atTop.1 <| h.mono fun u ⟨_, _, hard, above⟩ j small A hA => inverts_rarely P A <|
    hard u rfl (fun p => A (asString p)) ((((hasCircuit_iff A).1 hA).comp_proj isProj_asString).mono (above j small))

theorem Attackers.GoldreichIsPseudorandom.on_strings {ε : ℝ} (h : V.GoldreichIsPseudorandom P (outputs d) ε (Above allowed))
    (natural : V.IsNatural) :
    ∃ N, ∀ u ≥ N, ∀ j, allowed u j → V.Pseudorandom (K := Str _) (InFull.goldreich P u (2 ^ (u + u / d))) (2 ^ j) ε := by
  refine eventually_atTop.1 (h.mono fun u ⟨_, _, secure, above⟩ j small => ?_)
  rw [← outputs_two_pow]
  exact (secure u rfl).reindex natural (isProj_tupleString (two_pow_log2 u))
    (law_bijective (tupleString_bijective (two_pow_log2 u))) (fun T => funext (listOutputs_tupleString (two_pow_log2 u) P T))
    (above j small)

/-- For classical circuits, the proof counts outcomes where the statements use laws. -/
theorem isPseudorandom_of_circuits {p n m S e : ℕ} {F : Str p → Str n → Str m} (h : circuits.Pseudorandom F S (1 / e)) :
    InFull.IsPseudorandom F S e := by
  intro (A : (Fin p ⊕ Fin m → F2) → Unit → F2) hA
  refine (close_iff ..).2 (le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_)
    (h (fun x => A (Sum.elim x.1 x.2) ()) (((hasCircuit_unit_iff fun x => A x ()).1 hA).comp_proj (by fun_prop))))
  · exact ((describes_bits p).pairs_unif (describes_bits n)).prob_eq _
  · exact ((describes_bits p).pairs_unif (describes_bits m)).prob_eq _

/-! ## The hint problem -/

section Hints
variable {n s : ℕ}

/-- An instance as one string. -/
def hintString (p : Description n s (n * n) × (Fin n → F2 → Str n)) : Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n → F2 :=
  Sum.elim p.1.flatten fun q => p.2 q.1 q.2.1 q.2.2

/-- A string as an instance. -/
def ofHintString (y : Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n → F2) :
    Description n s (n * n) × (Fin n → F2 → Str n) :=
  (.ofString (y ∘ .inl), fun i b j => y (.inr (i, b, j)))

theorem ofHintString_hintString (p : Description n s (n * n) × (Fin n → F2 → Str n)) : ofHintString (hintString p) = p :=
  Prod.ext p.1.ofString_flatten rfl

theorem isProj_ofHintString : IsProj (ofHintString (n := n) (s := s)) :=
  .prodMk (Description.isProj_ofString.comp (by fun_prop)) fun ⟨i, b, j, _⟩ => .inl ⟨⟨.inr (i, b, j), ()⟩, rfl⟩

theorem selects_hintString : Selects (hintString (n := n) (s := s)) := by
  refine selects_of_surjective (.sumElim (Description.isProj_flatten.comp IsProj.id.fst) fun ⟨q, _⟩ =>
    .inl ⟨.inr ⟨q.1, q.2.1, q.2.2, ()⟩, rfl⟩) fun y => ⟨ofHintString y, ?_⟩
  rw [hintString, ofHintString, Description.flatten_ofString]
  exact Sum.elim_comp_inl_inr y

theorem hintString_hintInstance (g : Description n s (n * n)) (x : Str n) (z : Fin n → F2 → Str n) :
    hintString (hintInstance g x z) = InFull.hintInstance (n := n) (s := s) g.flatten x z := by
  have label (i j : Fin n) : g.run x (finProdFinEquiv (i, j)) =
      ThreeXors.wire (n := n) (L := 4 * (n + s + n * n) ^ 2) (n + s + n * n) g.flatten x (n + s + (i * n + j)) :=
    (g.wire_flatten x _).symm.trans (congrArg _ (by simp [add_comm, mul_comm]))
  exact congrArg (Sum.elim g.flatten) <| funext fun ((i, b, j) : Fin n × F2 × Fin n) =>
    congrArg (if b = x i then · else z i b j) (label i j)

/-- What a solver of size Z achieves on strings, it achieves on instances at any larger size. -/
theorem le_success [NeZero n] {Z S : ℕ} (pos : 0 < Z) (le : Z ≤ S) {A : _ → Law F2} (g : Description n s (n * n)) (x : Str n)
    (h : 1 / 2 + 1 / (Z : ℝ) ≤ (unif (Fin n → Fin 2 → Str n)).ex fun z =>
      (A (InFull.hintInstance (n := n) (s := s) g.flatten x z)).pr (· = nth (k := n) x 0)) :
    1 / 2 + 1 / (S : ℝ) ≤ ((law (hintInstance g x)).bind fun p => A (hintString p)).pr (· = x 0) := by
  have first : nth (k := n) x 0 = x 0 := dite_eq_left (NeZero.pos n)
  rw [first] at h
  refine le_trans (by gcongr) (h.trans_eq (congrArg (unif (Fin n → F2 → Str n)).ex (funext fun z => ?_)))
  exact congrArg (fun y => (A y).pr (· = x 0)) (hintString_hintInstance g x z).symm

end Hints

theorem hintProblem_on_strings (h : circuits.HintProblemIsHard (Above allowed)) : InFull.HintProblemIsHard allowed := by
  refine eventually_atTop.1 (h.mono ?_)
  rintro u ⟨S, _, hard, above⟩ j small ⟨r, A, size, solves⟩
  let answer (y : _ → F2) : Law F2 := law fun i => A i y ()
  obtain ⟨g, x, fails⟩ := hard u rfl (fun p => answer (hintString p)) ⟨r, fun i p => A i (hintString p) (), fun i =>
    (((hasCircuit_unit_iff fun y => A i y ()).1 (size i)).comp_proj selects_hintString.isProj).mono (above j small), fun _ => rfl⟩
  refine fails.not_ge (le_success (Nat.two_pow_pos j) (above j small) g x ?_)
  have success := (Rat.cast_le (K := ℝ)).2 (solves g.flatten x)
  refine le_of_eq_of_le (by push_cast; rfl) (success.trans_eq ?_)
  exact (((describes_finRange (r + 1)).pairs (((describes_bits _).tuples_unif 2).tuples_unif _)).prob_eq _).trans (Law.pr_prod' ..)

end ThreeXors.Paper
