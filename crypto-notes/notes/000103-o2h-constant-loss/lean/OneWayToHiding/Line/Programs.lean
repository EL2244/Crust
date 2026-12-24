import OneWayToHiding.Line.Edges
import OneWayToHiding.Line.Measuring
import OneWayToHiding.Walk.FalseAlarms

/-! # The two extractors

To detect, make the steps of the walk and measure the flag. To find, we must still fetch the input of the query next to the clock.
That is one step of another walk on the same line, whose transitions copy that input into a fixed register. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function
variable {a b h j m n s s' t N R : ℕ} {A : Attacker a b} {G F : Type} [Fintype F] (B : Blocks A h n) {code : Code F}

/-- From her initial state, `U` prepares the state of the walk after `t` steps. -/
def Prepares (code : Code F) (U : Action a b (A.Qubit ⊕ F)) (M : Op (Bool × Bool)) (t : ℕ) : Prop :=
  ∀ s : Setting A,
    Matches n (fun x w => slice (U ⟨s.O, s.side, s.S⟩ (sideBySide s.start zeros)) (code x w)) ((B.setting s).walk n M t)

theorem exists_prepares {mirrors 𝓐} {M : Op (Bool × Bool)} (H : Handles h j (walks (transitions mirrors 𝓐) N t) m s)
    (suits : ∀ e, Suits mirrors 𝓐 (edge B M e)) (card : Fintype.card F = j) (short : Short N (span n))
    (apart : Separates code (span n)) (zero : code 0 (true, false) = fun _ => false) :
    ∃ U, Cheap h {U} m s ∧ Prepares B code U M t := by
  obtain ⟨𝓕, cheap, performs⟩ := H F card
  obtain ⟨U, hU, performs⟩ := performs _ _ ⟨short, _, true, allowed_of_suits suits, rfl⟩ code apart
  refine ⟨U, cheap.mono (Set.singleton_subset_iff.2 hU) le_rfl le_rfl, fun s i hi => ?_⟩
  have initial {x} (hx : x ∈ span n) (w) :
      slice (sideBySide s.start zeros) (code x w) = if x = 0 ∧ w = (true, false) then s.start else 0 := by
    have : (code x w = fun _ => false) ↔ x = 0 ∧ w = (true, false) :=
      ⟨fun e => apart x hx 0 ⟨by omega, by omega⟩ _ _ (e.trans zero.symm), by rintro ⟨rfl, rfl⟩; exact zero⟩
    funext z
    split_ifs with start <;> simp only [slice, sideBySide, zeros, ket_def, Sum.elim_comp_inl, Sum.elim_comp_inr, this]
    exacts [by rw [ite_eq_left start, mul_one], by rw [ite_eq_right start, mul_zero]; rfl]
  have holds := performs ⟨s.O, s.side, s.S⟩ (sideBySide s.start zeros) (fun x w => slice (sideBySide s.start zeros) (code x w))
    fun _ _ _ => rfl
  have walked := matches_walk B M s (Φ := fun x w => slice (sideBySide s.start zeros) (code x w)) (fun i hi => by
    constructor <;> funext w <;> refine (initial ⟨by omega, by omega⟩ w).trans ?_
    · rcases i with _ | i
      · rcases w with ⟨_ | _, _ | _⟩ <;> rfl
      · exact ite_eq_right fun e => by omega
    · exact ite_eq_right fun e => by omega) t i hi
  exact ⟨(funext (holds _ ⟨by omega, by omega⟩)).trans walked.1, (funext (holds _ ⟨by omega, by omega⟩)).trans walked.2⟩

/-! ## Detecting -/

theorem exists_detect [DecidableEq F] {U : Action a b (A.Qubit ⊕ F)} (cheap : Cheap h {U} m s) (H : Prepares B code U flagMirror t)
    (apart : Separates code (span n)) {flag : F} (shows : ∀ x w, code x w flag = w.2) (enough : Fintype.card F + room m ≤ R) :
    ∃ P : Program a b (A.Qubit ⊕ Fin R), P.cost ⟨h, h, h⟩ ≤ room m + (s + overhead m) + 1 ∧ P.memory ≤ 0 ∧
      ∀ s : Setting A, P.outputs s.O s.side s.S Set.univ (sideBySide s.start zeros) = (B.setting s).flagProb n t := by
  obtain ⟨P, cost, memory, outputs⟩ := cheap.exists_program rfl enough (.inr flag) fun _ => .inr flag
  refine ⟨P, cost, memory, fun s => ?_⟩
  obtain ⟨lower, upper⟩ := outputs ⟨s.O, s.side, s.S⟩ s.start Set.univ s.start_isState
  have seen (value : Bool) := sum_outcomeProb_le (Ψ := U ⟨s.O, s.side, s.S⟩ (sideBySide s.start zeros))
    (E := fun z => z (.inr flag) = value) (Finset.range n ×ˢ (Finset.univ : Finset (Bool × Bool)))
    (fun p z => Sum.elim z (code (2 * p.1 + p.2.2.toNat) (p.2.1, value)))
    (fun p => (B.setting s).walk n flagMirror t (bif p.2.2 then .endOf p.1 else .startOf p.1) (p.2.1, value)) (fun _ _ => True)
    (by
      rintro ⟨i, w, side⟩ hi ⟨i', w', side'⟩ hi' z z' same
      simp only [Finset.mem_product, Finset.mem_range] at hi hi'
      have := side.toNat_le; have := side'.toNat_le
      have := apart (2 * i + side.toNat) ⟨by omega, by omega⟩ (2 * i' + side'.toNat) ⟨by omega, by omega⟩ (w, value) (w', value)
        (congrArg (· ∘ Sum.inr) same)
      refine ⟨?_, congrArg (· ∘ Sum.inl) same⟩
      obtain ⟨position, ⟨⟩⟩ := this
      cases side <;> cases side' <;> simp at position ⊢ <;> omega)
    (by
      rintro ⟨i, w, side⟩ hi z
      have both := H s i (Finset.mem_range.1 (Finset.mem_product.1 hi).1)
      cases side
      exacts [congrFun (congrFun both.1 (w, value)) z, congrFun (congrFun both.2 (w, value)) z])
    fun _ _ _ => shows ..
  have : NeZero n := ⟨B.pos.ne'⟩
  have total := (B.setting s).walk_total n (.inl rfl) t
  have up := seen true
  have down := seen false
  simp only [BlockSetting.flagProb, Finset.sum_product, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, Bool.cond_true,
    Bool.cond_false, outcomeProb_true, Set.mem_univ, and_true] at up down total lower upper ⊢
  linarith

/-! ## Finding -/

/-- A 1, followed by the string `x`. -/
def marked (x : Bits a) (k : Option (Fin a)) : Bool := k.elim true x

/-- To copy any register, with that mark, into any other. -/
def copies (a b : ℕ) (G : Type) : Set (Action a b G) := Set.range (call · fun _ => marked)

theorem optional_copies {k : ℕ} (width : 2 * a + 1 ≤ 2 ^ k) (cheap : a + 1 ≤ h) (hk : h ≤ 2 ^ k) :
    Optional h (copies a b G) (k + 1) :=
  optional_call ((hasCircuit_flips (f := answer (Embedding.refl _) marked) Sum.inr Sum.inr_injective
    (fun (k : Option (Fin a)) y => marked (y ∘ Sum.inl) k)
    (fun k => k.elim [] fun i => [.inl i]) (by rintro (_ | _) <;> simp) (by rintro _ (_ | _) <;> simp)
    (by rintro (_ | _) <;> simp [marked]) (fun y k => answer_output (Embedding.refl _) _ y k)
    fun y _ ne => answer_of_ne _ _ y ne).mono (by simpa using cheap)) (by simp; omega) hk

def copyInput : Junction a b G → Action a b (G ⊕ Option (Fin a))
  | some (_, w) => call ((Embedding.inl.trans w).sumMap (Embedding.refl _)) fun _ => marked
  | none => idle

theorem copyInput_spec (j : Junction a b G) (z : G → Bool) : ∃ written : Option (Fin a) → Bool,
    (∀ o ψ, copyInput j o ψ (Sum.elim z written) = ψ (Sum.elim z fun _ => false)) ∧
    ∀ S, Junction.Crucial S j z → written none = true ∧ written ∘ some ∈ S := by
  rcases j with _ | ⟨side, w⟩
  · exact ⟨_, fun _ _ => rfl, fun _ => False.elim⟩
  refine ⟨marked (input w z), fun o ψ => congrArg ψ (funext fun q => ?_), fun S crucial => ⟨rfl, ?_⟩⟩
  · rcases q with q | k
    · exact answer_of_ne _ _ _ fun _ e => by cases e
    · exact (answer_output ((Embedding.inl.trans w).sumMap (Embedding.refl _)) _ _ k).trans (Bool.xor_self _)
  · cases side; exacts [crucial, crucial.elim]

def fetch (e : ℤ) : Transition a b (A.Qubit ⊕ Option (Fin a)) :=
  acting fun _ => copyInput (if e % 2 = 1 then B.query (e / 2).toNat else none)

theorem suits_fetch (e : ℤ) : Suits [] (copies a b _) (fetch B e) := by
  unfold fetch
  rcases (if e % 2 = 1 then B.query (e / 2).toNat else none) with _ | ⟨_, w⟩
  · exact suits_acting (fun _ => .inl rfl) fun _ _ _ => rfl
  · exact suits_acting (fun _ => .inr ⟨_, rfl⟩) fun _ _ ψ => funext fun z => congrArg ψ (answer_involutive _ _ z)

theorem run_fetch (o : Oracles a b) (Φ : ℤ → Site (A.Qubit ⊕ Option (Fin a))) {i : ℕ} (hi : i < n) (side : Bool) (w : Bool × Bool) :
    run (within (span n) (fetch B · o)) true 1 Φ (2 * i + 1 + side.toNat) w =
      copyInput (B.query i) o (Φ (2 * i + 1 + side.toNat) w) := by
  have even (Φ x) : half (within (span n) (fetch B · o)) false Φ x = Φ x := by
    obtain ⟨e, parity, ends⟩ := exists_edge false x
    have nothing : fetch B e o = id := by rw [fetch, ite_eq_right (by have : e % 2 = 0 := parity; omega)]; rfl
    have : within (span n) (fetch B · o) e = id := by simp [only, nothing]
    rcases ends with rfl | rfl <;> simp only [half_left parity, half_right parity, this, id]
  have odd : within (span n) (fetch B · o) (2 * i + 1) = acting (fun _ => copyInput (B.query i)) o := by
    refine (ite_eq_left ⟨⟨by omega, by omega⟩, by omega, by omega⟩).trans ?_
    show fetch B (2 * i + 1) o = _
    rw [fetch, ite_eq_left (by omega), show ((2 * (i : ℤ) + 1) / 2).toNat = i by omega]
  refine (congrFun (even ..) w).trans ?_
  cases side
  · rw [show 2 * (i : ℤ) + 1 + false.toNat = 2 * i + 1 from add_zero _, half_left (by simp), odd]; rfl
  · rw [show 2 * (i : ℤ) + 1 + true.toNat = 2 * i + 1 + 1 from rfl, half_right (by simp), odd]; rfl

/-- The register for the copy stays blank during the walk. -/
theorem slice_blank {K : Type} [Fintype K] (U : Action a b (G ⊕ F)) (o : Oracles a b) (ψ : Ket (G → Bool)) (c : F → Bool) :
    slice (slice (placed (Embedding.inl.sumMap (Embedding.refl F)) U o fun v =>
      sideBySide ψ zeros (v ∘ (Equiv.sumAssoc G K F).symm)) c) (fun _ => false) = slice (U o (sideBySide ψ zeros)) c := by
  refine funext fun z => congrArg₂ (U o) (funext fun v => ?_) (by ext (_ | _) <;> rfl)
  rw [← Sum.elim_comp_inl_inr v, overwrite_sumMap, overwrite_inl,
    show overwrite (Embedding.refl F) (v ∘ Sum.inr) c = v ∘ Sum.inr from overwrite_equiv (Equiv.refl F) ..]
  simp only [sideBySide, zeros, ket_apply]
  exact congrArg (ψ (v ∘ Sum.inl) * ·) (if_congr ⟨fun e => funext fun i => congrFun e (.inr i),
    fun e => funext (Sum.rec (fun _ => rfl) (congrFun e))⟩ rfl rfl)

theorem exists_find [DecidableEq F] {u : ℝ} {U : Action a b (A.Qubit ⊕ F)} (cheap : Cheap h {U} m s)
    (H : Prepares B code U (lingeringMirror u) t)
    (fetches : Handles h j (walks (transitions [] (copies a b (A.Qubit ⊕ Option (Fin a)))) N 1) m s') (card : Fintype.card F = j)
    (short : Short N (span n)) (apart : Separates code (span n)) (enough : a + 1 + j + room (m + 1) ≤ R) :
    ∃ P : Program a b (A.Qubit ⊕ Fin R), P.cost ⟨h, h, h⟩ ≤ room (m + 1) + (s + s' + overhead (m + 1)) + 1 ∧ P.memory ≤ 0 ∧
      ∀ s : Setting A, (B.setting s).findProb n u t ≤ P.outputs s.O s.side s.S s.S (sideBySide s.start zeros) := by
  obtain ⟨𝓕, cheap', performs⟩ := fetches F card
  obtain ⟨V, hV, performs⟩ := performs _ _ ⟨short, _, true, allowed_of_suits (suits_fetch B), rfl⟩ code apart
  let U' : Action a b ((A.Qubit ⊕ Option (Fin a)) ⊕ F) := placed (Embedding.inl.sumMap (Embedding.refl F)) U
  have both : Cheap h {placed (Equiv.sumAssoc _ _ _).toEmbedding (U' ⨾ V)} (m + 1) (s + s') :=
    ((cheap.place (𝓖 := {U'}) fun _ e => ⟨_, U, rfl, e.symm⟩).andThen cheap').place
      fun _ e => ⟨_, _, ⟨U', rfl, V, hV, rfl⟩, e.symm⟩
  obtain ⟨P, cost, memory, outputs⟩ := both.exists_program (R := R) rfl (by simpa [card] using enough) (.inr (.inl none))
    fun i => .inr (.inl (some i))
  refine ⟨P, cost, memory, fun s => le_trans ?_ (outputs ⟨s.O, s.side, s.S⟩ s.start s.S s.start_isState).1⟩
  choose written copied correct using fun i z => copyInput_spec (B.query i) z
  refine le_trans (le_of_eq ?_) (sum_outcomeProb_le (Finset.range (n - 1) ×ˢ (Finset.univ : Finset ((Bool × Bool) × Bool)))
    (fun p z => Sum.elim z (Sum.elim (written p.1 z) (code (2 * p.1 + 1 + p.2.2.toNat) p.2.1)))
    (fun p => (B.setting s).walk n (lingeringMirror u) t (bif p.2.2 then .startOf (p.1 + 1) else .endOf p.1) p.2.1)
    (fun p => (B.setting s).crucial p.1) ?_ ?_ fun p z => correct p.1 z s.S)
  · simp only [BlockSetting.findProb, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Bool × Bool)]
    exact Finset.sum_congr rfl fun w _ => by rw [Fintype.sum_bool, add_comm]; rfl
  · rintro ⟨i, w, side⟩ hi ⟨i', w', side'⟩ hi' z z' same
    simp only [Finset.mem_product, Finset.mem_range] at hi hi'
    have := side.toNat_le; have := side'.toNat_le
    obtain ⟨position, rfl⟩ :=
      apart (2 * i + 1 + side.toNat) ⟨by omega, by omega⟩ (2 * i' + 1 + side'.toNat) ⟨by omega, by omega⟩ w w'
      (funext fun q => congrFun same (.inr (.inr q)))
    refine ⟨?_, congrArg (· ∘ Sum.inl) same⟩
    cases side <;> cases side' <;> simp at position ⊢ <;> omega
  · rintro ⟨i, w, side⟩ hi z
    simp only [Finset.mem_product, Finset.mem_range] at hi
    have := side.toNat_le
    refine (congrFun (slice_regroup ..) z).trans ?_
    rw [andThen, performs _ _ (fun x w => slice _ (code x w)) (fun _ _ _ => rfl) (2 * i + 1 + side.toNat) ⟨by omega, by omega⟩]
    refine (congrFun (run_fetch B _ _ (by omega) side w) _).trans ((copied i z ..).trans ((congrFun (slice_blank U ..) z).trans ?_))
    cases side
    exacts [congrFun (congrFun (H s i (by omega)).2 w) z, congrFun (congrFun (H s (i + 1) (by omega)).1 w) z]

end OneWayToHiding.Line
