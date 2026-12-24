import NoAdvice.Hint.LongLabels

/-! # Writing the circuit of a hint problem

The general construction garbles a circuit for the labels. We write the public data as a string of bits and compile the
polynomial-time map that computes one bit of each label. Long labels need only that many copies of this circuit. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif

variable {α : Type} {e : α → Unif.Tree} {R I : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]

/-- A tree, written as a string of n bits. -/
def treeBits (n : ℕ) (t : Unif.Tree) : V n := fun j => if t.word.getD j false then 1 else 0

theorem parse_treeBits {n : ℕ} {t : Unif.Tree} (small : t.size ≤ n) :
    (Tree.parse (List.ofFn fun j => decide (treeBits n t j = 1))).fst = t := by
  have short : t.word.length ≤ n := (Tree.length_word _).trans_le small
  have front : (List.ofFn fun j => decide (treeBits n t j = 1)).take t.word.length = t.word :=
    List.ext_getElem (by rw [List.length_take, List.length_ofFn, min_eq_left short]) fun i _ lt => by
      simp only
        [List.getElem_take, List.getElem_ofFn, treeBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
      cases t.word[i] <;> rfl
  rw [← List.take_append_drop t.word.length (List.ofFn _), front, Tree.parse_word_append]
  rfl

theorem ptime_of_treeBits {t : α → Unif.Tree} {n : α → ℕ} {c : ∀ a, I a → F2} (small : ∀ a, (t a).size ≤ n a)
    (hn : PTime e n) (hI : Listed e I) (h : PTime e fun a => Sum.elim (treeBits (n a) (t a)) (c a)) :
    PTime e fun a => (t a, c a) := by
  have split {w : ∀ a, Fin (n a) ⊕ I a → F2} (hw : PTime e w) :
    PTime e (fun a => List.ofFn fun j => decide (w a (.inl j) = 1)) ∧ PTime e fun a v => w a (.inr v) :=
    ⟨by ptime, by ptime⟩
  obtain ⟨string, rest⟩ := split h
  simp only [Sum.elim_inl] at string
  exact PTime.pair ((PTree.parse string).fst.congr fun a => (parse_treeBits (small a)).symm) rest

theorem ptime_treeBits {t : α → Unif.Tree} {n : α → ℕ} (hn : PTime e n) (ht : PTree e t) :
    PTime e fun a => treeBits (n a) (t a) := by
  have padded {w : α → List Bool} (hw : PTime e w) :
    PTime e fun a (j : Fin (n a)) => if (w a).getD j false then (1 : F2) else 0 := by ptime
  unfold treeBits
  exact padded ht.word

/-- A polynomial-time map has a circuit that reads any bits from which its argument can be computed. -/
theorem exists_circuit_on {X ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]
    (val : ∀ a, X a → ι a → F2) (g : ∀ a, X a → I a → F2) (hι : Listed e ι) (hI : Listed e I)
    (hg : PTime (ext e X) fun p => g p.1 p.2) (read : ∀ {e' : (Σ a, X a) → Unif.Tree}, PTree e' (fun p => e p.1) →
      PTime e' (fun p => val p.1 p.2) → PTime e' fun p => p.2) :
    ∃ (s : α → ℕ) (g' : ∀ a, (ι a → F2) → I a → F2), PBound e s ∧ UCirc e g' s ∧ ∀ a x, g' a (val a x) = g a x := by
  have base : PTree (fun p : Σ a, X a => .node (e p.1) (enc (val p.1 p.2))) fun p => e p.1 := PTree.self.fst
  have time : PTime (fun p : Σ a, X a => .node (e p.1) (enc (val p.1 p.2))) fun p => g p.1 p.2 := by
    have argument := read base PTree.self.snd
    exact PTime.substAlong (f := g) hg _ base argument
  obtain ⟨_, C, written, runs⟩ := PTime.exists_uGates_on time hι hI
  obtain ⟨s, hs, circuit⟩ := PTime.uCirc (f := fun a => (C a).run) (written.run hI) (by ptime) (by ptime)
  exact ⟨s, _, hs, circuit, runs⟩

/-- A polynomial-time map of data and bits has a circuit that reads the data as a string. -/
theorem exists_circuit_on_codes (g : ∀ a, R a × (I a → F2) → I a → F2) (hR : Bounded e R) (hI : Listed e I)
    (hg : PTime (ext e fun a => R a × (I a → F2)) fun p => g p.1 p.2) :
    ∃ (n s : α → ℕ) (code : ∀ a, R a → V (n a)) (g' : ∀ a, (Fin (n a) ⊕ I a → F2) → I a → F2), PTime e n ∧ PBound e s ∧
      PTime (ext e R) (fun p => code p.1 p.2) ∧ UCirc e g' s ∧ ∀ a ρ c, g' a (Sum.elim (code a ρ) c) = g a (ρ, c) := by
  obtain ⟨b, hb, small⟩ := hR
  obtain ⟨n, hn, le⟩ := hb.exists_ptime
  obtain ⟨s, g', hs, circuit, runs⟩ :=
    exists_circuit_on (fun a (x : R a × (I a → F2)) => Sum.elim (treeBits (n a) (enc x.1)) x.2) g
      ((Listed.fin hn).sum hI) hI hg fun {e'} base wires => by
      have data := ptime_of_treeBits (e := e') (t := fun p => enc p.2.1) (fun p => (small p.1 p.2.1).trans (le p.1))
        (hn.pull _ base) (hI.pull _ base) wires
      exact PTime.pair (f := fun p : Σ a, R a × (I a → F2) => p.2.1) data.fst data.snd
  refine ⟨n, s, fun a ρ => treeBits (n a) (enc ρ), g', hn, hs, ?_, circuit, fun a ρ c => ?_⟩
  · exact ptime_treeBits (t := fun p : Σ a, R a => enc p.2) hn.weaken (PTime.var (e := e) (ι := R))
  · exact runs a (ρ, c)

variable [HasInput α]

/-- Bit t of every label is computed by one small circuit, from the hidden bits and column t of the public string. -/
theorem HardOnAverage.hasHint [∀ a, Nontrivial (I a)] {y n s : α → ℕ} {φ : ∀ a, R a × (I a → F2) → I a → V (2 ^ y a)}
    {v₀ : ∀ a, I a} (hard : HardOnAverage e φ v₀) (column : ∀ a, R a → Fin (2 ^ y a) → V (n a))
    {g : ∀ a, (Fin (n a) ⊕ I a → F2) → I a → F2} (circuit : UCirc e g s)
    (same : ∀ a ρ c v t, g a (Sum.elim (column a ρ t) c) v = φ a (ρ, c) v t)
    (small : ∀ a, n a + s a + Fintype.card (I a) ≤ 2 ^ y a) (hy : PTime e fun a => 2 ^ y a) (hn : PTime e n)
    (hI : Listed e I) (hv : PTime e v₀) (hcolumn : PTime (ext e R) fun p => column p.1 p.2) : HasHint e y := by
  obtain ⟨Ω, _, _, _, draw, hΩ, hdraw, hidden⟩ := hard
  have room (a) {k} (h : k ≤ 2 ^ y a) : 2 ^ y a * k ≤ 2 ^ (8 * y a) :=
    (Nat.mul_le_mul_left _ h).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have copies : UCirc e (fun a (x : (Fin (2 ^ y a) × Fin (n a) → F2) × (I a → F2)) (t : Fin (2 ^ y a)) =>
      g a fun i => Sum.elim (fun j => x.1 (t, j)) (fun v => x.2 v) i) fun a => Fintype.card (Fin (2 ^ y a)) * s a :=
    .pi_const (.fin hy) ((circuit.pull Sigma.fst ptree_ext).comp_proj (by ptime))
  have swap : PTime (ext e fun a => Σ _ : I a, Σ _ : Fin (2 ^ y a), Unit) fun p =>
      (⟨p.2.2.1, p.2.1, p.2.2.2⟩ : Σ _ : Fin (2 ^ y p.1), Σ _ : I p.1, Unit) := by ptime
  have transposed : UCirc e (fun a (x : (Fin (2 ^ y a) × Fin (n a) → F2) × (I a → F2)) v (t : Fin (2 ^ y a)) =>
      g a (Sum.elim (fun j => x.1 (t, j)) x.2) v) fun a => Fintype.card (Fin (2 ^ y a)) * s a :=
    copies.reindex (Z := fun a => I a → V (2 ^ y a))
      (σ := fun a (j : Σ _ : I a, Σ _ : Fin (2 ^ y a), Unit) => ⟨j.2.1, j.1, j.2.2⟩) swap fun _ _ _ => rfl
  refine ⟨fun a => Fin (2 ^ y a) × Fin (n a), I, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun a x v t => g a (Sum.elim (fun j => x.1 (t, j)) x.2) v, v₀, by ptime, hI, hv, fun a => ?_,
    transposed.mono fun a => by rw [Fintype.card_fin]; exact room a (by have := small a; omega), Ω, inferInstance,
    inferInstance, inferInstance, fun a ω => (fun i => column a (draw a ω).1 i.1 i.2, (draw a ω).2), hΩ, by ptime, ?_⟩
  · refine le_trans ?_ (room a (small a))
    have := Nat.le_mul_of_pos_left (Fintype.card (I a)) (Nat.two_pow_pos (y a))
    simp only [Fintype.card_prod, Fintype.card_fin, mul_add]
    omega
  · simp only [same]
    exact Secure.map hidden fun a x => ((fun i : Fin (2 ^ y a) × Fin (n a) => column a x.1.1 i.1 i.2, x.1.2), x.2)

omit [HasInput α] in
/-- A hard bit with short labels, and a weak pseudorandom function, give a hard hint problem with labels of any large
polynomial length. The circuit reads the branching program of the function as a part of the public string, so its size
does not depend on the time that it took to write this program. -/
theorem exists_long_hint {κ π S : α → ℕ} (ψ : ∀ a, R a × (I a → F2) → I a → V (κ a)) (hR : Bounded e R)
    (hI : Listed e I) (hκ : PTime e κ) (hπ : PTime e π) (hS : PTime e S)
    (hψ : PTime (ext e fun a => R a × (I a → F2)) fun p => ψ p.1 p.2) :
    ∃ c, ∀ {β : Type} [HasInput β] {e' : β → Unif.Tree} (p : β → α) [∀ b, Nontrivial (I (p b))] {Ω : β → Type}
      [∀ b, Coded (Ω b)] [∀ b, Finite (Ω b)] [∀ b, Nonempty (Ω b)] {draw : ∀ b, Ω b → R (p b) × (I (p b) → F2)}
      {v₀ : ∀ b, I (p b)} {f : ∀ b, V (κ (p b)) → V (π (p b)) → F2} {y : β → ℕ},
      Unpredictable e' (fun b => puzzle (ψ (p b)) (draw b)) (fun b ω => (draw b ω.1).2 (v₀ b)) →
      SecureFunction e' (fun b => Fin (2 ^ y b)) f →
      UProg e' (fun b (x : V (κ (p b)) × V (π (p b))) => f b x.1 x.2) (fun b => S (p b)) → PTree e' (fun b => e (p b)) →
      PTime e' (fun b => 2 ^ y b) → PTime e' v₀ → Coins e' Ω → PTime (ext e' Ω) (fun q => draw q.1 q.2) →
      (∀ b, ((e (p b)).size + 1) ^ c ≤ 2 ^ y b) → HasHint e' y := by
  obtain ⟨len, s, code, g, hlen, hs, hcode, circuit, same⟩ := exists_circuit_on_codes (e := e)
    (R := fun a => R a × (WIdx (S a) (Fin (κ a) ⊕ Fin (π a)) → F2) × (I a → F2 → V (π a)))
    (fun a x v => univProg (S a) x.1.2.1 (Sum.elim (ψ a (x.1.1, x.2) v) (x.1.2.2 v (x.2 v)))) (by ptime) hI (by ptime)
  obtain ⟨c, poly⟩ := (hlen.pbound.add hs).add (PTime.fintypeCard hI).pbound
  refine ⟨c, ?_⟩
  intro β _ e' p _ Ω _ _ _ draw v₀ f y hard secure program hp hy hv hΩ hdraw small
  replace hI := hI.pull p hp
  replace hκ := hκ.pull p hp
  replace hπ := hπ.pull p hp
  replace hS := hS.pull p hp
  replace hcode := hcode.pull _ (hp.ext_map _)
  dsimp only at hcode
  have index : PTime e' fun b (j : (Σ _ : Fin (κ (p b)), Unit) ⊕ Σ _ : Fin (π (p b)), Unit) =>
    (j.elim (fun i => .inl i.1) fun i => .inr i.1 : Fin (κ (p b)) ⊕ Fin (π (p b))) := by ptime
  obtain ⟨wiring, hwiring, runs⟩ := program.exists_univ (I := fun b => Fin (κ (p b)) ⊕ Fin (π (p b))) hS (by ptime)
    (fun _ x => Sum.elim x.1 x.2) index fun _ j _ => by cases j <;> rfl
  have long := hardOnAverage_longLabels hard secure hI (.fin hy) hκ hv hΩ (hψ.pull _ (hp.ext_map _)) hdraw
    (PTime.congr (f := fun q => univProg (S (p q.1.1)) (wiring q.1.1) (Sum.elim q.1.2 q.2)) (by ptime)
      fun q => runs q.1.1 (q.1.2, q.2))
  exact long.hasHint (fun b ρ t => code (p b) (ρ.1, wiring b, fun v c => ρ.2 v c t)) (circuit.pull p hp)
    (fun b ρ c v t => (congrFun (same (p b) _ c) v).trans (runs b (ψ (p b) (ρ.1, c) v, ρ.2 v (c v) t)).symm)
    (fun b => (poly (p b)).trans (small b)) hy (hlen.pull p hp) hI hv (by ptime)

end NoAdvice
