import ThreeXors.Background.Garbling.NetsFromCircuits
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Math.Rank
import Foundations.Prob.Hiding

/-! # Yao's garbling

Construction 12.39 and Lemma 12.40(a), (b). This is the ordinary garbling that the schemes perform, as opposed to the
garbling inside the noise, and its pads are one-time pads.

A programmable circuit is garbled with select bits (`garble`), and evaluating the garbling gives its output
(`evaluate_garble`). If the pads derived from a key are pseudorandom, then the garbling is indistinguishable from a
simulation that knows the output but not the hidden input (`garble_indist`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Garble

/-- A label: a select bit and a key of n bits. -/
abbrev Label (n : ℕ) : Type := F2 × V n

/-- A row: a gate, and a select bit for each of its two predecessors. -/
abbrev Row (Γ : Type) : Type := Γ × F2 × F2

/-- The one-time pads of one key: one of the length of a label for each row and each side, left or right. -/
abbrev Pads (n : ℕ) (Γ : Type) : Type := Row Γ × F2 → Label n

/-- The coins of the garbling: each gate has a permute bit, and a key for each of its two values. -/
abbrev Coins (n : ℕ) (Γ : Type) : Type := Γ → F2 × (F2 → V n)

/-- A garbling: an encrypted label for each row, and the permute bits of the output gates. -/
abbrev Garbled (n : ℕ) (Γ O : Type) : Type := (Row Γ → Label n) × (O → F2)

variable {n : ℕ} {X I Γ O : Type} (pad : V n → Pads n Γ)

/-- The row ρ of a gate with the predecessors l, r and the truth table θ. Its select bits stand for two values a, b, and
it holds the label of θ(a, b) under the pads of the keys for a and b. The pads of the public inputs are given by T. -/
def row (ω : Coins n Γ) (T : I → F2 → Pads n Γ) (l r : I ⊕ Γ) (θ : F2 → F2 → F2) (ρ : Row Γ) : Label n :=
  let mask (v : I ⊕ Γ) : F2 := v.elim (fun _ => 0) fun g => (ω g).1
  let pads (v : I ⊕ Γ) (a : F2) (q : Row Γ × F2) : Label n := v.elim (T · a q) fun g => pad ((ω g).2 a) q
  let a := ρ.2.1 + mask l
  let b := ρ.2.2 + mask r
  ((ω ρ.1).1 + θ a b, (ω ρ.1).2 (θ a b)) + pads l a (ρ, 0) + pads r b (ρ, 1)

variable (N : Net X I Γ O)

/-- The garbling Gb(ω; x, T) of the programmable circuit with the coins ω, the hidden input x and the pads T of the
public inputs. -/
def garble (ω : Coins n Γ) (x : X → F2) (T : I → F2 → Pads n Γ) : Garbled n Γ O :=
  (fun ρ => row pad ω T (N.left ρ.1) (N.right ρ.1) (fun a b => (N.table ρ.1 a b).elim id x) ρ, fun q => (ω (N.out q)).1)

variable (y : I → F2) (act : I → Pads n Γ)

/-- The active row of the gate g: the one that the select bits of its predecessors point to, given the public input y
and the labels A of the gates. -/
def activeRow (A : Γ → Label n) (g : Γ) : Row Γ :=
  (g, (N.left g).elim y fun g => (A g).1, (N.right g).elim y fun g => (A g).1)

/-- The sum of the two pads of the active row, the paper's m_g. Here `act` gives the pads of the public inputs for their
actual values. -/
def activePad (A : Γ → Label n) (g : Γ) : Label n :=
  let ρ := activeRow N y A g
  (N.left g).elim (act · (ρ, 0)) (fun g => pad (A g).2 (ρ, 0)) +
    (N.right g).elim (act · (ρ, 1)) fun g => pad (A g).2 (ρ, 1)

/-- The evaluation Ev of a garbling. It opens the active rows of all gates in parallel, as many times as there are
gates, and so needs no order of the gates (Lemma 12.40(c)). -/
def evaluate [Fintype Γ] (G : Garbled n Γ O) : O → F2 :=
  let A := (fun A g => G.1 (activeRow N y A g) + activePad pad N y act A g)^[Fintype.card Γ] 0
  fun q => (A (N.out q)).1 + G.2 q

/-- The simulation Sim. Its active rows encrypt the labels A, its inactive rows are taken from u, and its output bits
are set so that evaluation gives z. -/
def simulate [DecidableEq Γ] (A : Γ → Label n) (u : Row Γ → Label n) (z : O → F2) : Garbled n Γ O :=
  (fun ρ => if ρ = activeRow N y A ρ.1 then A ρ.1 + activePad pad N y act A ρ.1 else u ρ,
    fun q => (A (N.out q)).1 + z q)

/-- The paper lets the map from keys to pads depend on the gate and the select bit, as `pads` does. The single map `pad`
stands for this family: each entry that is read comes from the map of the gate and select bit that read it. -/
structure Merges (pads : Γ → F2 → V n → Pads n Γ) : Prop where
  left : ∀ ρ g k, N.left ρ.1 = .inr g → pad k (ρ, 0) = pads g ρ.2.1 k (ρ, 0)
  right : ∀ ρ g k, N.right ρ.1 = .inr g → pad k (ρ, 1) = pads g ρ.2.2 k (ρ, 1)

/-- The single map that stands for such a family. -/
def merge (pads : Γ → F2 → V n → Pads n Γ) (k : V n) : Pads n Γ := fun q =>
  if q.2 = 0 then (N.left q.1.1).elim 0 fun g => pads g q.1.2.1 k q
  else (N.right q.1.1).elim 0 fun g => pads g q.1.2.2 k q

theorem merges_merge (pads : Γ → F2 → V n → Pads n Γ) : Merges (merge N pads) N pads :=
  ⟨fun _ _ _ h => by simp [merge, h], fun _ _ _ h => by simp [merge, h]⟩

/-- A single map stands for the family that repeats it. -/
theorem merges_const : Merges pad N fun _ _ => pad := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

variable {N} {f : (X → F2) → (I → F2) → O → F2}

/-- For each gate, the label of the value that it takes. -/
private def activeLabel (ω : Coins n Γ) (val : Γ → F2) (g : Γ) : Label n := ((ω g).1 + val g, (ω g).2 (val g))

/-- The labels of the values of the predecessors select a row, and this row holds the label of the value of the gate. -/
private theorem garble_activeRow {x : X → F2} {val : Γ → F2}
    (hval : ∀ g, val g = (N.table g ((N.left g).elim y val) ((N.right g).elim y val)).elim id x) (ω : Coins n Γ)
    (T : I → F2 → Pads n Γ) (g : Γ) :
    (garble pad N ω x T).1 (activeRow N y (activeLabel ω val) g) =
      activeLabel ω val g + activePad pad N y (fun i => T i (y i)) (activeLabel ω val) g := by
  have value (v : I ⊕ Γ) : (v.elim y fun g => (activeLabel ω val g).1) + (v.elim (fun _ => 0) fun g => (ω g).1) =
      v.elim y val := by
    cases v
    exacts [add_zero _, add_add_cancel_middle ..]
  simp only [garble, row, activeRow, value, ← hval g, activePad, add_assoc]
  congr 2
  · cases N.left g <;> rfl
  · cases N.right g <;> rfl

/-- Evaluation recovers the labels A whenever their active rows hold them. -/
private theorem evaluate_of_activeRow [Fintype Γ] (h : N.Computes f) {G : Garbled n Γ O} {A : Γ → Label n}
    (rows : ∀ g, G.1 (activeRow N y A g) = A g + activePad pad N y act A g) :
    evaluate pad N y act G = fun q => (A (N.out q)).1 + G.2 q := by
  obtain ⟨rk, hrk⟩ := h.acyclic
  obtain ⟨e, he⟩ := exists_equivFin_lt_of_rank_lt rk
  let step (A : Γ → Label n) (g : Γ) := G.1 (activeRow N y A g) + activePad pad N y act A g
  -- After t rounds, the first t gates have the right labels.
  have found (t : ℕ) (g : Γ) (hg : e g < t) : step^[t] 0 g = A g := by
    induction t generalizing g with
    | zero => omega
    | succ t ih =>
      have source {β : Type} (v) (hv : N.left g = v ∨ N.right g = v) (a : I → β) (b : Label n → β) :
          (v.elim a fun g => b (step^[t] 0 g)) = v.elim a fun g => b (A g) := by
        rcases v with i | g'
        · rfl
        · have : (e g' : ℕ) < e g := he _ _ (hrk g g' hv)
          exact congrArg b (ih g' (by omega))
      have opened : activeRow N y (step^[t] 0) g = activeRow N y A g :=
        Prod.ext rfl (Prod.ext (source _ (.inl rfl) _ Prod.fst) (source _ (.inr rfl) _ Prod.fst))
      have pads : activePad pad N y act (step^[t] 0) g = activePad pad N y act A g := by
        simp only [activePad, opened]
        exact congrArg₂ _ (source _ (.inl rfl) _ fun L => pad L.2 _) (source _ (.inr rfl) _ fun L => pad L.2 _)
      rw [Function.iterate_succ_apply']
      simp only [step] at opened pads ⊢
      rw [opened, pads, rows, add_add_cancel_right]
  exact funext fun q => congrArg (·.1 + _) (found _ _ (e _).2)

/-- Correctness (Lemma 12.40(a)): with the pads for the public input y, evaluating the garbling gives f(x, y). -/
theorem evaluate_garble [Fintype Γ] (h : N.Computes f) (ω : Coins n Γ) (x : X → F2) (T : I → F2 → Pads n Γ) :
    evaluate pad N y (fun i => T i (y i)) (garble pad N ω x T) = f x y := by
  obtain ⟨val, hval, out⟩ := h.value x y
  rw [evaluate_of_activeRow pad y _ h (garble_activeRow pad y hval ω T), out]
  exact funext fun q => add_add_cancel_middle ..

/-- The coins in which the values `val` have the labels A and the opposite values have the inactive keys κ. -/
private def coins (val : Γ → F2) (A : Γ → Label n) (κ : Γ → V n) : Coins n Γ :=
  fun g => ((A g).1 + val g, fun v => if v = val g then (A g).2 else κ g)

private theorem activeLabel_coins (val : Γ → F2) (A : Γ → Label n) (κ : Γ → V n) :
    activeLabel (coins val A κ) val = A :=
  funext fun _ => Prod.ext (add_add_cancel_right ..) (ite_eq_left rfl)

/-- Uniform active labels and uniform inactive keys amount to uniform coins. -/
private theorem law_coins [Finite Γ] (val : Γ → F2) :
    (law fun p : (Γ → Label n) × (Γ → V n) => coins val p.1 p.2) = unif _ := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun ω => (activeLabel ω val, fun g => (ω g).2 (val g + 1)), fun p => ?_, fun ω => ?_⟩)
  · exact Prod.ext (activeLabel_coins ..) (funext fun g => ite_eq_right (by simp))
  · refine funext fun g => Prod.ext (add_add_cancel_right ..) (funext fun v => ?_)
    by_cases hv : v = val g
    · simp [coins, activeLabel, hv]
    · simp [coins, hv, F2.add_one_eq_of_ne hv]

variable {pad} in
/-- Given the active labels, the inactive rows look uniform. Each of them is masked by a pad under the inactive key of
its first inactive predecessor, and otherwise depends only on inactive keys of later nodes. So there is no cycle, and
the argument of Corollary 12.22(b) applies. -/
private theorem inactive_rows_pseudorandom_given_labels [Finite I] [Fintype Γ] [DecidableEq Γ] (h : N.Computes f)
    {s : ℕ} {ε : ℝ} {fam : Γ → F2 → V n → Pads n Γ} (merges : Merges pad N fam)
    (secure : ∀ g c, Pseudorandom s ε (fam g c)) {x : X → F2} {val : Γ → F2}
    (hval : ∀ g, val g = (N.table g ((N.left g).elim y val) ((N.right g).elim y val)).elim id x) (A : Γ → Label n) :
    (law fun p : (Γ → V n) × (I → F2 → Pads n Γ) =>
      (garble pad N (coins val A p.1) x fun i v => if v = y i then act i else p.2 i v).1) ≈[s, Fintype.card Γ * ε]
      law fun (u : Row Γ → Label n) ρ =>
        if ρ = activeRow N y A ρ.1 then A ρ.1 + activePad pad N y act A ρ.1 else u ρ := by
  have := Fintype.ofFinite I
  -- Order the nodes so that each gate comes after its predecessors.
  obtain ⟨rk, hrk⟩ := h.acyclic
  obtain ⟨e, he⟩ := exists_equivFin_lt_of_rank_lt (α := I ⊕ Γ) (Sum.elim 0 (rk · + 1))
  have before (g v) (hv : N.left g = v ∨ N.right g = v) : e v < e (.inr g) := by
    rcases v with i | g'
    exacts [he _ _ (Nat.succ_pos _), he _ _ (Nat.succ_lt_succ (hrk g g' hv))]
  -- Each node has coins of its own, from which `idle` makes the pads of its inactive key.
  let K := V n × (F2 → Pads n Γ)
  let ω (k : I ⊕ Γ → K) := coins val A fun g => (k (.inr g)).1
  let T (k : I ⊕ Γ → K) (i v) := if v = y i then act i else (k (.inl i)).2 v
  let pads (k) (v : I ⊕ Γ) (a : F2) (q : Row Γ × F2) : Label n := v.elim (T k · a q) fun g => pad ((ω k g).2 a) q
  let idle : I ⊕ Γ → K → Pads n Γ := Sum.elim (fun i c => c.2 (y i + 1)) fun g c => fam g ((A g).1 + 1) c.1
  let mask (v : I ⊕ Γ) : F2 := v.elim (fun _ => 0) fun g => (A g).1 + val g
  have pads_idle (k v d q) (ha : d + mask v ≠ v.elim y val) (entry : ∀ g k, v = .inr g → pad k q = fam g d k q) :
      pads k v (d + mask v) q = idle v (k v) q := by
    cases v <;> simp only [pads, idle, T, ω, coins, mask, Sum.elim_inl, Sum.elim_inr] at ha ⊢
    · rw [ite_eq_right ha, F2.add_one_eq_of_ne ha]
    · rw [ite_eq_right ha, entry _ _ rfl, F2.add_one_eq_of_ne (a := d) fun hd => ha (by rw [hd, add_add_cancel_left])]
  have pads_congr (k k' v a q) (hk : a = v.elim y val ∨ k v = k' v) : pads k v a q = pads k' v a q := by
    cases v <;> rcases hk with hk | hk <;> simp [pads, T, ω, coins, hk]
  -- A row stands for two values a and b, and holds one label.
  let a (ρ : Row Γ) := ρ.2.1 + mask (N.left ρ.1)
  let b (ρ : Row Γ) := ρ.2.2 + mask (N.right ρ.1)
  let label (k) (ρ : Row Γ) : Label n :=
    let c := (N.table ρ.1 (a ρ) (b ρ)).elim id x
    ((ω k ρ.1).1 + c, (ω k ρ.1).2 c)
  -- The owner of a row is its first inactive predecessor. `first` says that this is the left one.
  let first (ρ : Row Γ) : Prop :=
    b ρ = (N.right ρ.1).elim y val ∨ a ρ ≠ (N.left ρ.1).elim y val ∧ e (N.left ρ.1) < e (N.right ρ.1)
  -- Each row has its own entry in the pads of its owner, and the rest of the row depends only on later nodes. So all
  -- these masked messages together are pseudorandom.
  have posts := Pseudorandom.posts (s := s) (F := idle) (e := Sum.elim 0 fun _ => ε)
    (fun v => v.casesOn (fun i => .of_law_eq ((law_snd fun z : F2 → _ => z (y i + 1)).trans (law_apply _)))
      fun g => (secure g _).comp_key (law_fst fun c => c))
    (fun v => (e v).rev) (fun ρ : Row Γ => if first ρ then N.left ρ.1 else N.right ρ.1)
    (ad := fun ρ => (ρ, if first ρ then 0 else 1)) (fun _ _ e => congrArg (·.2.1) e)
    (g := fun k ρ => label k ρ +
      if first ρ then pads k (N.right ρ.1) (b ρ) (ρ, 1) else pads k (N.left ρ.1) (a ρ) (ρ, 0)) fun ρ k k' hk => by
        simp only [← Fin.lt_def, Fin.rev_lt_rev] at hk
        have own : k (.inr ρ.1) = k' (.inr ρ.1) := hk _ (before _ _ (by split_ifs <;> simp))
        refine congrArg₂ _ (by simp only [label, ω, coins, own]) ?_
        split_ifs at hk ⊢ with hρ
        · exact pads_congr _ _ _ _ _ (hρ.imp_right fun lt => hk _ lt.2)
        · refine pads_congr _ _ _ _ _ (or_iff_not_imp_left.2 fun ha => hk _ ?_)
          exact (le_of_not_gt fun lt => hρ (.inr ⟨ha, lt⟩)).lt_of_ne (e.injective.ne (h.ne _).symm)
  -- Overwriting the active rows by their fixed values is a projection.
  have keys : (law fun k : I ⊕ Γ → K => (fun g => (k (.inr g)).1, fun i => (k (.inl i)).2)) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' _ fun _ _ => rfl) fun p =>
      ⟨Sum.elim (fun i => (0, p.2 i)) fun g => (p.1 g, 0), rfl⟩
  have := Indist.map_proj posts (f := fun (u : Row Γ → Label n) ρ =>
    if ρ = activeRow N y A ρ.1 then A ρ.1 + activePad pad N y act A ρ.1 else u ρ) (by fun_prop)
  rw [law_map, unif_map] at this
  rw [← law_comp keys]
  convert this using 1
  · simp [Fintype.sum_sum_type]
  -- The result is the real garbling, row by row.
  refine law_congr fun k => funext fun ρ => ?_
  change (garble pad N (ω k) x (T k)).1 ρ = _
  by_cases opened : ρ = activeRow N y A ρ.1
  · have := garble_activeRow pad y hval (ω k) (T k) ρ.1
    simp only [ω, activeLabel_coins, T, ite_true] at this
    rw [ite_eq_left opened, ← this, ← opened]
  rw [ite_eq_right opened]
  change label k ρ + pads k (N.left ρ.1) (a ρ) (ρ, 0) + pads k (N.right ρ.1) (b ρ) (ρ, 1) = _
  beta_reduce
  split_ifs with hρ
  · have select (v : I ⊕ Γ) (d : F2) (hd : d + mask v = v.elim y val) : d = v.elim y fun g => (A g).1 := by
      cases v
      exacts [(add_zero d).symm.trans hd, by simpa [mask, ← add_assoc, CharTwo.add_eq_zero] using hd]
    have ha : a ρ ≠ (N.left ρ.1).elim y val := hρ.elim
      (fun hb ha => opened (Prod.ext rfl (Prod.ext (select _ _ ha) (select _ _ hb)))) And.left
    rw [pads_idle _ _ _ _ ha (merges.left ρ), add_right_comm]
  · rw [pads_idle _ _ _ _ (fun hb => hρ (.inl hb)) (merges.right ρ)]

variable {pad} in
/-- Security (Lemma 12.40(b)): if the pads of every gate and select bit are pseudorandom and the unused pads of the
public inputs are uniform, then the garbling is indistinguishable from the simulation for the output f(x, y). -/
theorem Merges.garble_indist [Finite I] [Fintype Γ] [DecidableEq Γ] [Finite O] {pads : Γ → F2 → V n → Pads n Γ}
    (merges : Merges pad N pads) (h : N.Computes f) {s : ℕ} {ε : ℝ} (secure : ∀ g c, Pseudorandom s ε (pads g c))
    (x : X → F2) :
    (law fun q : Coins n Γ × (I → F2 → Pads n Γ) =>
      garble pad N q.1 x fun i v => if v = y i then act i else q.2 i v) ≈[s, Fintype.card Γ * ε]
      law fun q : (Γ → Label n) × (Row Γ → Label n) => simulate pad N y act q.1 q.2 (f x y) := by
  obtain ⟨val, hval, out⟩ := h.value x y
  -- View the coins as the active labels and the inactive keys, and fix the active labels.
  rw [← law_comp_fst (fun _ => law_coins val), ← law_equiv (Equiv.prodAssoc ..).symm, out]
  refine Indist.law_prod fun A => ?_
  exact (inactive_rows_pseudorandom_given_labels y act h merges secure hval A).map_proj
    (f := fun R => (R, fun q => (A (N.out q)).1 + val (N.out q))) (by fun_prop)

variable {pad} in
/-- The same when all keys use one pseudorandom map to their pads. -/
theorem garble_indist [Finite I] [Fintype Γ] [DecidableEq Γ] [Finite O] (h : N.Computes f) {s : ℕ} {ε : ℝ}
    (secure : Pseudorandom s ε pad) (x : X → F2) :
    (law fun q : Coins n Γ × (I → F2 → Pads n Γ) =>
      garble pad N q.1 x fun i v => if v = y i then act i else q.2 i v) ≈[s, Fintype.card Γ * ε]
      law fun q : (Γ → Label n) × (Row Γ → Label n) => simulate pad N y act q.1 q.2 (f x y) :=
  (merges_const pad N).garble_indist y act h (fun _ _ => secure) x

end Pke.Garble
