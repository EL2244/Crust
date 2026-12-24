import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # The invariant passes from a node to its child

A context makes the whole encoding from the obfuscated program of one node, and from that node's level on it reveals
only the selected labels (`Context`). This is true of the root (`context_top`). It passes to the child on the path
(`Context.extend`), because each unused label of the child is masked by the pad of an unused label of its parent. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Path.Pass.System

variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  {S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ} [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [LinearBits Pc] [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Pd]
  [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ] {s s₀ t T i : ℕ} {ε η : ℝ}
  {Φ : V n → Text × (Group u w → Pc) → Law (View n u w Om Pc Text)}

section Top
omit [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc] [LinearBits Pc] [Finite Pc] [Finite Pd] [Nonempty Pd]
  [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]
variable {α : Type} [Bits α]

/-- Selecting one label for each cell of a group takes 4T² gates. -/
private theorem hasCirc_select (small : S.Small T) {L : α → Cell Om Pc → F2 → V n} {e : α → Group u w → Pc}
    (hL : HasCirc L t) (he : IsProj e) (g : Group u w) :
    HasCirc (fun x c => L x c (S.cells (e x) g c)) (t + 4 * T ^ 2) := by
  have cells : IsProj fun x => S.cells (e x) g := by
    unfold System.cells
    fun_prop
  have select : HasCirc (fun (q : (Cell Om Pc → F2 → V n) × (Cell Om Pc → F2)) c => q.1 c (q.2 c)) _ :=
    .pi_const fun c => HasCirc.lookup (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
  refine (select.comp₂ (φ := fun L β c => L c (β c)) hL (cells.hasCirc (s := 0))).mono ?_
  have lens := small.lens
  have : len (Om × Pc) * (2 * (1 + 2 * n)) ≤ T * (4 * T) := Nat.mul_le_mul (by omega) (by omega)
  simp only [card_idx, len_fun, len_F2, Fintype.card_fin, ZMod.card, mul_one, zero_add]
  nlinarith

/-- A reduction can assemble an encoding if it can compute the labels of each group. -/
private theorem keeps_view (small : S.Small T) {p : α → Text × (Group u w → Pc)}
    {L : α → Group u w → Cell Om Pc → V n} (hp : IsProj p) (hL : ∀ g, HasCirc (L · g) (2 * T + 4 * T ^ 2)) :
    Keeps (fun x => (.pure ((p x).2, L x, (p x).1) : Law (View n u w Om Pc Text))) (10 * 2 ^ (u + w) * T ^ 3) := by
  have view := (hp.snd.hasCirc (s := 0)).prodMk ((HasCirc.pi_const hL).prodMk (hp.fst.hasCirc (s := 0)))
  refine (view.mono ?_).keeps
  have pos := small.one_le
  have one : T ≤ T ^ 3 := Nat.le_self_pow (by omega) T
  have two : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right pos (by omega)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add, zero_add, add_zero]
  rw [mul_comm 10, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The real encoding is a context for the root, since it contains only the selected labels. -/
theorem context_top (small : S.Small T) :
    S.Context (fun k p => .pure (S.top k p)) 0 (10 * 2 ^ (u + w) * T ^ 3) s 0 where
  keeps k := keeps_view small .id fun g =>
    hasCirc_select small (IsProj.const (S.lab (S.leaf k g))).hasCirc IsProj.id.snd g
  hide g _ β := by
    -- At `g` use the given labels, and at the other groups those of the punctured key.
    refine ⟨fun q => .pure (q.2.2, fun g' => if g' = g then q.1.2 else
      fun c => S.lab (S.value q.1.1 g') c (S.cells q.2.2 g' c), q.2.1), keeps_view small IsProj.id.snd fun g' => ?_,
      fun k p hp => .of_eq (congrArg (fun ℓ => Law.pure (p.2, ℓ, p.1)) (funext fun g' => ?_))⟩
    · split_ifs
      · exact IsProj.id.fst.snd.hasCirc
      · exact hasCirc_select small (((small.lab.comp (small.value g')).comp_proj IsProj.id.fst.fst).mono (by omega))
          IsProj.id.snd.snd g'
    · split_ifs with eq
      · rw [eq, hp]
      · rw [S.value_punc g k g' eq]
        rfl

end Top

section Spent
omit [LinearBits Pc] [Bits St] [Bits Out] [Bits KX] [Bits Pd] [Bits Ω] [Bits R] [Bits Text] [Finite Pc] [Finite Pd]
  [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

omit [Zero Out] [Zero R] in
/-- With a spent record, every gate is read from the public string. -/
theorem hidden_spent (k c : KX) (μ : V n) (j : V w) :
    S.hidden (spent k c μ) j = ((1, S.mask μ j), 0) :=
  ite_eq_left ((num_lt j).trans_eq (num_bin (Nat.pow_lt_pow_right one_lt_two w.lt_succ_self)).symm)

/-- With a spent record, the output at `g` depends on the child's key only through its value at `g`. -/
theorem entry_spent_congr {k k' : KX} {g : Group u w} (h : S.value k g = S.value k' g) (j : V u) (c : KX)
    (μ : V n) (P : Cell Om Pc → F2 → V n × Pd) :
    S.entry (Out := Out) j (spent k c μ) g P = S.entry j (spent k' c μ) g P := by
  simp only [Parts.entry, hidden_spent]
  simp only [spent, h]

end Spent

omit [Zero St] [Zero Out] [Zero KX] [Zero R] [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho]
  [Nonempty Rho] [Finite Ξ] [Nonempty Ξ] in
/-- Simulating the outer garbling from the child's program, masking it and placing it in the public string takes a small
circuit. -/
theorem Small.put (small : S.Small T) (j : V u) (ξ : Ξ) (v : V w → Pc) :
    HasCirc (fun p : Text × (Group u w → Pc) => put p.2 j (S.sim ξ p.1 + v)) (T + 2 ^ w * T) := by
  have sum : HasCirc (fun p : Text × (Group u w → Pc) => S.sim ξ p.1 + v) (T + 0 + len (V w → Pc)) :=
    ((small.sim ξ).comp_proj (by fun_prop)).add (IsProj.const v).hasCirc
  have write : IsProj fun x : (Text × (Group u w → Pc)) × (V w → Pc) => System.put x.1.2 j x.2 := by
    unfold System.put
    fun_prop
  refine (sum.share (write.hasCirc (s := 0))).mono ?_
  have : len Pc ≤ T := by have := small.lens; omega
  simpa using this

/-- **A context extends to the child.** At a deeper level, puncturing makes the pads of the parent's unused labels
uniform, and these hide the unused labels of the child perfectly. -/
theorem Context.extend (ctx : S.Context Φ i t s η) (secure : S.Secure s₀ ε) (small : S.Small T)
    (le : s + t + 10 * T ^ 3 ≤ s₀) (lt : i < 2 ^ u) (b : F2) (a : St) :
    S.Context (S.extend Φ (bin u i) b a) (i + 1) (t + 10 * 2 ^ (u + w) * T ^ 3) s (η + (T + 3) * ε) := by
  have size : T + (T * T + (T + 2 ^ w * T)) ≤ 10 * 2 ^ (u + w) * T ^ 3 := by
    have hT := small.one_le
    have h1 : T ≤ T ^ 3 := Nat.le_self_pow (by decide) T
    have h2 : T * T ≤ T ^ 3 := (pow_two T).ge.trans (Nat.pow_le_pow_right hT (by decide))
    have h3 : T ^ 3 ≤ 2 ^ (u + w) * T ^ 3 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have h4 : 2 ^ w * T ≤ 2 ^ (u + w) * T ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (w.le_add_left u)) h1
    rw [mul_assoc]
    omega
  -- A reduction can compute the new context. It remains to hide the child's unused labels at a deeper group `g`.
  refine ⟨fun k' => Keeps.mix _ fun q => Keeps.mix _ fun r => ((ctx.keeps r.1).comp
    (((IsProj.const _).hasCirc (s := 0)).prodMk (small.put ..))).mono (by omega), fun g level β => ?_⟩
  have off : g.1 ≠ bin u i := fun h => by rw [h, num_bin lt] at level; omega
  -- Puncture the key of the parent at `g`.
  obtain ⟨Θ, keeps, punc⟩ := ctx.puncture secure small le (Nat.le_of_succ_le level) β
  -- The records of the two children, where the child `b` has the key `k` for its labels.
  let χ (q : (V n × V n) × (V n × V n × V n) × Ξ) (k : KX) (b' : F2) : Record n u w St KX :=
    if b' = b then spent k (S.whole q.1.1) q.1.2 else S.record (Frame.succ (bin u i)) a q.2.1
  -- The parent's outputs at `g`. For the child `b` they are the masked selected labels `y` and uniform strings.
  let W (q : (V n × V n) × (V n × V n × V n) × Ξ) (ℓ : Cell Om Pc → V n) (Z : F2 → Cell Om Pc → F2 → V n × Pd)
      (y : Cell Om Pc → V n) (b' : F2) : Entry n (Cell Om Pc) R Out :=
    if b' = b then (plant₂ y β fun c v => (Z b c v).1, 0, 0)
    else S.entry (bin u i) (S.record (Frame.succ (bin u i)) a q.2.1) g (plant₂ (fun c => S.pad (ℓ c) b') β (Z b'))
  -- So the encoding is made from the child's punctured key and its selected labels.
  refine ⟨fun x => (unif _).bind fun q : (V n × V n) × (V n × V n × V n) × Ξ =>
    (unif _).bind fun r : (V n × (Cell Om Pc → V n)) × (F2 → Cell Om Pc → F2 → V n × Pd) =>
      Θ r.1 ((bin u i, χ q x.1.1), W q r.1.2 r.2 (x.1.2 + fun c => (S.pad (r.1.2 c) b).1),
        put x.2.2 (bin u i) (S.sim q.2.2 x.2.1 + S.mask q.1.2)),
    Keeps.mix _ fun q => Keeps.mix _ fun r => ?_, fun k' p cells => Indist.bind _ fun q => ?_⟩
  -- A reduction can compute this map.
  · have records : IsProj fun k => (bin u i, χ q k) := by
      unfold χ spent
      fun_prop
    have values : IsProj (W q r.1.2 r.2) := by
      unfold W plant₂
      fun_prop
    have masked : HasCirc (fun ℓ' : Cell Om Pc → V n => ℓ' + fun c => (S.pad (r.1.2 c) b).1) (T * T) := by
      refine ((IsProj.id.hasCirc (s := 0)).add ((IsProj.const _).hasCirc (s := 0))).mono ?_
      have := small.lens
      simpa [card_idx] using Nat.mul_le_mul (show len (Om × Pc) ≤ T by omega) (show n ≤ T by omega)
    refine ((keeps r.1).comp (((records.comp (by fun_prop)).hasCirc (s := 0)).prodMk
      (((values.comp_circ masked).comp_proj (by fun_prop)).prodMk
        ((small.put ..).comp_proj (by fun_prop))))).mono (by omega)
  -- Puncturing the child's key at `g` changes no output of the parent at another group.
  · have agree (b' g' P) (h : g' ≠ g) :
        S.entry (Out := Out) (bin u i) (χ q (S.whole k') b') g' P = S.entry (bin u i) (χ q (S.punc g k') b') g' P := by
      unfold χ
      split_ifs
      exacts [entry_spent_congr (by rw [S.value_whole, S.value_punc g k' g' h]) .., rfl]
    have := punc (bin u i) _ _ (put p.2 (bin u i) (S.sim q.2.2 p.1 + S.mask q.1.2))
      (by simpa only [System.cells, put, off, ite_false] using cells) agree
    -- The unused labels of `k'` are masked by uniform pads, so a shift of these pads removes them.
    let shift (r : (V n × (Cell Om Pc → V n)) × (F2 → Cell Om Pc → F2 → V n × Pd)) :=
      (r.1, Function.update r.2 b fun c v => (S.lab (S.leaf k' g) c v + (r.2 b c v).1, (r.2 b c v).2))
    have inv : Function.Involutive shift := fun r => by
      simp [shift, ← add_assoc, LinearBits.add_self]
    have same (r) (b') : W q r.1.2 (shift r).2 (S.labels k' g β + fun c => (S.pad (r.1.2 c) b).1) b' =
        S.entry (bin u i) (χ q (S.whole k') b') g (plant₂ (fun c => S.pad (r.1.2 c) b') β (r.2 b')) := by
      by_cases hb : b' = b
      · subst hb
        simp only [W, χ, shift, ite_true, Parts.entry, off, ite_false, spent, S.value_whole, Function.update_self]
        refine Prod.ext (funext₂ fun c v => ?_) rfl
        by_cases hv : v = β c <;> simp [plant₂, labels, hv]
      · simp only [W, χ, shift, hb, ite_false, Function.update_of_ne hb]
    rw [← law_bijective inv.bijective, law_bind]
    convert this using 5 with r
    exact Prod.ext (funext (same r)) rfl

end Pke.Path.Pass.System
