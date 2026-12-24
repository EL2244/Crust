import Vrf.Hash.OneInput.Proof.Fail
/-! All values drawn first, and the oracle programmed to agree with them: this is the real game unless seeds coincide. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View Function
open scoped ENNReal
variable {Msg X α ι Y : Type} {s : Shape Msg} {e : s.Pt ↪ X} {n : ℕ}

/-- The value of some index that meets P, or d. -/
def pickOr (P : ι → Prop) (f : ι → Y) (d : Y) : Y := if h : ∃ i, P i then f h.choose else d
theorem pickOr_eq {P : ι → Prop} {f : ι → Y} {d : Y} {i : ι} (h : P i) (u : ∀ j, P j → j = i) : pickOr P f d = f i := by
  rw [pickOr, dif_pos ⟨i, h⟩, u _ (Exists.choose_spec ⟨i, h⟩)]
theorem pickOr_none {P : ι → Prop} {f : ι → Y} {d : Y} (h : ∀ i, ¬ P i) : pickOr P f d = d := dif_neg fun ⟨i, k⟩ => h i k
theorem pickOr_congr {P P' : ι → Prop} {f f' : ι → Y} {d d' : Y} (h : ∀ i, P i ↔ P' i) (k : ∀ i, P i → f i = f' i) (l : d = d') :
    pickOr P f d = pickOr P' f' d' := by
  obtain rfl : P = P' := funext fun i => propext (h i)
  unfold pickOr; split
  exacts [k _ (Exists.choose_spec ‹_›), l]

abbrev Entry (s : Shape Msg) (n : ℕ) := Fin n × s.Slot × Msg
abbrev Entry.cell (a : Entry s n) : Cell s n := (a.1, a.2.1)
/-- The simulator's draw and the outputs. -/
abbrev Full (s : Shape Msg) (X : Type) (n : ℕ) := Draw s X n × (Entry s n → Node)
variable (e) (salt : Fin n → Half)
abbrev tipOf (w : Draw s X n) (a : Entry s n) : s.Pt := w.tip e salt a.cell a.2.2
/-- The oracle with all points programmed. -/
def whole (ω : Full s X n) (x : X) : Node := pickOr (fun a => e (tipOf e salt ω.1 a) = x) ω.2
  (pickOr (fun a : Cell s n × Part s => e (ω.1.point e salt a.1 a.2) = x) ω.1.2.2.1 (ω.1.1 x))
def Good (w : Draw s X n) : Prop := Injective w.2.1 ∧ Injective fun k => w.val k .seed
variable {e salt} {w w' : Draw s X n} {k k' : Cell s n}
theorem point_zero (i) : w.point e salt k (.chain i 0) = .start (w.val k .seed) (ix i) := rfl
theorem point_succ (i) (j : Fin s.top) : w.point e salt k (.chain i j.succ) =
    .step (salt k.1) (ix (32 * k.2 + i)) (.ofNat _ j) (w.val k (.chain i j.castSucc)) := rfl
theorem pk_salt (u) : (w.pk e salt u).salt = salt u := Table.salt_append ..
section
variable (ok : s.Ok) (hs : Injective salt)
include ok
theorem chain_inj {i i' : Fin s.v} (h : ix i = ix i') : i = i' :=
  Fin.ext (ix_inj (by have := ok.chains; omega) (by have := ok.chains; omega) h)
include hs
theorem cell_salt (h : salt k.1 = salt k'.1) (l : ix k.2 = ix k'.2) : k = k' := Prod.ext (hs h) (ok.slot l)
theorem cell_pk (h : w.pk e salt k.1 = w'.pk e salt k'.1) (l : ix k.2 = ix k'.2) : k = k' :=
  cell_salt ok hs ((pk_salt _).symm.trans ((congrArg Table.Key.salt h).trans (pk_salt _))) l
theorem step_inj {i i' : Fin s.v} {j j' : Fin s.top} (h : salt k.1 = salt k'.1) (a : ix (32 * k.2 + i) = ix (32 * k'.2 + i'))
    (b : Fin.ofNat 65536 j = Fin.ofNat 65536 j') : k = k' ∧ i = i' ∧ j = j' := by
  have := ok.slot_lt k.2; have := ok.slot_lt k'.2; have := ok.chains; have := ok.steps
  have := ix_inj (by omega) (by omega) a
  have : j.1 % 65536 = j'.1 % 65536 := congrArg Fin.val b
  exact ⟨Prod.ext (hs h) (Fin.ext (by omega)), Fin.ext (by omega), Fin.ext (by omega)⟩
theorem tip_inj {a a' : Entry s n} (h : tipOf e salt w a = tipOf e salt w' a') : a = a' := by
  simp only [Draw.tip, Point.output.injEq] at h
  have := cell_pk ok hs (k := a.cell) (k' := a'.cell) h.1 h.2.1
  exact Prod.ext (Prod.ext_iff.1 this).1 (Prod.ext (Prod.ext_iff.1 this).2 h.2.2.2.2.2)
theorem point_inj (g : Good w) {p p' : Part s} (h : w.point e salt k p = w.point e salt k' p') : (k, p) = (k', p') := by
  rcases p with _ | _ | ⟨i, j⟩ | _ | ⟨m, t⟩ <;> rcases p' with _ | _ | ⟨i', j'⟩ | _ | ⟨m', t'⟩ <;>
    (try cases j using Fin.cases) <;> (try cases j' using Fin.cases) <;>
    simp only [Draw.point, Fin.cases_zero, Fin.cases_succ, reduceCtorEq, Point.slot.injEq, Point.rand.injEq, Point.start.injEq,
      Point.step.injEq, Point.leaf.injEq, Point.digest.injEq] at h
  · rw [show k = k' from Prod.ext (g.1 h.1) (ok.slot h.2)]
  · rw [show k = k' from g.2 h]
  · rw [show k = k' from g.2 h.1, chain_inj ok h.2]
  · obtain ⟨rfl, rfl, rfl⟩ := step_inj ok hs h.1 h.2.1 h.2.2.1; rfl
  · rw [cell_salt ok hs h.1 h.2.1]
  · rw [cell_pk ok hs h.1 h.2.1, h.2.2.2.1, ok.counter h.2.2.2.2]
end
theorem point_ne_output {p pk c t r y m} : w.point e salt k p ≠ .output pk c t r y m := by
  rcases p with _ | _ | ⟨i, j⟩ | _ | _ <;> (try cases j using Fin.cases) <;> simp [Draw.point]
theorem point_ne_parent {p l r} : w.point e salt k p ≠ .parent l r := by
  rcases p with _ | _ | ⟨i, j⟩ | _ | _ <;> (try cases j using Fin.cases) <;> simp [Draw.point]
theorem whole_parent (ω : Full s X n) : parI s (whole e salt ω ∘ e) = parI s (ω.1.1 ∘ e) := by
  funext _ _ l r
  exact (pickOr_none fun a h => by simpa [Draw.tip] using h).trans (pickOr_none fun a h => point_ne_parent (e.injective h))
theorem node_congr {N : Type} {par : ℕ → ℕ → N → N → N} {f f' : ℕ → N} {h : ℕ} (k : ∀ c < 2 ^ h, f c = f' c) (l i : ℕ)
    (b : (i + 1) * 2 ^ l ≤ 2 ^ h) : nodeI par f l i = nodeI par f' l i := by
  induction l generalizing i with
  | zero => exact k i (by omega)
  | succ l ih =>
    rw [pow_succ] at b
    rw [nodeI_succ, nodeI_succ, ih _ (by nlinarith [Nat.two_pow_pos l]), ih _ (by nlinarith)]
theorem siblings_congr {N : Type} {par : ℕ → ℕ → N → N → N} {f f' : ℕ → N} {h c : ℕ} (k : ∀ c < 2 ^ h, f c = f' c) (hc : c < 2 ^ h) :
    siblingsI par f h c = siblingsI par f' h c := by
  rw [siblingsI_eq, siblingsI_eq]
  refine List.map_congr_left fun l hl => node_congr k _ _ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (List.mem_range.1 hl)
  have : c / 2 ^ l ^^^ 1 < 2 ^ (j + 1) := Nat.xor_lt_two_pow (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))
    (Nat.one_lt_two_pow (by omega))
  rw [add_assoc, pow_add, mul_comm]; exact Nat.mul_le_mul_left _ this

section
variable (ok : s.Ok) (hs : Injective salt) {ω : Full s X n} (g : Good ω.1)
include ok hs
theorem whole_tip (a : Entry s n) : whole e salt ω (e (tipOf e salt ω.1 a)) = ω.2 a :=
  pickOr_eq rfl fun _ h => tip_inj ok hs (e.injective h)
include g
theorem whole_point (k p) : whole e salt ω (e (ω.1.point e salt k p)) = ω.1.val k p :=
  (pickOr_none fun _ h => point_ne_output (e.injective h).symm).trans
    (pickOr_eq (i := (k, p)) rfl fun _ h => point_inj ok hs g (e.injective h))
theorem whole_seed (k : Cell s n) : seedI s (whole e salt ω ∘ e) (ω.1.2.1 k.1) k.2 = ω.1.val k .seed := whole_point ok hs g k .seed
theorem whole_rand (k : Cell s n) : randI s (whole e salt ω ∘ e) (ω.1.2.1 k.1) k.2 = ω.1.r k := by
  rw [randI, whole_seed ok hs g]; exact congrArg (cut s.n · s.short) (whole_point ok hs g k .rand)
theorem whole_chain (k : Cell s n) (i : Fin s.v) (j : Fin (s.top + 1)) :
    chainI s (whole e salt ω ∘ e) (ω.1.2.1 k.1) (salt k.1) k.2 i j = ω.1.val k (.chain i j) := by
  induction j using Fin.induction with
  | zero => rw [chainI, Fin.val_zero, run_self, whole_seed ok hs g]; exact whole_point ok hs g k (.chain i 0)
  | succ j ih =>
    rw [chainI, Fin.val_succ, run_succ _ _ _ _ _ _ (Nat.zero_le _), ← chainI, show (j : ℕ) = j.castSucc from rfl, ih]
    exact whole_point ok hs g k (.chain i j.succ)
theorem whole_leaf (u) (c) (hc : c < 2 ^ s.h) : leafI s (whole e salt ω ∘ e) (ω.1.2.1 u) (salt u) c = ω.1.leaf u c := by
  have a := whole_rand ok hs g (e := e) (u, ⟨c, hc⟩)
  have b (i) := whole_chain ok hs g (e := e) (u, ⟨c, hc⟩) i (.last _)
  rw [leaf_eq, Draw.leaf, show Fin.ofNat _ c = ⟨c, hc⟩ from Fin.ext (Nat.mod_eq_of_lt hc), a]
  simp only [Fin.val_last] at b; simp only [b]
  exact whole_point ok hs g (u, ⟨c, hc⟩) .leaf
theorem whole_pk (u) : pubI salt (whole e salt ω ∘ e) ω.1.2.1 u = ω.1.pk e salt u := by
  rw [pubI, key_eq, whole_parent, node_congr (whole_leaf ok hs g u) _ _ (by simp)]; rfl
theorem whole_pick (k : Cell s n) (m) : pickI s (whole e salt ω ∘ e) (ω.1.pk e salt k.1) k.2 (ω.1.r k) m = ω.1.choice k m :=
  congrArg (chooseI s · m) (funext fun t => whole_point ok hs g k (.digest m t))
theorem whole_eval (a : Entry s n) : evalI s (whole e salt ω ∘ e) (ω.1.2.1 a.1) (pubI salt (whole e salt ω ∘ e) ω.1.2.1 a.1) a.2.1 a.2.2 =
    (ω.1.choice a.cell a.2.2).map fun _ => ω.2 a := by
  rw [eval_eq, whole_pk ok hs g, pk_salt, whole_rand ok hs g a.cell, whole_pick ok hs g a.cell]
  refine Option.map_congr fun z hz => Eq.trans ?_ (whole_tip (e := e) ok hs a)
  simp only [whole_chain ok hs g a.cell, tipOf, Draw.tip, hz, Option.getD_some]; rfl
theorem whole_act (χ corrupt) (a) : ansI e χ corrupt salt (whole e salt ω ∘ e) ω.1.2.1 (.act a) = ω.1.answer e corrupt a := by
  rcases a with ⟨u, ⟨c, m⟩, _⟩ | u
  · refine congrArg (·, ()) ?_
    rw [prove_eq, whole_pk ok hs g, pk_salt, whole_rand ok hs g (u, c), whole_pick ok hs g (u, c), whole_parent,
      siblings_congr (whole_leaf ok hs g u) c.2]
    simp only [whole_chain ok hs g (u, c)]
  · rfl
end

/-- The programmed oracle, with the values that it covers. -/
def turn (e : s.Pt ↪ X) (salt : Fin n → Half) (ω : Full s X n) : Full s X n :=
  ((whole e salt ω, ω.1.2.1, fun a => ω.1.1 (e (ω.1.point e salt a.1 a.2)), ω.1.2.2.2), fun a => ω.1.1 (e (tipOf e salt ω.1 a)))
theorem turn_inj (ok : s.Ok) (hs : Injective salt) (ω ω' : Full s X n) (g : Good ω.1) (g' : Good ω'.1)
    (h : turn e salt ω = turn e salt ω') : ω = ω' := by
  simp only [turn, Prod.mk.injEq] at h
  obtain ⟨⟨a, b, c, d⟩, f⟩ := h
  have pk (u) : ω.1.pk e salt u = ω'.1.pk e salt u := by rw [← whole_pk ok hs g, ← whole_pk ok hs g', a, b]
  have sd (k) : ω.1.val k .seed = ω'.1.val k .seed := by rw [← whole_seed ok hs g (e := e), ← whole_seed ok hs g' (e := e), a, b]
  have r (k) : ω.1.r k = ω'.1.r k := by rw [← whole_rand ok hs g (e := e), ← whole_rand ok hs g' (e := e), a, b]
  have ch (k i j) : ω.1.val k (.chain i j) = ω'.1.val k (.chain i j) := by
    rw [← whole_chain ok hs g (e := e), ← whole_chain ok hs g' (e := e), a, b]
  have pt (k p) : ω.1.point e salt k p = ω'.1.point e salt k p := by
    rcases p with _ | _ | ⟨i, j⟩ | _ | _ <;> simp only [Draw.point, b, sd, r, ch, pk]
  have v (k p) : ω.1.val k p = ω'.1.val k p := by rw [← whole_point ok hs g (e := e), ← whole_point ok hs g' (e := e), a, pt]
  have tp (z) : tipOf e salt ω.1 z = tipOf e salt ω'.1 z := by simp only [Draw.tip, Draw.choice, v, r, pk]
  refine Prod.ext (Prod.ext (funext fun x => ?_) (Prod.ext b (Prod.ext (funext fun z => v z.1 z.2) d)))
    (funext fun z => by rw [← whole_tip ok hs (e := e), ← whole_tip ok hs (e := e) (ω := ω'), a, tp])
  by_cases u : ∃ z, e (tipOf e salt ω.1 z) = x
  · obtain ⟨z, rfl⟩ := u; exact (congrFun f z).trans (by rw [tp])
  by_cases u' : ∃ z : Cell s n × Part s, e (ω.1.point e salt z.1 z.2) = x
  · obtain ⟨z, rfl⟩ := u'; exact (congrFun c z).trans (by rw [pt])
  · have := congrFun a x
    rwa [whole, whole, pickOr_none (not_exists.1 u), pickOr_none (not_exists.1 u'), pickOr_none (by simpa only [tp] using not_exists.1 u),
      pickOr_none (by simpa only [pt] using not_exists.1 u')] at this
variable [Fintype X] [Fintype Msg]
theorem mean_real (ψ : Real X n → ℝ≥0∞) : mean (unif (Full s X n)) (fun ω => ψ (ω.1.1, ω.1.2.1)) = mean (unif (Real X n)) ψ := by
  simp only [mean_unif_prod, mean_const]
theorem bad_le : mean (unif (Full s X n)) (fun ω => ind (¬ Good ω.1)) ≤ .ofReal ((n * 2 ^ s.h) ^ 2 / 2 ^ 256) := by
  let L : Lens (Cell s n × Part s → Node) (Cell s n → Node) :=
    ⟨fun v k => v (k, .seed), fun v u a => if a.2 = .seed then u a.1 else v a, fun _ _ => by simp,
      fun _ _ => funext fun a => by
        obtain ⟨k, p⟩ := a; by_cases h : p = .seed <;> simp [h]⟩
  have two : mean (unif (Cell s n × Part s → Node)) (fun v => ind (¬ Injective fun k => v (k, .seed))) ≤
      (Fintype.card (Cell s n) : ℝ≥0∞) ^ 2 / 2 * (Fintype.card Node : ℝ≥0∞)⁻¹ := by
    rw [L.redraw]
    refine mean_le _ fun v _ => le_of_eq_of_le (mean_congr _ fun u _ => ?_) (View.birthday (ι := Cell s n) (W := Node))
    exact congrArg (fun f => ind (¬ Injective f)) (L.get_put v u)
  refine (mean_mono _ fun ω _ => (ind_mono not_and_or.1).trans (ind_or_le _ _)).trans ?_
  simp only [mean_add, mean_unif_prod, mean_const, Draw.val]
  refine (add_le_add View.birthday two).trans ?_
  have : (n : ℝ≥0∞) ≤ n * 2 ^ s.h := le_mul_of_one_le_right zero_le (one_le_pow₀ one_le_two)
  rw [inv_node, div_eq_mul_one_div (_ ^ 2 : ℝ), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ← add_mul,
    ← ENNReal.add_halves ((n * 2 ^ s.h) ^ 2)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
/-- A mean over the draws, at the programmed oracle, against the real one. -/
theorem whole_le (ok : s.Ok) (hs : Injective salt) (φ : Full s X n → ℝ≥0∞) (ψ : Real X n → ℝ≥0∞) (h1 : ∀ ω, φ ω ≤ 1)
    (h : ∀ ω, Good ω.1 → φ ω ≤ ψ (whole e salt ω, ω.1.2.1)) :
    mean (unif (Full s X n)) φ ≤ mean (unif (Real X n)) ψ + .ofReal ((n * 2 ^ s.h) ^ 2 / 2 ^ 256) := by
  refine le_trans (mean_mono _ fun ω _ => ?_) ((mean_add ..).trans_le (add_le_add ((mean_inj (turn e salt) (Good ·.1)
    (turn_inj ok hs) fun ω => ψ (ω.1.1, ω.1.2.1)).trans (mean_real ψ).le) bad_le))
  by_cases g : Good ω.1
  · rw [ind_pos g, one_mul]; exact (h ω g).trans le_self_add
  · rw [ind_pos (p := ¬ _) g]; exact (h1 ω).trans le_add_self
end Vrf.Hash.OneInput
