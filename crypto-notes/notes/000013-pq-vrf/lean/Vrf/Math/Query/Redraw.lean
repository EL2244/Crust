import Vrf.Math.Query.Posterior
import LowerBounds.Common.Oracle
/-! # Redrawing a part of a uniform oracle

One involution gives two facts: the oracle is uniform outside the points that somebody knows, and
an oracle and its copy with some answers drawn afresh are exchangeable if the choice of those points does not depend on
their own answers. -/
noncomputable section
namespace Vrf.Bounds
open Classical Common Function
open scoped ENNReal
variable {P A C : Type} {Y : P → Type}

/-- The oracle `H` with the answers of `H'` on the set `S`. -/
def redraw (S : P → Prop) (H H' : Oracle P Y) : Oracle P Y := fun p => if S p then H' p else H p
theorem redraw_of {S : P → Prop} {p : P} (h : S p) (H H' : Oracle P Y) : redraw S H H' p = H' p := if_pos h
theorem redraw_of_not {S : P → Prop} {p : P} (h : ¬ S p) (H H' : Oracle P Y) : redraw S H H' p = H p := if_neg h
theorem redraw_redraw (S : P → Prop) (H H' : Oracle P Y) : redraw S (redraw S H H') (redraw S H' H) = H :=
  funext fun p => by by_cases h : S p <;> simp [redraw, h]
theorem redraw_point [DecidableEq P] (z : P) (H H' : Oracle P Y) : redraw (· = z) H H' = update H z (H' z) :=
  funext fun p => by
    by_cases h : p = z
    · subst h; simp [redraw]
    · simp [redraw, h]
theorem redraw_eq_onto (S : P → Prop) (H H' : Oracle P Y) : redraw S H H' = (Table.part S H').onto H :=
  funext fun p => by by_cases h : S p <;> simp [redraw, Table.part, Table.onto, h]
theorem Table.Fits.onto_eq_redraw {D : Table P Y} {H : Oracle P Y} (h : D.Fits H) (H' : Oracle P Y) :
    D.onto H' = redraw (fun p => ¬ D.Has p) H H' :=
  funext fun p => by rw [h.onto_apply]; by_cases c : D.Has p <;> simp [redraw, c]

/-- The choice of the set `S H` does not depend on the answers in it. -/
def Blind (S : Oracle P Y → P → Prop) : Prop := ∀ H H', (∀ p, ¬ S H p → H' p = H p) → S H' = S H
/-- `D H` is a part of `H` that fixes itself, such as all that an algorithm sees. -/
structure Stopping (D : Oracle P Y → Table P Y) : Prop where
  fits : ∀ H, (D H).Fits H
  same : ∀ H H', (D H).Fits H' → D H' = D H

theorem Blind.redraw {S : Oracle P Y → P → Prop} (h : Blind S) (H H' : Oracle P Y) : S (redraw (S H) H H') = S H :=
  h _ _ fun _ c => redraw_of_not c _ _
theorem blind_const (S : P → Prop) : Blind fun _ : Oracle P Y => S := fun _ _ _ => rfl
theorem Blind.and {S S' : Oracle P Y → P → Prop} (h : Blind S) (h' : Blind S') : Blind fun H p => S H p ∧ S' H p :=
  fun H H' e => by beta_reduce; rw [h H H' fun p c => e p fun a => c a.1, h' H H' fun p c => e p fun a => c a.2]
theorem Stopping.blind {D : Oracle P Y → Table P Y} (h : Stopping D) : Blind fun H p => ¬ (D H).Has p :=
  fun H H' e => by beta_reduce; rw [h.same H H' ((h.fits H).of_agree fun p s => e p (not_not.2 s))]
theorem Stopping.onto {D : Oracle P Y → Table P Y} (h : Stopping D) (H H' : Oracle P Y) : D ((D H).onto H') = D H :=
  h.same _ _ (Table.fits_onto _ _)
theorem stopping_seen (t : Tree P Y A) : Stopping fun H => Tree.seen H t :=
  ⟨fun H => Tree.seen_fits H t, fun _ _ => Tree.seen_of_fits⟩
theorem stopping_part (S : P → Prop) : Stopping fun H : Oracle P Y => Table.part S H :=
  ⟨fun _ => Table.fits_part.2 fun _ _ => rfl, fun H H' h => funext fun p => by
    unfold Table.part; split
    · rw [Table.fits_part.1 h p ‹_›]
    · rfl⟩
theorem stopping_empty : Stopping fun _ : Oracle P Y => fun _ => none := ⟨Table.fits_empty, fun _ _ _ => rfl⟩
/-- A union of two such parts, where the second may be chosen from the first. -/
theorem Stopping.union {D : Oracle P Y → Table P Y} {D' : Table P Y → Oracle P Y → Table P Y} (h : Stopping D)
    (h' : ∀ T, Stopping (D' T)) : Stopping fun H => (D H).union (D' (D H) H) :=
  ⟨fun H => (h.fits H).union ((h' _).fits H), fun H H' e => by
    rw [h.same H H' e.left, (h' _).same H H' (e.right (h.fits H) ((h' _).fits H))]⟩

/-- `p` is the point of call number `j`, counted from zero, and no earlier call was at `p`. -/
def Tree.New (t : Tree P Y A) (j : ℕ) (H : Oracle P Y) (p : P) : Prop :=
  (Tree.asked H t)[j]? = some p ∧ p ∉ (Tree.asked H t).take j
theorem Tree.take_congr {H H' : Oracle P Y} (t : Tree P Y A) (j : ℕ) (h : ∀ p ∈ (asked H t).take j, H' p = H p) :
    (asked H' t).take (j + 1) = (asked H t).take (j + 1) := by
  induction t generalizing j with
  | leaf a => rfl
  | node p k ih =>
    cases j with
    | zero => simp [asked]
    | succ j =>
      have e : H' p = H p := h p (by simp [asked])
      simp only [asked, List.take_succ_cons, e]
      rw [ih _ j fun q m => h q (by simp [asked, m])]
theorem Tree.New.unique {t : Tree P Y A} {j : ℕ} {H : Oracle P Y} {p q : P} (a : New t j H p) (b : New t j H q) : p = q :=
  Option.some.inj (a.1.symm.trans b.1)
theorem Tree.New.mem {t : Tree P Y A} {j : ℕ} {H : Oracle P Y} {p : P} (a : New t j H p) : p ∈ asked H t :=
  List.mem_of_getElem? a.1
theorem Tree.new_iff_take {t : Tree P Y A} {j : ℕ} {H : Oracle P Y} {p : P} : New t j H p ↔
    ((asked H t).take (j + 1))[j]? = some p ∧ p ∉ ((asked H t).take (j + 1)).take j := by
  simp [New, List.take_take]
/-- The choice of the `j`-th new point does not depend on its own answer. -/
theorem Tree.blind_new (t : Tree P Y A) (j : ℕ) : Blind (New t j) := fun H H' e => funext fun p => by
  rw [new_iff_take, new_iff_take, take_congr t j fun q m => e q fun c => c.2 m]
/-- Each point that a run asks is its `j`-th new point for one `j` below the depth. -/
theorem Tree.exists_new {t : Tree P Y A} {n : ℕ} (h : Depth t n) {H : Oracle P Y} {p : P} (m : p ∈ asked H t) :
    ∃ j ∈ Finset.range n, New t j H p := by
  have l := List.idxOf_lt_length_of_mem m
  refine ⟨(asked H t).idxOf p, Finset.mem_range.2 (l.trans_le (h.length H)), ?_, fun c => ?_⟩
  · rw [List.getElem?_eq_getElem l, List.getElem_idxOf]
  · exact lt_irrefl _ ((List.mem_take_iff_idxOf_lt m).1 c)

variable [Fintype P] [∀ p, Fintype (Y p)] [∀ p, Nonempty (Y p)]
theorem mem_oracle (H : Oracle P Y) : H ∈ (oracle P Y).support := by simp [oracle]
/-- **The swap.** Two independent oracles exchange their answers on a set that the exchange does not move. -/
theorem mean_swap (S : Oracle P Y → Oracle P Y → P → Prop)
    (hS : ∀ H H', S (redraw (S H H') H H') (redraw (S H H') H' H) = S H H') (F : Oracle P Y → Oracle P Y → ℝ≥0∞) :
    mean (oracle P Y) (fun H => mean (oracle P Y) (F H)) =
      mean (oracle P Y) fun H => mean (oracle P Y) fun H' => F (redraw (S H H') H H') (redraw (S H H') H' H) := by
  let Ψ : Oracle P Y × Oracle P Y → Oracle P Y × Oracle P Y := fun x =>
    (redraw (S x.1 x.2) x.1 x.2, redraw (S x.1 x.2) x.2 x.1)
  have i : Involutive Ψ := fun x => by simp only [Ψ, hS, redraw_redraw]
  have := mean_unif_equiv i.toPerm fun x => F x.1 x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.symm
variable {S : Oracle P Y → P → Prop} {D : Oracle P Y → Table P Y}
/-- **Exchangeability.** `H` and `H` redrawn on `S H` may change places. -/
theorem Blind.exchange (h : Blind S) (G : Oracle P Y → Oracle P Y → ℝ≥0∞) :
    mean (oracle P Y) (fun H => mean (oracle P Y) fun H' => G H (Bounds.redraw (S H) H H')) =
      mean (oracle P Y) fun H => mean (oracle P Y) fun H' => G (Bounds.redraw (S H) H H') H := by
  rw [mean_swap (fun H _ => S H) fun H H' => h.redraw H H']
  simp only [h.redraw, redraw_redraw]
theorem Blind.mean_eq (h : Blind S) (G : Oracle P Y → ℝ≥0∞) :
    mean (oracle P Y) G = mean (oracle P Y) fun H => mean (oracle P Y) fun H' => G (Bounds.redraw (S H) H H') := by
  simpa using h.exchange fun H _ => G H
/-- **Uniform outside what is known.** -/
theorem Stopping.mean_eq (h : Stopping D) (G : Oracle P Y → ℝ≥0∞) :
    mean (oracle P Y) G = mean (oracle P Y) fun H => mean (oracle P Y) fun H' => G ((D H).onto H') := by
  simp only [(h.fits _).onto_eq_redraw]; exact h.blind.mean_eq G
theorem Stopping.mean_eq' (h : Stopping D) (F : Table P Y → Oracle P Y → ℝ≥0∞) :
    mean (oracle P Y) (fun H => F (D H) H) =
      mean (oracle P Y) fun H => mean (oracle P Y) fun H' => F (D H) ((D H).onto H') := by
  rw [h.mean_eq]; simp only [h.onto]
theorem Stopping.bind_eq (h : Stopping D) :
    ((oracle P Y).bind fun H => (oracle P Y).map (D H).onto) = oracle P Y :=
  ext_mean fun G => by simp only [mean_bind, mean_map]; exact (h.mean_eq G).symm
theorem Blind.bind_eq (h : Blind S) : ((oracle P Y).bind fun H => (oracle P Y).map (Bounds.redraw (S H) H)) = oracle P Y :=
  ext_mean fun G => by simp only [mean_bind, mean_map]; exact (h.mean_eq G).symm
/-- Given a table, the oracle is the table written over a fresh oracle. -/
theorem given_fits (T : Table P Y) : given (oracle P Y) T.Fits = (oracle P Y).map T.onto := by
  have H₀ : Oracle P Y := fun _ => Classical.arbitrary _
  refine ext_mean fun φ => cancel_given (mem_oracle _) (T.fits_onto H₀) ?_
  rw [mul_mean_given', mean_map, (blind_const fun p => ¬ T.Has p).mean_eq fun H => ind (T.Fits H) * φ H,
    ← mean_mul_const]
  congr 1; funext H
  rw [← mean_mul]; congr 1; funext H'
  by_cases c : T.Fits H
  · rw [← c.onto_eq_redraw]; simp [ind, c, T.fits_onto]
  · have : ¬ T.Fits (redraw (fun p => ¬ T.Has p) H H') := fun f =>
      c (f.of_agree fun p s => by simp [redraw, s])
    simp [ind, c, this]
theorem posterior_oracle {V : List (Σ p, Y p)} {H₀ : Oracle P Y} (h : ∀ e ∈ V, H₀ e.1 = e.2) :
    posterior (oracle P Y) (fun H => H) V = (oracle P Y).map (Table.ofLog V).onto := by
  rw [← given_fits]; exact given_congr fun _ _ => (Table.fits_ofLog_iff h).symm
/-- One answer of the oracle is uniform. -/
theorem mean_oracle_update [DecidableEq P] (z : P) (G : Oracle P Y → ℝ≥0∞) :
    mean (oracle P Y) G = mean (oracle P Y) fun H => mean (unif (Y z)) fun y => G (update H z y) := by
  have := congrArg (mean · G) (LowerBounds.Oracle.resample (V := Y) z)
  simp only [mean_bind, mean_map] at this
  convert this.symm <;> (unfold oracle; congr!)
theorem mean_oracle_point (z : P) (φ : Y z → ℝ≥0∞) : mean (oracle P Y) (fun H => φ (H z)) = mean (unif (Y z)) φ := by
  rw [mean_oracle_update z]; simp
/-- The known points and a self-fixing part together: the oracle fits the table `T`, and is uniform outside `T` and
`D H`. -/
theorem Stopping.mean_onto (h : Stopping D) (T : Table P Y) (G : Oracle P Y → ℝ≥0∞) :
    mean (oracle P Y) (fun H => G (T.onto H)) =
      mean (oracle P Y) fun H => mean (oracle P Y) fun H' => G (T.onto ((D (T.onto H)).onto H')) := by
  have b : Blind fun H p => ¬ (D (T.onto H)).Has p := fun H H' e => by
    beta_reduce
    rw [h.same (T.onto H) (T.onto H') ((h.fits _).of_agree fun p s => by simp only [Table.onto, e p (not_not.2 s)])]
  rw [b.mean_eq]
  congr 1; funext H; congr 1; funext H'; congr 1; funext p
  by_cases c : T.Has p
  · obtain ⟨y, e⟩ := Table.has_iff.1 c; simp only [Table.onto_of_some e]
  · rw [Table.onto_of_not_has c, Table.onto_of_not_has c, (h.fits _).onto_apply, Table.onto_of_not_has c]
    by_cases s : (D (T.onto H)).Has p <;> simp [redraw, s]

/-! ## Coins and an oracle -/
/-- Coins from `ν` and an independent random oracle. -/
def world (ν : PMF C) (P : Type) (Y : P → Type) [Fintype P] [∀ p, Fintype (Y p)] [∀ p, Nonempty (Y p)] :
    PMF (C × Oracle P Y) := ν.bind fun c => (oracle P Y).map (c, ·)
theorem mean_world (ν : PMF C) (φ : C × Oracle P Y → ℝ≥0∞) :
    mean (world ν P Y) φ = mean ν fun c => mean (oracle P Y) fun H => φ (c, H) := by
  simp only [world, mean_bind, mean_map]
theorem world_unif [Fintype C] [Nonempty C] : world (unif C) P Y = unif (C × Oracle P Y) := unif_prod.symm
/-- **Given any event that the redrawn points do not touch,** the oracle is still uniform on them. -/
theorem given_world_redraw (ν : PMF C) {S : C → Oracle P Y → P → Prop} (hS : ∀ c, Blind (S c))
    {E : C × Oracle P Y → Prop} (hE : ∀ c H H', E (c, redraw (S c H) H H') ↔ E (c, H)) (φ : C × Oracle P Y → ℝ≥0∞) :
    mean (given (world ν P Y) E) φ =
      mean (given (world ν P Y) E) fun ω => mean (oracle P Y) fun H' => φ (ω.1, redraw (S ω.1 ω.2) ω.2 H') := by
  have := given_bind_eq (μ := world ν P Y) (E := E)
    (fun ω => (oracle P Y).map fun H' => (ω.1, redraw (S ω.1 ω.2) ω.2 H'))
    (ext_mean fun φ => by
      simp only [mean_bind, mean_map, mean_world]
      congr 1; funext c; exact ((hS c).mean_eq fun H => φ (c, H)).symm)
    (fun ω _ ω' m => by obtain ⟨H', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m; exact hE _ _ _)
  conv_lhs => rw [← this]
  simp only [mean_bind, mean_map]
/-- Given an event that the coins and the table `D c H` decide, the oracle is uniform outside that table. -/
theorem given_world_onto (ν : PMF C) {D : C → Oracle P Y → Table P Y} (hD : ∀ c, Stopping (D c))
    {E : C × Oracle P Y → Prop} (hE : ∀ c H H', (D c H).Fits H' → E (c, H) → E (c, H')) (φ : C × Oracle P Y → ℝ≥0∞) :
    mean (given (world ν P Y) E) φ =
      mean (given (world ν P Y) E) fun ω => mean (oracle P Y) fun H' => φ (ω.1, (D ω.1 ω.2).onto H') := by
  simp only [((hD _).fits _).onto_eq_redraw]
  refine given_world_redraw ν (fun c => (hD c).blind) (fun c H H' => ?_) φ
  rw [← ((hD c).fits H).onto_eq_redraw]
  exact ⟨hE c _ _ (by rw [(hD c).onto]; exact (hD c).fits H), hE c _ _ (Table.fits_onto _ _)⟩
/-- The same with a table `T` of known points that the event forces. The event may read `T` and `D c H`. -/
theorem given_world_known (ν : PMF C) {D : C → Oracle P Y → Table P Y} (hD : ∀ c, Stopping (D c)) (T : Table P Y)
    {E : C × Oracle P Y → Prop} (hT : ∀ ω, E ω → T.Fits ω.2)
    (hE : ∀ c H H', (D c H).Fits H' → T.Fits H' → E (c, H) → E (c, H')) {ω₀ : C × Oracle P Y}
    (s : ω₀ ∈ (world ν P Y).support) (e : E ω₀) (φ : C × Oracle P Y → ℝ≥0∞) :
    mean (given (world ν P Y) E) φ =
      mean (given (world ν P Y) E) fun ω => mean (oracle P Y) fun H' => φ (ω.1, T.onto ((D ω.1 ω.2).onto H')) := by
  have st (c) : Stopping fun H => (D c H).union (Table.part T.Has H) := (hD c).union fun _ => stopping_part _
  rw [given_world_onto ν st (fun c H H' f a => hE c H H' f.left ((hT _ a).of_agree
    (Table.fits_part.1 (f.right ((hD c).fits H) ((stopping_part _).fits H)))) a) φ]
  refine mean_congr _ fun ω m => ?_
  have t := hT ω ((mem_given s e).1 m).2
  congr 1; funext H'; congr 2; funext p
  rw [((st _).fits _).onto_apply, t.onto_apply, ((hD _).fits _).onto_apply, Table.has_union, Table.has_part]
  by_cases T.Has p <;> by_cases (D ω.1 ω.2).Has p <;> simp [*]
end Vrf.Bounds
