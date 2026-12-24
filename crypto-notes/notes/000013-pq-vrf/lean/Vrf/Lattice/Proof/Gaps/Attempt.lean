import Vrf.Lattice.Statement.Complete
import Vrf.Lattice.Proof.Bytes.Main
import Vrf.Lattice.Proof.Streams.Main
/-! # One attempt on new points -/
noncomputable section
namespace Vrf.Lattice.Gaps
open Classical Common Vrf.Core Vrf.Streams Streams
open scoped ENNReal
variable {P : Params} {α : Type}

theorem mean_le_of_mass {p : PMF α} {E : α → Prop} {e : ℝ} (h : mass p {a | E a} ≤ e) : mean p (fun a => ind (E a)) ≤ .ofReal e := by
  rw [mean_ind, ← ENNReal.ofReal_toReal (event_ne_top p _)]; exact ENNReal.ofReal_le_ofReal h
theorem mean_le_near {p p' : PMF α} {e : ℝ} (h : statDist p p' ≤ e) {φ : α → ℝ≥0∞} (h1 : ∀ a, φ a ≤ 1) :
    mean p φ ≤ mean p' φ + .ofReal e := (mean_le_add_excess p p' h1).trans (add_le_add le_rfl (excess_le_ofReal h))

/-- The verdict of an attempt on the streams of H(3, ·) and H(1, ·). -/
def verdict (rule : Rule) (k : SecretKey P) (b : Vec P.n6) (claim : Bytes) (s ch : P.Stream) : Verdict P :=
  judge k.K k.K7 b claim (walk rule k.S (challenge ch) (fun j => coin P s (P.draws + j)) (drawState P s))
/-- An attempt fails with a chance at most 1 - rate + η₁ + η₂. -/
theorem fail_le (hW : WalkEnds P) {η₁ η₂ r : ℝ} (h₁ : Draw.Close P η₁) {rule : Rule} {k : SecretKey P} (short : k.S.Short P.a)
    (h₂ : ∀ ch y, statDist ((each P.T fun _ => anyWord P.coin).map fun u => walk rule k.S ch u y) (exactWalk k.S ch y) ≤ η₂)
    {b claim} (hr : r ≤ rate k.K k.K7 b claim) :
    mean (unif P.Stream) (fun s => mean (unif P.Stream) fun ch => ind (¬ (verdict rule k b claim s ch).body.isSome)) ≤
      .ofReal (1 - r) + .ofReal η₂ + .ofReal η₁ := by
  let φ (e : Option (State P)) := ind (¬ (judge k.K k.K7 b claim e).body.isSome)
  have e := congrArg (mean · fun e => φ (e.map Prod.fst)) (hW.2 k.S short)
  simp only [mean_bind', mean_pure', Option.map_map, mean_const, Function.comp_def, Option.map_id'] at e
  have last : mean (ends P) φ ≤ .ofReal (1 - r) := by
    have := mean_ind_add_not (ends P) fun e => (judge k.K k.K7 b claim e).body.isSome
    rw [← ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ((add_comm ..).trans this) |>.symm]
    rw [rate, mass, ← mean_ind, mean_map] at hr
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top (ends P) _), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hr _)
  rw [mean_comm]
  calc _ ≤ mean (unif P.Stream) fun ch => mean (Draw.exact P) (fun y => mean (exactWalk k.S (challenge ch) y) φ + .ofReal η₂) + .ofReal η₁ :=
        mean_mono _ fun ch _ => by
          have := mean_le_near h₁ (φ := fun u => φ (walk rule k.S (challenge ch) u.2 u.1)) fun _ => ind_le_one _
          simp only [Draw.drawn, Streams.both, mean_map, mean_bind] at this
          refine this.trans (add_le_add (mean_mono _ fun y _ => ?_) le_rfl)
          simpa only [mean_map] using mean_le_near (h₂ (challenge ch) y) (φ := φ) fun _ => ind_le_one _
    _ ≤ _ := by
      simp only [mean_add_const]
      rw [mean_comm, e]; gcongr
theorem tag_le {β : Type} (p : PMF α) {tag msg : α → β} (cut : β → β) (h : ∀ y, cut (msg y) = tag y) (U : Finset β) :
    mean p (fun y => ind (msg y ∈ U)) ≤ U.card * ⨆ t, p.map tag t := by
  have := mean_ind_mem_le (p.map tag) (le_iSup _) (U.image cut : Set β) U.card
    (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast Finset.card_image_le)
  rw [mean_map] at this
  exact (mean_ind_mono _ fun y _ hy => Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hy, h y⟩)).trans this
theorem state_le {η₁ : ℝ} (h₁ : Draw.Close P η₁) {φ : State P → ℝ≥0∞} (h : ∀ y, φ y ≤ 1) :
    mean (unif P.Stream) (fun s => φ (drawState P s)) ≤ mean (Draw.exact P) φ + .ofReal η₁ := by
  simpa only [Draw.drawn, Streams.both, mean_map, mean_bind, mean_const] using mean_le_near h₁ (φ := fun u => φ u.1) fun _ => h _
/-- The first message of an attempt lies in a given set with a chance at most its size times the heaviest tag, plus η₁. -/
theorem message_le {η₁ : ℝ} (h₁ : Draw.Close P η₁) (K : Head P) (K7 : Binding P) (b claim) (U : Finset Bytes) :
    mean (unif P.Stream) (fun s => ind ((drawState P s).message K K7 b claim ∈ U)) ≤ U.card * heaviest K K7 + .ofReal η₁ := by
  refine (state_le h₁ (φ := fun y => ind (y.message K K7 b claim ∈ U)) fun _ => ind_le_one _).trans (add_le_add ?_ le_rfl)
  refine tag_le (Draw.exact P) (tag := fun y => bindCells K7 y.1 (y.expand K)) (msg := fun y => y.message K K7 b claim)
    (fun m => (m.drop (2 + claim.length)).take (P.cell * (256 * P.bind) * P.T)) (fun y => ?_) U
  simp only [State.message, firstMessage]
  rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (bindCells_length ..)]
theorem message_length (y : State P) (K : Head P) (K7 : Binding P) (b claim) :
    (y.message K K7 b claim).length = 2 + claim.length + P.cell * (256 * P.bind) * P.T + P.logQ / 8 * P.m * P.T := by
  simp only [State.message, firstMessage, List.length_append, toLE_length, bindCells_length, valueCells_length]

theorem sum_sq (l : List ℤ) (h : ∀ a ∈ l, a = -1 ∨ a = 0 ∨ a = 1) : (l.map fun a => a * a).sum = l.countP (· ≠ 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.countP_cons]
    rcases h a List.mem_cons_self with rfl | rfl | rfl <;> simp [add_comm]
/-- The first secret of every key has the stated weight. -/
theorem inner_draw (hw : P.weight ≤ 256 * P.n0) (s : P.Stream) : (Secrets.draw P s).s0.inner (Secrets.draw P s).s0 = P.weight := by
  obtain ⟨h₁, h₂, h₃⟩ := (Streams.Main.weight P.stream _ _ 0 hw).1 s
  have e : (Secrets.draw P s).s0.list = fixedWeight s (256 * P.n0) P.weight 0 := by
    refine (Vec.list_of (n := P.n0) (fun i => (fixedWeight s (256 * P.n0) P.weight 0).getD i 0) 0).trans ?_
    refine List.ext_getElem (by simp [h₁]) fun i _ hi => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [← h₂, ← sum_sq _ h₃, ← e, Vec.list_map, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Vec.inner]
  exact Finset.sum_congr rfl fun i _ => List.sum_ofFn.symm
end Vrf.Lattice.Gaps
