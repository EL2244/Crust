import CostOfPrivacy.Protocols.Beaver

/-!
# One triple for each AND gate

Beaver's protocol on a circuit. Round `t` opens the two factors of gate `t`, masked by the `t`th triple. To keep the
messages simple, it repeats the announcements of the earlier rounds.
-/

noncomputable section

namespace CostOfPrivacy

namespace Circuit

open Finset Masks Beaver

variable {k n m : ℕ} [NeZero k]

/-- An XOR of one bit from each party and of some gates. -/
structure Form (k n m : ℕ) where
  own : Fin k → Str n → Bit
  uses : Finset (Fin m)

/-- For each gate, the two masked factors or a share of them. -/
abbrev Factors (m : ℕ) := Fin m → Bit × Bit

/-- Party `j`'s share of the output of gate `s`. -/
def share (j : Fin k) (dealt : Fin m → Triple) (opened : Factors m) (s : Fin m) : Bit :=
  (dealt s).2.2 + (opened s).1 * (dealt s).2.1 + (opened s).2 * (dealt s).1 +
    if j = 0 then (opened s).1 * (opened s).2 else 0

def Form.share (F : Form k n m) (j : Fin k) (input : Str n) (dealt : Fin m → Triple) (opened : Factors m) : Bit :=
  F.own j input + ∑ s ∈ F.uses, Circuit.share j dealt opened s

def Form.value (F : Form k n m) (gate : Fin m → Fn k n) (x : Inputs k n) : Bit :=
  ∑ j, F.own j (x j) + ∑ s ∈ F.uses, gate s x

variable (left right : Fin m → Form k n m) (out : Form k n m) (gate : Fin m → Fn k n)

def announce (j : Fin k) (input : Str n) (dealt : Fin m → Triple) (opened : Factors m) (t : ℕ) : Factors m := fun s =>
  if s ≤ t then ((left s).share j input dealt opened + (dealt s).1, (right s).share j input dealt opened + (dealt s).2.1)
  else 0

abbrev protocol : Protocol k n (Fin m → Triple) (Factors m) where
  Coins := Unit
  coins _ := Law.pure ()
  rounds := m
  send j _ v := announce left right j v.start.input v.start.dealt (∑ i, v.received.headD 0 i) v.received.length
  output j v := out.share j v.start.input v.start.dealt (∑ i, v.received.headD 0 i)

/-- The masked factors of all the gates. -/
def opened (x : Inputs k n) (r : Fin k → Fin m → Triple) : Factors m := fun s =>
  ((left s).value gate x + ∑ j, (r j s).1, (right s).value gate x + ∑ j, (r j s).2.1)

/-- The announcements of the first `t` rounds, which everyone hears. -/
def history (x : Inputs k n) (r : Fin k → Fin m → Triple) : ℕ → List (Fin k → Factors m)
  | 0 => []
  | t + 1 => (fun j => announce left right j (x j) (r j) (opened left right gate x r) t) :: history x r t

/-- Each gate multiplies two forms in the earlier gates. -/
structure Wired : Prop where
  product : ∀ s x, gate s x = (left s).value gate x * (right s).value gate x
  left_earlier : ∀ s, ∀ s' ∈ (left s).uses, s' < s
  right_earlier : ∀ s, ∀ s' ∈ (right s).uses, s' < s

variable {left right out gate} {x x' : Inputs k n} {r : Fin k → Fin m → Triple} {t : ℕ}
  (wired : Wired left right gate) (hr : r ∈ (copies m (triple k)).support)

theorem length_history (t : ℕ) : (history left right gate x r t).length = t := by
  induction t <;> simp [history, *]

theorem Form.share_congr (F : Form k n m) {o o' : Factors m} (h : ∀ s ∈ F.uses, o s = o' s) (j : Fin k) (y : Str n)
    (dealt : Fin m → Triple) : F.share j y dealt o = F.share j y dealt o' :=
  congrArg (F.own j y + ·) (sum_congr rfl fun s hs => by simp only [Circuit.share, h s hs])

include wired hr

theorem sum_share (s : Fin m) : ∑ j, share j (r j) (opened left right gate x r) s = gate s x := by
  have equation := sample_mem_support hr s
  rw [triple, Law.mem_support_cond (pr_unif_pos ⟨fun _ => (0, 0, 0), by simp⟩)] at equation
  simp only [share, opened, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, equation.2, wired.product]
  exact (by decide : ∀ u w a b : Bit, a * b + (u + a) * b + (w + b) * a + (u + a) * (w + b) = u * w) _ _ _ _

theorem Form.sum_share (F : Form k n m) :
    ∑ j, F.share j (x j) (r j) (opened left right gate x r) = F.value gate x := by
  simp only [Form.share, Form.value, sum_add_distrib]
  rw [sum_comm, sum_congr rfl fun s _ => Circuit.sum_share wired hr s]

theorem sum_announce (s : Fin m) : ∑ j, announce left right j (x j) (r j) (opened left right gate x r) t s =
    if s ≤ t then opened left right gate x r s else 0 := by
  split_ifs with h
  · refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_sum, Prod.snd_sum, announce, ite_eq_left h, sum_add_distrib, Form.sum_share wired hr] <;> rfl
  · simp only [announce, ite_eq_right h, sum_const_zero]

/-- After `t` rounds the factors of the first `t` gates are open. -/
theorem heard {s : Fin m} (hs : s < t) :
    (∑ i, (history left right gate x r t).headD 0 i) s = opened left right gate x r s := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [history, List.headD_cons, Finset.sum_apply, sum_announce wired hr, ite_eq_left (Nat.le_of_lt_succ hs)]

theorem received_eq (t : ℕ) (j : Fin k) :
    (protocol left right out).received (fun j => ⟨x j, r j, ()⟩) t j = history left right gate x r t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [Protocol.received, history, ih, length_history]
    refine congrArg (· :: _) (funext fun i => funext fun s => ?_)
    refine if_ctx_congr .rfl (fun h => ?_) fun _ => rfl
    have known {s' : Fin m} (lt : s' < s) := heard (x := x) wired hr (lt_of_lt_of_le (b := s.1) lt h)
    rw [(left s).share_congr (o' := opened left right gate x r) fun s' hs' => known (wired.left_earlier s s' hs'),
      (right s).share_congr (o' := opened left right gate x r) fun s' hs' => known (wired.right_earlier s s' hs')]

omit wired hr

theorem run_eq (D : Correlation k (Fin m → Triple)) :
    (protocol left right out).run D x = D.map fun r j => ⟨x j, r j, ()⟩ := by
  simp only [Protocol.run_eq, Law.pi_pure]; rfl

variable (left right gate x x') in
/-- Party `o`'s masks absorb the change that going from `x` to `x'` makes in the factors. -/
def absorb (o : Fin k) : (Fin k → Fin m → Triple) → Fin k → Fin m → Triple :=
  onEach fun s => shift o ((left s).value gate x - (left s).value gate x')
    ((right s).value gate x - (right s).value gate x')

omit [NeZero k] in
theorem map_absorb (o : Fin k) : (copies m (triple k)).map (absorb left right gate x x' o) = copies m (triple k) :=
  map_onEach fun _ => map_shift o _ _

omit [NeZero k] in
theorem absorb_of_ne {o j : Fin k} (h : j ≠ o) : absorb left right gate x x' o r j = r j :=
  funext fun q => by simp [absorb, onEach, shift, h]

omit [NeZero k] in
theorem opened_absorb (o : Fin k) :
    opened left right gate x' (absorb left right gate x x' o r) = opened left right gate x r := by
  refine funext fun s => Prod.ext ?_ ?_ <;>
  · simp only [opened, absorb, onEach, shift, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    ring

include wired

theorem history_absorb {o : Fin k} (inputs : ∀ j ≠ o, x' j = x j) (hr : r ∈ (copies m (triple k)).support) (t : ℕ) :
    history left right gate x' (absorb left right gate x x' o r) t = history left right gate x r t := by
  have hr' : absorb left right gate x x' o r ∈ (copies m (triple k)).support := by
    rw [← map_absorb (left := left) (right := right) (gate := gate) (x := x) (x' := x') o]
    exact Law.mem_support_map.2 ⟨r, hr, rfl⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    refine congrArg₂ List.cons (funext fun j => funext fun s => ?_) ih
    have sums := sum_announce (x := x') (t := t) wired hr' s
    rw [opened_absorb, ← sum_announce wired hr s] at sums
    have others (j) (h : j ≠ o) : announce left right j (x' j) (absorb left right gate x x' o r j)
        (opened left right gate x r) t s = announce left right j (x j) (r j) (opened left right gate x r) t s := by
      rw [inputs j h, absorb_of_ne h]
    rw [opened_absorb]
    obtain rfl | ne := eq_or_ne j o
    · rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j),
        sum_congr rfl fun i hi => others i (ne_of_mem_erase hi)] at sums
      exact add_right_cancel sums
    · exact others j ne

theorem viewOf_eq {S : Finset (Fin k)} {o : Fin k} (outside : o ∉ S) (inputs : ∀ j ≠ o, x' j = x j) :
    (protocol left right out).viewOf (copies m (triple k)) S x' =
      (protocol left right out).viewOf (copies m (triple k)) S x := by
  have views (x) : (protocol left right out).viewOf (copies m (triple k)) S x =
      (copies m (triple k)).map fun r (j : S) => ⟨⟨x j, r j, ()⟩, history left right gate x r m⟩ := by
    simp only [Protocol.viewOf, run_eq, Law.map_map, Protocol.view]
    exact Law.map_congr_support _ fun r hr => funext fun j => by rw [received_eq wired hr]
  rw [views, views]
  conv_lhs => rw [← map_absorb (left := left) (right := right) (gate := gate) (x := x) (x' := x') o, Law.map_map]
  refine Law.map_congr_support _ fun r hr => funext fun j => ?_
  have ne : j.1 ≠ o := fun h => outside (h ▸ j.2)
  rw [history_absorb wired inputs hr, inputs j ne, absorb_of_ne ne]

theorem computesShares : (protocol left right out).ComputesShares (copies m (triple k)) (out.value gate) where
  correct x := by
    rw [run_eq, Law.pr_map, Law.pr_eq_one_iff]
    intro r hr
    simp only [Protocol.result, Protocol.view, received_eq wired hr]
    rw [← out.sum_share wired hr]
    exact sum_congr rfl fun j _ => out.share_congr (fun s _ => heard wired hr s.2) ..
  privacy _ _ := dependsOn_of_forall_compl fun o outside _ _ inputs => viewOf_eq wired (o := o) outside inputs

end Circuit

open Circuit in
theorem one_triple_per_and : OneTriplePerAnd := by
  intro k n m gate f pos gates ⟨own, uses, _, value⟩
  have : NeZero k := ⟨pos.ne'⟩
  choose l r left right product using gates
  choose a A earlierA valueA using left
  choose b B earlierB valueB using right
  have wired : Wired (fun t => ⟨a t, A t⟩) (fun t => ⟨b t, B t⟩) gate :=
    ⟨fun s x => by rw [product s, Pi.mul_apply, valueA, valueB]; rfl, earlierA, earlierB⟩
  rw [show f = Form.value ⟨own, uses⟩ gate from funext value]
  exact ⟨_, _, computesShares wired⟩

end CostOfPrivacy
