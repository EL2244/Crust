import CostOfPrivacy.Statements
import CostOfPrivacy.Protocols.Masks

/-!
# Calls to OT can be run on random OTs

This is Beaver's reduction, which the paper cites after Definition 6.8. Each round becomes two, and a call uses up the
next random OT, which gives each party a pair `(a, c)`. First each party announces its secret plus its `a`: the
receiver's secret is its choice, and the sender's is the XOR of its two bits. Then the sender announces a correction,
from which the receiver works out the chosen bit.
-/

noncomputable section

namespace CostOfPrivacy.RandomOTs

open Masks

variable {m n : ℕ} {M : Type} (π : HybridProtocol n M)

/-! ## The protocol -/

/-- The number of calls so far, which both parties can tell from the messages. -/
def used : List (Fin 2 → M) → ℕ
  | [] => 0
  | _ :: earlier => used earlier + if π.sender earlier = none then 0 else 1

/-- A party's half of the next unused random OT. -/
def next (dealt : Fin m → Bit × Bit) (messages : List (Fin 2 → M)) : Bit × Bit :=
  if h : used π messages < m then dealt ⟨_, h⟩ else (0, 0)

def secret (j : Fin 2) (v : HybridView n π.Coins M) : Bit :=
  if π.sender v.messages = some j then π.offer j v 0 + π.offer j v 1 else π.choice j v

/-- The first message: the original one and, if there is a call, the masked secret. -/
def opening (j : Fin 2) (dealt : Fin m → Bit × Bit) (v : HybridView n π.Coins M) : M × Bit :=
  (π.send j v, if π.sender v.messages = none then 0 else secret π j v + (next π dealt v.messages).1)

/-- The second message: the sender's correction, once it has seen the receiver's masked choice `w`. -/
def reply (j : Fin 2) (dealt : Fin m → Bit × Bit) (v : HybridView n π.Coins M) (w : Bit) : M × Bit :=
  (π.send j v, if π.sender v.messages = some j then
    π.offer j v 0 + (next π dealt v.messages).2 + (next π dealt v.messages).1 * w else 0)

/-- A party works out the view that it would have had with an ideal OT. -/
def idealView (j : Fin 2) (s : Start n (Fin m → Bit × Bit) π.Coins) : List (Fin 2 → M × Bit) → HybridView n π.Coins M
  | replies :: openings :: earlier =>
    let v := idealView j s earlier
    let bit := (replies (j + 1)).2 + (openings (j + 1)).2 * π.choice j v + (next π s.dealt v.messages).2
    ⟨s.input, s.coins, (fun i => (openings i).1) :: v.messages,
      (if π.sender v.messages = some (j + 1) then [bit] else []) ++ v.transferred⟩
  | _ => ⟨s.input, s.coins, [], []⟩

abbrev protocol (m : ℕ) : Protocol 2 n (Fin m → Bit × Bit) (M × Bit) where
  Coins := π.Coins
  coins := π.coins
  rounds := 2 * π.rounds
  send j _ v :=
    if v.received.length % 2 = 0 then opening π j v.start.dealt (idealView π j v.start v.received)
    else reply π j v.start.dealt (idealView π j v.start v.received.tail)
      (v.received.head?.elim 0 fun openings => (openings (j + 1)).2)
  output j v := π.output j (idealView π j v.start v.received)

/-! ## Executions with an ideal OT -/

variable {π} {x x' : Inputs 2 n} {c c' : Fin 2 → π.Coins} {r : Fin 2 → Fin m → Bit × Bit} {j : Fin 2} {t : ℕ}

private theorem other_other : ∀ j : Fin 2, j + 1 + 1 = j := by decide
private theorem other_ne : ∀ j : Fin 2, j + 1 ≠ j := by decide
private theorem eq_or_other : ∀ i j : Fin 2, i = j ∨ i = j + 1 := by decide

/-- The chosen bit is an affine function of the choice. -/
private theorem chosen (offer : Bit → Bit) (b : Bit) : offer b = offer 0 + b * (offer 0 + offer 1) := by
  obtain rfl | rfl := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b
  · ring
  · exact (by decide : ∀ u v : Bit, v = u + 1 * (u + v)) _ _

theorem messages_eq (t : ℕ) (i j : Fin 2) : (π.view x c t i).messages = (π.view x c t j).messages := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [HybridProtocol.view, ih]

theorem input_view : (π.view x c t j).input = x j := by cases t <;> rfl

theorem coins_view : (π.view x c t j).coins = c j := by cases t <;> rfl

theorem used_eq (t : ℕ) (j : Fin 2) :
    used π (π.view x c t j).messages = (π.view x c t 0).transferred.length + (π.view x c t 1).transferred.length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [HybridProtocol.view, used, ih, messages_eq t 0 j, messages_eq t 1 j]
    obtain h | h | h := (by decide : ∀ s : Option (Fin 2), s = none ∨ s = some 0 ∨ s = some 1)
      (π.sender (π.view x c t j).messages) <;> simp [h] <;> omega

/-- A view determines the view one round earlier. -/
theorem view_eq_of_succ (h : π.view x' c' (t + 1) j = π.view x c (t + 1) j) : π.view x' c' t j = π.view x c t j := by
  simp only [HybridProtocol.view, HybridView.mk.injEq, List.cons.injEq] at h
  obtain ⟨input, coins, ⟨-, messages⟩, transferred⟩ := h
  refine HybridView.ext (by rw [input_view, input_view, input]) (by rw [coins_view, coins_view, coins]) messages ?_
  exact (List.append_inj transferred (by rw [messages]; split_ifs <;> rfl)).2

/-! ## Correctness -/

variable (π x c r) in
/-- The messages of the first `2 t` rounds, if the parties have worked out their ideal views correctly. -/
def history : ℕ → List (Fin 2 → M × Bit)
  | 0 => []
  | t + 1 =>
    let openings i := opening π i (r i) (π.view x c t i)
    (fun i => reply π i (r i) (π.view x c t i) (openings (i + 1)).2) :: openings :: history t

theorem length_history : (history π x c r t).length = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [history, List.length_cons, ih]; omega

theorem randomOT_equation {s : Fin 2 → Bit × Bit} (h : s ∈ randomOT.support) (j : Fin 2) :
    (s j).2 + (s (j + 1)).2 = (s j).1 * (s (j + 1)).1 := by
  rw [randomOT, Law.mem_support_cond (pr_unif_pos ⟨fun _ => (0, 0), by simp⟩)] at h
  obtain rfl | rfl := eq_or_other j 0
  · exact h.2
  · rw [add_comm, mul_comm]; exact h.2

theorem next_equation (hr : r ∈ (copies m randomOT).support) (j : Fin 2) (l : List (Fin 2 → M)) :
    (next π (r j) l).2 + (next π (r (j + 1)) l).2 = (next π (r j) l).1 * (next π (r (j + 1)) l).1 := by
  unfold next
  split_ifs with h
  · exact randomOT_equation (sample_mem_support hr ⟨_, h⟩) j
  · rfl

/-- The receiver gets the bit that it chose. -/
theorem idealView_history (hr : r ∈ (copies m randomOT).support) (t : ℕ) (j : Fin 2) :
    idealView π j ⟨x j, r j, c j⟩ (history π x c r t) = π.view x c t j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [history, idealView, ih, HybridProtocol.view]
    refine HybridView.ext rfl rfl rfl (congrArg (· ++ _) (ite_congr rfl (fun call => ?_) fun _ => rfl))
    simp only [reply, opening, secret, other_other, messages_eq t (j + 1) j, call, Option.some.injEq, other_ne,
      reduceCtorEq, ite_true, ite_false]
    rw [chosen (π.offer _ _) (π.choice _ _)]
    exact congrArg ([·]) <| (by decide : ∀ u s b a c a' c' : Bit, c + c' = a * a' →
      u + c' + a' * (b + a) + (s + a') * b + c = u + b * s) _ _ _ _ _ _ _ (next_equation hr j _)

theorem received_eq (hr : r ∈ (copies m randomOT).support) (t : ℕ) (j : Fin 2) :
    (protocol π m).received (fun j => ⟨x j, r j, c j⟩) (2 * t) j = history π x c r t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have odd : ¬(2 * t + 1) % 2 = 0 := by omega
    simp only [Nat.mul_succ, Protocol.received, ih, history, List.length_cons, length_history, Nat.mul_mod_right, odd,
      ite_true, ite_false, List.tail_cons, List.head?_cons, Option.elim_some, idealView_history hr]

/-! ## Privacy -/

/-- Add `δ` to the other party's `a`, and adjust its `c` so that the equation still holds. -/
def shift (j : Fin 2) (δ : Bit) (s : Fin 2 → Bit × Bit) (i : Fin 2) : Bit × Bit :=
  if i = j then s i else ((s i).1 + δ, (s i).2 + δ * (s j).1)

theorem map_shift (j : Fin 2) (δ : Bit) : randomOT.map (shift j δ) = randomOT := by
  refine map_cond_unif (fun s => funext fun i => ?_) fun s => ?_
  · by_cases h : i = j <;> simp [shift, h, CharTwo.add_cancel_right]
  · obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j <;>
    · simp only [shift]
      generalize s 0 = u, s 1 = v
      revert δ u v; decide

/-- In one round, shifting the other party's mask by the change in its secret keeps all the messages as they were. -/
theorem round_shift (same : π.view x' c' (t + 1) j = π.view x c (t + 1) j) {δ : ℕ → Bit}
    (hδ : π.sender (π.view x c t j).messages ≠ none → used π (π.view x c t j).messages < m ∧
      δ (used π (π.view x c t j).messages) =
        secret π (j + 1) (π.view x c t (j + 1)) + secret π (j + 1) (π.view x' c' t (j + 1)))
    (earlier : history π x' c' (onEach (fun q => shift j (δ q)) r) t = history π x c r t) :
    history π x' c' (onEach (fun q => shift j (δ q)) r) (t + 1) = history π x c r (t + 1) := by
  have own := view_eq_of_succ same
  generalize hr' : onEach (fun q : Fin m => shift j (δ q)) r = r' at earlier ⊢
  have own_dealt : r' j = r j := hr' ▸ funext fun q => ite_eq_left rfl
  have other_dealt (l) (h : used π l < m) : next π (r' (j + 1)) l =
      ((next π (r (j + 1)) l).1 + δ (used π l), (next π (r (j + 1)) l).2 + δ (used π l) * (next π (r j) l).1) := by
    simp only [← hr', next, dite_eq_left h, onEach, shift, other_ne, ite_false]
  have seen : (π.view x c t (j + 1)).messages = (π.view x c t j).messages := messages_eq ..
  have seen' : (π.view x' c' t (j + 1)).messages = (π.view x c t j).messages := own ▸ messages_eq ..
  simp only [HybridProtocol.view, HybridView.mk.injEq, List.cons.injEq, own, List.append_cancel_right_eq] at same
  obtain ⟨-, -, ⟨sent, -⟩, got⟩ := same
  have openings (i) : opening π i (r' i) (π.view x' c' t i) = opening π i (r i) (π.view x c t i) := by
    obtain rfl | rfl := eq_or_other i j
    · rw [own, own_dealt]
    simp only [opening, seen, seen']
    refine Prod.ext (congrFun sent _) (ite_congr rfl (fun _ => rfl) fun call => ?_)
    rw [other_dealt _ (hδ call).1, (hδ call).2]
    exact (by decide : ∀ s s' a : Bit, s' + (a + (s + s')) = s + a) _ _ _
  simp only [history, openings, earlier]
  refine congrArg (· :: _) (funext fun i => ?_)
  obtain rfl | rfl := eq_or_other i j
  · rw [own, own_dealt]
  simp only [reply, seen, seen']
  refine Prod.ext (congrFun sent _) (ite_congr rfl (fun call => ?_) fun _ => rfl)
  obtain ⟨unused, change⟩ := hδ (by simp [call])
  rw [ite_eq_left call, ite_eq_left call, List.singleton_inj, chosen (π.offer _ _), chosen (π.offer _ (π.view x c t _))] at got
  simp only [other_dealt _ unused, change, opening, secret, other_other, seen, seen', call, Option.some.injEq,
    other_ne, reduceCtorEq, ite_true, ite_false]
  exact (by decide : ∀ u u' s s' b a a' c' : Bit, u' + b * s' = u + b * s →
    u' + (c' + (s + s') * a) + (a' + (s + s')) * (b + a) = u + c' + a' * (b + a)) _ _ _ _ _ _ _ _ got

/-- Each call has a random OT to itself, so one list of shifts serves for all the rounds. -/
theorem exists_shift (same : π.view x' c' t j = π.view x c t j) (enough : used π (π.view x c t j).messages ≤ m) :
    ∃ δ₀ : ℕ → Bit, ∀ δ : ℕ → Bit, (∀ q < used π (π.view x c t j).messages, δ q = δ₀ q) →
      ∀ r : Fin 2 → Fin m → Bit × Bit, history π x' c' (onEach (fun q => shift j (δ q)) r) t = history π x c r t := by
  induction t with
  | zero => exact ⟨0, fun _ _ _ => rfl⟩
  | succ t ih =>
    have count : used π (π.view x c (t + 1) j).messages =
        used π (π.view x c t j).messages + if π.sender (π.view x c t j).messages = none then 0 else 1 := rfl
    obtain ⟨δ₀, earlier⟩ := ih (view_eq_of_succ same) (by omega)
    refine ⟨Function.update δ₀ (used π (π.view x c t j).messages)
      (secret π (j + 1) (π.view x c t (j + 1)) + secret π (j + 1) (π.view x' c' t (j + 1))), fun δ hδ r => ?_⟩
    refine round_shift same (fun call => ?_) (earlier δ (fun q hq => ?_) r)
    · rw [ite_eq_right call] at count
      exact ⟨by omega, by rw [hδ _ (by omega), Function.update_self]⟩
    · rw [hδ q (by omega), Function.update_of_ne hq.ne]

variable (π x c) in
/-- The distribution of a party's real view, when the inputs and the private randomness are fixed. -/
def realView (m : ℕ) (j : Fin 2) : Law (View 2 n (Fin m → Bit × Bit) π.Coins (M × Bit)) :=
  (copies m randomOT).map fun r => ⟨⟨x j, r j, c j⟩, history π x c r π.rounds⟩

theorem map_view : ((protocol π m).run (copies m randomOT) x).map ((protocol π m).view · j) =
    (Law.pi π.coins).bind fun c => realView π x c m j :=
  (Law.bind_comm (copies m randomOT) (Law.pi π.coins) fun r c =>
    Law.pure ((protocol π m).view (fun j => ⟨x j, r j, c j⟩) j)).trans <|
      Law.bind_congr _ fun _ => Law.map_congr_support _ fun _ hr => View.ext rfl (received_eq hr _ j)

/-- **The real view tells a party no more than the ideal one**: its distribution is determined by the ideal view. -/
theorem realView_eq (same : π.view x' c' π.rounds j = π.view x c π.rounds j)
    (enough : used π (π.view x c π.rounds j).messages ≤ m) : realView π x' c' m j = realView π x c m j := by
  obtain ⟨δ, hδ⟩ := exists_shift same enough
  rw [realView, ← map_onEach fun q : Fin m => map_shift j (δ q), Law.map_map]
  refine Law.map_congr _ fun r => View.ext (Start.ext ?_ (funext fun _ => ite_eq_left rfl) ?_) (hδ δ (fun _ _ => rfl) r)
  · simpa only [input_view] using congrArg HybridView.input same
  · simpa only [coins_view] using congrArg HybridView.coins same

/-- The outputs are those of an execution with an ideal OT. -/
theorem pr_result_eq_one {E : (Fin 2 → Bit) → Prop} (h : (π.views x).pr (fun v => E fun j => π.output j (v j)) = 1) :
    ((protocol π m).run (copies m randomOT) x).pr (fun e => E ((protocol π m).result e)) = 1 := by
  simp only [Law.pr_eq_one_iff, Protocol.run_eq, Law.mem_support_bind, Law.mem_support_map]
  rintro _ ⟨r, hr, c, hc, rfl⟩
  rw [show (protocol π m).result (fun j => ⟨x j, r j, c j⟩) = fun j => π.output j (π.view x c π.rounds j) from
    funext fun j => by simp only [Protocol.result, Protocol.view, received_eq hr, idealView_history hr]]
  exact Law.pr_eq_one_iff.1 h _ (Law.mem_support_map.2 ⟨c, hc, rfl⟩)

/-- Inputs that a party cannot tell apart with an ideal OT look the same to it with random OTs. -/
theorem viewOf_eq (calls : ∀ x, ∀ v ∈ (π.views x).support, (v 0).transferred.length + (v 1).transferred.length ≤ m)
    (hidden : (π.views x).map (· j) = (π.views x').map (· j)) :
    (protocol π m).viewOf (copies m randomOT) {j} x = (protocol π m).viewOf (copies m randomOT) {j} x' := by
  -- The simulator picks any execution with the given ideal view, and runs it on fresh random OTs.
  have : Nonempty (Fin 2 → π.Coins) := (Law.pi π.coins).nonempty
  let ideal (w : Inputs 2 n × (Fin 2 → π.Coins)) := π.view w.1 w.2 π.rounds j
  let simulator (v) := realView π (Function.invFun ideal v).1 (Function.invFun ideal v).2 m j
  have simulates (x) : ((protocol π m).run (copies m randomOT) x).map ((protocol π m).view · j) =
      ((π.views x).map (· j)).bind simulator :=
    map_view.trans <| Law.bind_congr_support (g := fun c => simulator (ideal (x, c))) _ fun c hc => Eq.symm <|
      realView_eq (Function.invFun_eq (f := ideal) ⟨(x, c), rfl⟩) <|
        (used_eq _ j).trans_le (calls x _ (Law.mem_support_map.2 ⟨c, hc, rfl⟩))
  have same := simulates x
  rw [hidden, ← simulates x'] at same
  exact map_eq_of_determined same _ fun e e' eq => funext fun i => by rwa [Finset.mem_singleton.1 i.2]

variable {f : Fn 2 n}

theorem computesPrivately (h : π.ComputesPrivately m f) : (protocol π m).ComputesPrivately (copies m randomOT) f where
  correct x j := pr_result_eq_one (E := (· j = f x)) (h.correct x j)
  privacy j x x' inputs outputs := viewOf_eq h.calls (h.privacy j x x' (inputs j (Finset.mem_singleton_self j)) outputs)

theorem computesFor (h : π.ComputesFor m j f) : (protocol π m).ComputesFor j (copies m randomOT) f where
  correct x := pr_result_eq_one (E := (· j = f x)) (h.correct x)
  privacy x x' inputs outputs := viewOf_eq h.calls (h.privacy x x' (inputs j (Finset.mem_singleton_self j)) outputs)
  privacy_other i ne x x' inputs := viewOf_eq h.calls (h.privacy_other i ne x x' (inputs i (by simp)))

theorem computesShares (h : π.ComputesShares m f) : (protocol π m).ComputesShares (copies m randomOT) f where
  correct x := pr_result_eq_one (E := (∑ j, · j = f x)) (h.correct x)
  privacy S few x x' inputs := by
    obtain rfl | ⟨j, rfl⟩ := (by decide : ∀ S : Finset (Fin 2), S.card < 2 → S = ∅ ∨ ∃ j, S = {j}) S few
    · exact Protocol.viewOf_empty ..
    · exact viewOf_eq h.calls (h.privacy j x x' (inputs j (by simp)))

end RandomOTs

theorem random_ots_implement_calls : RandomOTsImplementCalls :=
  fun _ _ _ ⟨_, _, h⟩ => ⟨_, _, RandomOTs.computesPrivately h⟩

/-- The conversion keeps each of the three forms of output. -/
theorem HybridComputable.twoPartyComputable {m n : ℕ} {f : Fn 2 n} :
    HybridComputable m f → TwoPartyComputable (copies m randomOT) f :=
  fun ⟨_, _, h⟩ => ⟨_, _, h.imp RandomOTs.computesPrivately
    (.imp (.imp fun _ => RandomOTs.computesFor) RandomOTs.computesShares)⟩

end CostOfPrivacy
