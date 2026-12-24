import CostOfPrivacy.Protocols.OneTimeTable
import CostOfPrivacy.Sampling.Paste

/-!
# Every function has a private three-party protocol

As in the proof of Corollary 9.6(b), Alice draws the common randomness of a perfect PSM protocol and sends it to Bob,
and then both send their messages to Carol. Every message has a fixed length, so the messages are prefix-free.
-/

noncomputable section

namespace CostOfPrivacy

namespace FromPSM

open Function

section Writing

variable {α : Type} [Finite α]

open Classical in
/-- An element of a finite set, as a string of fixed length. -/
def write (a : α) : List Bit := (Fintype.ofFinite α).elems.toList.map fun b => if b = a then 1 else 0

@[simp] theorem length_write (a : α) : (write a).length = (Fintype.ofFinite α).elems.card := by simp [write]

theorem write_injective : Injective (write (α := α)) := fun a b h => by
  by_contra ne
  simpa [ne] using List.map_inj_left.1 h a (Finset.mem_toList.2 ((Fintype.ofFinite α).complete a))

def parse [Nonempty α] : List Bit → α := invFun write

@[simp] theorem parse_write [Nonempty α] (a : α) : parse (write a) = a := leftInverse_invFun write_injective a

end Writing

variable {n : ℕ} (π : PSM 2 n) [Finite π.Rand]

local instance : Nonempty π.Rand := π.rand.nonempty

local instance (i : Fin 2) : Nonempty (π.Msg i) := π.rand.nonempty.map (π.enc i 0)

/-- What Carol receives in the second round, from Alice, from Bob and from herself. -/
def toCarol (m : ∀ i, π.Msg i) : Fin 3 → List Bit := ![write (m 0), write (m 1), []]

/-- Only Alice uses randomness. -/
abbrev protocol : Protocol 3 n Unit (List Bit) where
  Coins := π.Rand
  coins := update (fun _ => Law.pure Classical.ofNonempty) 0 π.rand
  rounds := 2
  send i j v := match v.received with
    | [] => if i = 0 ∧ j = 1 then write v.start.coins else []
    | got :: _ =>
      let r := if i = 0 then v.start.coins else parse (got 0)
      if j = 2 then toCarol π (fun i => π.enc i v.start.input r) i else []
  output _ v := match v.received with
    | [] => 0
    | got :: _ => π.dec fun i => parse (got i.castSucc)

/-- The execution in which Alice draws `r`. -/
def execution (x : Inputs 2 n) (r : π.Rand) : (protocol π).Execution :=
  fun j => ⟨![x 0, x 1, 0] j, (), update (fun _ : Fin 3 => (Classical.ofNonempty : π.Rand)) 0 r j⟩

theorem plainRun_eq (x : Inputs 2 n) : (protocol π).plainRun x = π.rand.map (execution π x) := by
  rw [Protocol.plainRun, Protocol.run_eq, Law.pure_bind]
  dsimp only
  rw [Law.pi_update, Law.pi_pure]
  rfl

variable (x : Inputs 2 n) (r : π.Rand)

theorem view_alice : (protocol π).view (execution π x r) 0 = ⟨⟨x 0, (), r⟩, [fun _ => [], fun _ => []]⟩ := by
  simp [Protocol.view, Protocol.received, execution]

theorem view_bob : (protocol π).view (execution π x r) 1 =
    ⟨⟨x 1, (), Classical.ofNonempty⟩, [fun _ => [], fun i => if i = 0 then write r else []]⟩ := by
  simp +contextual [Protocol.view, Protocol.received, execution]

theorem view_carol : (protocol π).view (execution π x r) 2 =
    ⟨⟨0, (), Classical.ofNonempty⟩, [toCarol π fun i => π.enc i (x i) r, fun _ => []]⟩ := by
  refine View.ext rfl (List.cons_eq_cons.2 ⟨funext fun i => ?_, by simp [Protocol.received]⟩)
  fin_cases i <;> simp [Protocol.received, execution, toCarol]

theorem computesForCarol {f : Fn 2 n} (correct : ∀ x r, π.dec (fun i => π.enc i (x i) r) = f x)
    (privacy : ∀ x x', f x = f x' → π.messages x = π.messages x') : (protocol π).ComputesForCarol f where
  correct x := by
    rw [plainRun_eq, Law.pr_map]
    refine Law.pr_eq_one _ fun r => ?_
    rw [Protocol.result, view_carol, ← correct x r]
    exact congrArg π.dec (funext (Fin.forall_fin_two.2 ⟨parse_write _, parse_write _⟩))
  alice x x' h := by simp only [plainRun_eq, Law.map_map, view_alice, h]
  bob x x' h := by simp only [plainRun_eq, Law.map_map, view_bob, h]
  carol x x' h := by
    simp only [plainRun_eq, Law.map_map, view_carol]
    exact congrArg (Law.map · fun m => View.mk ⟨0, (), Classical.ofNonempty⟩ [toCarol π m, fun _ => []])
      (privacy x x' h)

theorem length_message (e e' : (protocol π).Execution) (t : ℕ) (i j : Fin 3) :
    ((protocol π).message e t i j).length = ((protocol π).message e' t i j).length := by
  have fixed (m m') : (toCarol π m i).length = (toCarol π m' i).length := by fin_cases i <;> simp [toCarol]
  cases t
  · simp [Protocol.message, Protocol.received, apply_ite List.length]
  · simp only [Protocol.message, Protocol.received, apply_ite List.length]
    exact if_congr .rfl (fixed _ _) rfl

theorem hasPrefixFreeMessages : (protocol π).HasPrefixFreeMessages := by
  refine fun i j _ => ⟨fun earlier => Set.range ((protocol π).message · earlier.length i j), ?_, fun _ e _ t _ => ?_⟩
  · rintro _ _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ differ h
    exact differ (h.eq_of_length (length_message π e e' _ i j))
  · exact ⟨e, by rw [Protocol.traffic, List.length_map, List.length_range]⟩

end FromPSM

theorem three_parties_suffice : ThreePartiesSuffice := by
  intro n f
  have : Finite (OneTimeTable.protocol f 0).Rand := inferInstanceAs (Finite (OneTimeTable.Pad 2 n))
  exact ⟨FromPSM.protocol (OneTimeTable.protocol f 0),
    FromPSM.computesForCarol _ (OneTimeTable.correct f 0) fun _ _ => OneTimeTable.messages_eq f 0,
    FromPSM.hasPrefixFreeMessages _⟩

end CostOfPrivacy
