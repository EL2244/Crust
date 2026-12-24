import Vrf.Ring.Proof.Final
import Vrf.Ring.Proof.CalledComplete
import Vrf.Ring.Proof.FiguresCode
import Vrf.Ring.Proof.Maps
import Vrf.Ring.Quantum.Proof.Tables
import Vrf.Ring.Proof.HashedProper
import Vrf.Ring.Witness.SharedAscon
import Vrf.Ring.Witness.Hashed
import Vrf.Ring.Witness.Wrappers
/-! # The premises of the headline theorems hold together, with players that use each kind of call -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Vole Scheme

/-- What the players below are made of: a public oracle, a hash, a ring with a proof, a second message, and for each key but one a list that holds it. -/
structure Kit {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) where
  (w : W.Z) (z : S.Z) (u : S.Sub) (m : M) (list : V → List V) (off : V)
  (other : m ≠ u.m) (holds : ∀ v ≠ off, v ∈ list v)
namespace Kit
variable {W : Ideal.World} {K X M V α : Type} {S : Scheme W K X M V} (k : Kit S) (Y : Type)
/-- One call of each kind, and then one proof. -/
def owner : S.Owner Y Bool := .ask (.hash k.z) fun _ => .ask (.world k.w) fun _ => .ask (.out k.u.x k.u.v) fun _ =>
  .ask (.show k.u.v) fun _ => .ask .coin fun _ => .ret [k.u]
variable [Fintype K] [Nonempty K] (L : S.Listed)
/-- The same in the shared games. -/
def owns (_ : Unit) : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim) := .ask (.inl (.inr k.z)) fun _ => .ask (.inl (.inl k.w)) fun _ =>
  .ask (.inr (k.u.x, k.u.v)) fun _ => .ret [(k.list k.u.v, k.u.x, k.u.m, some (k.u.v, k.u.π))]
/-- One call of each oracle, and a request to member 0 of 1,024 on a list for its key. The proof is claimed for the second message. -/
def plays (f : (L.vrf Y).Claim → α) : ((L.vrf Y).system 1024 false).Player α := fun pk =>
  .ask (.inl (.inl (.inr k.z))) fun _ => .ask (.inl (.inl (.inl k.w))) fun _ => .ask (.inl (.inr (k.u.x, pk 0))) fun _ =>
  .ask (.inr (.act (.prove 0 (k.list (pk 0)) k.u.x k.u.m ()))) fun r => .ret (f (k.list (pk 0), k.u.x, k.m, (r.bind (·.1)).join))
def forgery : S.Forgery 1024 := .ring k.u.ring k.u.x k.u.m k.u.v k.u.π
def forger : S.Forger 1024 Y := L.toForger k.forgery (k.plays Y L id)
/-- The forger's proof, handed in beside that of the kit. -/
def crowd : S.Crowd 1024 Y := fun pk => show Prog _ _ _ from
  (fun | .ring g x m v π => [⟨g, x, m, v, π⟩, k.u] | _ => [k.u]) <$> k.forger Y L pk
variable [Fintype Y] [Nonempty Y]
/-- The budgets of these players in the shared games, in those of Theorem 1 and in those of the proof system. A root and a path take `a - 1` marked calls. -/
def Fit (o : W.Z → Bool) (a c : ℕ) (P : List V → Prop) : Prop :=
  (k.owner Y).Fits o 1 1 1 1 1 c ∧ L.Owns (k.owns Y L) o 1 1 1 1 ∧
  L.Plays (k.plays Y L fun c => c.2.2.2.isSome = true) o 1 1 1 1 ∧ L.Plays (k.plays Y L id) o 1 1 1 1 ∧
  L.Plays (k.plays Y L fun c => ((0 : Fin 1024), k.u.x, c)) o 1 1 1 1 ∧
  (let A := k.plays Y L fun c => ((0 : Fin 1024), c.1, c.2.1, c.2.2.1, ()); L.Plays A o 1 1 1 1 ∧ ∀ pk, Leaves (P ·.2.1) (A pk)) ∧
  (L.toValues (k.plays Y L fun c => c.2.2.2.isSome = true)).Fits o a 1 1 1 ∧ (k.forger Y L).Fits o a 1 1 1 2 ∧
  (k.crowd Y L).Fits o a 1 1 1 2 ∧ Nonempty (S.Forgery 1024) ∧
  (let B := S.zkR (L.toValues (k.plays Y L fun c => c.2.2.2.isSome = true)); S.ProperAsker B ∧ B.Fits 1 1) ∧
  let T := S.extR (.pure true) (k.owner Y); S.ProperTrier T ∧ T.Fits 1 0 1
omit [Fintype Y] [Nonempty Y] in
theorem plays_fits (o) (f : (L.vrf Y).Claim → α) : L.Plays (k.plays Y L f) o 1 1 1 1 :=
  ⟨fun _ => ⟨zero_le_one, fun _ => ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
   fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
   fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
   fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
theorem leaves_fmap {Q α β : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (h : ∀ a, P (f a)) (p : Prog Q R α) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
omit [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] in
theorem owner_fits (o) {c} (hc : (S.T.keys k.u.ring).length ≤ c) : (k.owner Y).Fits o 1 1 1 1 1 c := by
  refine ⟨⟨zero_le_one, fun _ => ⟨Bool.toNat_le _, fun _ => by simp [Prog.Calls]⟩⟩, ?_, ?_, ?_,
    fun _ _ _ _ _ => ⟨le_rfl, fun u h => by cases List.mem_singleton.1 h; exact hc⟩⟩ <;> simp [owner, Prog.Calls]
theorem fit {o : W.Z → Bool} {r t c : ℕ} {P : List V → Prop} (hr : ∀ g, (S.T.root g).prog.Calls o r)
    (ht : ∀ l v, (L.path l v).prog.Calls o t) (hc : (S.T.keys k.u.ring).length ≤ c) (hP : ∀ v, P (k.list v)) :
    k.Fit Y L o (1 + 1 * (r + t)) c P :=
  have p {α : Type} (f : (L.vrf Y).Claim → α) := k.plays_fits Y L o f
  have f := (p id).forger hr ht k.forgery
  have r := reductionsProper W K X M V Y Bool S
  ⟨k.owner_fits Y o hc, ⟨⟨zero_le_one, fun _ => ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => le_rfl⟩,
    p _, p _, p _, ⟨p _, fun _ _ _ _ _ => hP _⟩, (p _).values hr ht, f,
    ⟨fun pk => (f.world pk).map, fun pk => (f.hash pk).map, fun pk => (f.value pk).map, fun pk => (f.prove pk).map,
      fun _ => leaves_fmap _ (by rintro (_ | _) <;> simp) _⟩, ⟨k.forgery⟩, ⟨(r.2 _).1 _, zkR_fits ((p _).values hr ht)⟩, r.1 _ _,
    (anyKeyCounts W K X M V Y Bool S _ _ _ 0 0 0 0 1 1 1 1 1 c S.costs_blank (k.owner_fits Y _ hc)).1⟩
end Kit
/-- Such players exist, for outputs of 256 bits. -/
def Met {W : Ideal.World} {K X M V : Type} [Fintype K] [Nonempty K] {S : Scheme W K X M V} (L : S.Listed) (o : W.Z → Bool) (a c : ℕ)
    (P : List V → Prop) : Prop := ∃ k : Kit S, k.Fit (BitVec 256) L o a c P

open Code Fintype
def empty : In := ⟨[], by norm_num⟩
section
variable {W : Ideal.World} {K V : Type} [Fintype K] [Nonempty K] {S : Scheme W K In Bytes V} (L : S.Listed) {o : W.Z → Bool} {r t c : ℕ}
  {P : List V → Prop} (w : W.Z) (z : S.Z) (g : S.T.Ring) (v : V) (π : S.Pf) (hr : ∀ g, (S.T.root g).prog.Calls o r)
  (ht : ∀ l v, (L.path l v).prog.Calls o t) (hc : (S.T.keys g).length ≤ c)
include w z v π hr ht hc
theorem met_full (N : ℕ) (h : N ≠ 0) (hP : ∀ v, P (.replicate N v)) : Met L o (1 + 1 * (r + t)) c P :=
  ⟨⟨w, z, ⟨g, empty, [], v, π⟩, [0], .replicate N, v, nofun, fun _ _ => List.mem_replicate.2 ⟨h, rfl⟩⟩, Kit.fit _ _ _ hr ht hc hP⟩
end

theorem table_len {W V N} (g) : ((table W V N).keys g).length ≤ N := List.length_ofFn.le
/-- **The 4,428 B proof** on inputs and messages of bytes: in the model, with the code's hashes, and on the code's calls. -/
theorem code_met (W₀ : Ideal.World) (o) : setup.Small ∧ card (BitVec 256) = 2 ^ 256 ∧
    (let S := setup.scheme In Bytes W₀; S.Costs o 1 2 0 0 ∧ S.PathCost o 0 ∧ (∃ np nv, S.Γ.Lawful 4 np nv nv) ∧
      (∃ ε, S.Γ.Hides S.ν ε ∧ ε 1 1 < 1) ∧ (∃ ε, S.Γ.Extracts S.ν ε ∧ ε 1 1 1 < 1) ∧ S.Γ.Complete S.ν setup.stall ∧
      ∃ L : S.Listed, (∀ l v, (L.path l v).prog.Calls o 0) ∧ Met L o 1 1024 fun l => (L.ring l).isSome) ∧
    let R := setup.coded lanes In Bytes W₀
    (∃ L : R.Listed, L.ring = (table _ Block 1024).spelled ∧ (∀ l v, (L.path l v).prog.Calls o 0) ∧ Met L o 1 1024 (·.length = 1024)) ∧
    ∃ u : setup.Outputs lanes In Bytes, (setup.blocks lanes In Bytes u).Exact R.ν ∧ (∀ z, Countable (R.RZ z)) ∧
      (∀ s π, NoDraw (setup.tag lanes In Bytes W₀ s π) ∧ (setup.tag lanes In Bytes W₀ s π).Calls (fun _ => true) 90768) ∧
      (∀ s, NoDraw (R.inst s).prog ∧ (R.inst s).prog.Calls o 2) ∧ R.Γ.Complete R.ν setup.stall ∧
      ∃ L : (setup.called lanes In Bytes W₀ u).Listed, L.ring = (table _ Block 1024).spelled ∧
        (∀ l v, (L.path l v).prog.Calls o 0) ∧ Met L o 1 1024 (·.length = 1024) := by
  obtain ⟨⟨L, e, p⟩, -⟩ := coded_listed In Bytes W₀ setup lanes
  obtain ⟨u⟩ := outputs_exist setup lanes In Bytes
  let π : Proof (setup.whole In Bytes).ops := ⟨0#128, 0, 0, ([] : List (BitVec 128)), fun _ => default, (), 0, (), fun _ => (), 0, 0, ⟨0, by decide⟩⟩
  have c := setup.coded_costs lanes In Bytes W₀ o
  have h := asconHides setup In Bytes small
  have k := asconComplete setup In Bytes small.exact small.basis
  have n := codeStall.1 In Bytes
  have len := table_len (W := hashed W₀ (Option In) Block) (N := setup.N) (0 : Fin 1024 → Block)
  refine ⟨small, by convert Code.card_bits 256, ⟨⟨c.F, c.inst, c.wit, c.root⟩, fun _ _ _ => trivial, ⟨_, _, h.1⟩, ⟨_, h.2, ?_⟩,
    ⟨_, asconExtracts setup In Bytes small, ?_⟩, k.1, ⟨L.ring, L.keys, L.path, L.finds⟩, p o, ?_⟩, ⟨L, e, p o, ?_⟩,
    u, setup.blocks_exact _ _ _ u, setup.countable _ _ _, fun s π => ⟨setup.tag_plain .., (setup.tag_calls ..).mono (by rw [n.1])⟩,
    fun s => ⟨fun _ _ => trivial, c.inst s⟩, k.2 _, ⟨L.ring, L.keys, L.path, L.finds⟩, e, p o, ?_⟩
  · have := n.2.trans (one_div_pow_le_one_div_pow_of_le one_le_two (by omega : 1 ≤ 1000))
    simp only [n.1, if_pos (by norm_num : 1 ≤ 2 ^ 94)]; norm_num at this ⊢; linarith
  · simp only [n.1]; norm_num
  · exact met_full (S := setup.scheme In Bytes W₀) (r := 0) (t := 0) (c := 1024) _ (.inl none) (.one 0#256) (0 : Fin 1024 → Block) 0 π
      c.root (p o) len 1024 (by omega) fun _ => by show (L.ring _).isSome = true; rw [e]; exact spelled_some List.length_replicate
  · exact met_full (r := 0) (t := 0) (c := 1024) L (.inl none) (.inner (.inl 0)) (0 : Fin 1024 → Block) 0 π c.root (p o) len 1024
      (by omega) fun _ => List.length_replicate
  · exact met_full (S := setup.called lanes In Bytes W₀ u) (r := 0) (t := 0) (c := 1024) _ (.inl none) ⟨.inner (.inl 0), ⟨0, Nat.one_pos⟩⟩
      (0 : Fin 1024 → Block) 0 (π, 0) c.root (p o) len 1024 (by omega) fun _ => List.length_replicate





/-- A statement with other points than the true ones, and runs that reach the two goals of part 2. -/
theorem events_met : (∃ ω s, (setup.coded lanes In Bytes .none).Off ω s) ∧
    steers (V := Bool) 0 1 id (fun _ _ => {true}) [.coin true, .shown true] [⟨[true], true, true⟩] ∧
    hitsAll (V := Bool) (B := Bool) ![false, true] (fun _ => {true}) [] [⟨[true], false, true⟩, ⟨[true], true, true⟩] := by
  refine ⟨⟨(0, ()), (⟨fun _ => 0, empty, [], 0⟩, 1, 1), fun h => ?_⟩, ⟨[], true, [.shown true], rfl, rfl, by simp, by simp, by simp, by simp⟩,
    true, by simp⟩
  exact absurd (congrFun₂ (congrArg Prod.fst h) 0 0) (by decide : (1 : ZMod 2) ≠ 0)

/-- Points and answers exist at the code's parameters. -/
theorem members_met (W₀ : Ideal.World) : Nonempty (setup.digests lanes In Bytes).Pt ∧ (∀ y, Nonempty ((setup.digests lanes In Bytes).Ans y)) ∧
    ∃ u, Nonempty (setup.blocks lanes In Bytes u).Call ∧ ∀ y, Nonempty ((setup.blocks lanes In Bytes u).Ans y) := by
  obtain ⟨u⟩ := outputs_exist setup lanes In Bytes
  exact ⟨⟨.inner (.inl 0)⟩, fun y => ⟨((setup.coded lanes In Bytes W₀).ν y).support_nonempty.some⟩, u, ⟨⟨.inner (.inl 0), ⟨0, Nat.one_pos⟩⟩⟩, fun _ => inferInstance⟩

/-- **The function's games** at the page's sizes: attackers that hash a label, present a pair or ask for a value, and guess the zero key. -/
theorem functions_met (W₀ : Ideal.World) :
    card Block = 2 ^ 320 ∧ card KeyBits = 2 ^ 160 ∧ Function.Injective inMap ∧ Nat.card outMap.ker = 2 ^ 32 ∧
      (let B : ComAdv (ideal W₀ In Block) KeyBits In Block := .ask (.inl (hashCall empty)) fun h : Block => .ask (.inl (permCall h))
          fun y : Block => .ask (.inr (empty, y)) fun _ => .ret [((empty, y), 0)];
        B.Calls countedOr 3 ∧ Leaves (·.length ≤ 1) B) ∧
      let D : PrfAdv (ideal W₀ In Block) 1024 In Block := .ask (.inr (0, empty)) fun v : Block => .ask (.inl (hashCall empty))
        fun h : Block => .ask (.inl (permCall h)) fun y : Block => .ret (v = y)
      D.Calls countedOr 3 :=
  have ⟨k, b, i, o, _⟩ := mapsFit
  have two : 1 ≤ 2 := one_le_two; have three : 1 ≤ 3 := by omega
  ⟨b, k, i, o, ⟨⟨three, fun _ => ⟨two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => le_rfl⟩,
    three, fun _ => ⟨two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩


/-- **Correctness** for the 4,428 B proof: an attacker names the ring of all 1,024 members, asks one for a proof and ends with a request to another. -/
theorem request_met (W₀ : Ideal.World) (o) : let S := setup.scheme In Bytes W₀
    (∃ np nv, S.Γ.Lawful 4 np nv nv) ∧ S.Costs o 1 2 0 0 ∧ S.PathCost o 0 ∧ S.Γ.Complete S.ν setup.stall ∧ (∀ k a, NoDraw (S.F k a).prog) ∧
    let A : S.Attacker 1024 (S.Request 1024) := fun pk => .ask (.world (.inl none)) fun _ => .ask (.hash (.one 0#256)) fun _ =>
      .ask (.value 0 empty) fun _ => .ask (.prove 0 pk (0 : Fin 1024) empty []) fun _ => .ret (1, pk, (1 : Fin 1024), empty, [0])
    A.Fits o 1 1 1 1 :=
  have ⟨_, _, ⟨c, p, l, _, _, k, _⟩, _⟩ := code_met W₀ o
  ⟨l, c, p, k, fun _ _ _ => trivial,
    fun _ => ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
    fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
end Vrf.Ring.Witness
