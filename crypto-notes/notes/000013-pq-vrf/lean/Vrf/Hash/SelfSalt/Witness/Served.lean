import Vrf.Hash.SelfSalt.Witness.Uses
import Vrf.Hash.SelfSalt.Proof.Secret
import Vrf.Hash.Secrecy.Witness.Controls
/-! # What an act of the game on secrecy opens and gives -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core Vrf.Hash.Bias
variable {X Msg : Type} {w : ℕ} [Fact (w ≤ 32)] (e : Point w Msg ↪ X)
/-- An entry is open just if its owner acted at its slot or a later one. -/
def Opens : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) n N l (c : Fin n × Fin N × Msg),
  System.Opened (S := system e n N) l c ↔ ∃ t, ((c.1, t), true) ∈ l ∧ (c.2.1 : ℕ) ≤ t
/-- The proof for slot t + 1 to a follower who has seen no slot. -/
def reach : ℕ → Str w × Str w → Move (Str w) | 0, a => .next a.2 | k + 1, a => .jump k a.1 a.2
/-- The answer to the act (i, t) is a proof that the follower accepts, and its value gives the output at slot t + 1. So the output
is predicted by one call if the act does not count as opening that slot. -/
def Gives : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) n N (i : Fin n) (t : Fin N) (m : Msg),
  let S := system e n N
  S.chance (rom X) (fun (a : Str w × Str w) s => do
      let h ← check (oracle e) (s.1 i) [reach t a]
      let y ← output (oracle e) (s.1 i) (t + 1) a.2 m; let y' ← S.output s.1 (i, t, m) s.2.1
      pure ((∃ l ∈ h, l.length = t + 1 ∧ l[t.1]? = some a.2) ∧ y' = some y))
    (fun _ => .ask (.inr (.act (i, t.castSucc))) .ret) = 1 ∧
  Secrecy.Witness.Loses { S with opens := fun l c => ∃ t, ((c.1, t), true) ∈ l ∧ (c.2.1 : ℕ) < t } 1

theorem opens : Opens := fun _ _ _ _ _ _ _ l _ =>
  ⟨fun ⟨_, s, t, a, b⟩ => ⟨t, s.subset a, b⟩, fun h => ⟨l, List.suffix_refl l, h⟩⟩
theorem gives : Gives := fun w _ X Msg e n N i t m => by
  have start {g y} (hy : y ∈ (fixed g (system e n N).start).support) : ∃ s, y.1 i = (made e g N s).1 ∧ y.2 i = made e g N s := by
    simp only [Bias.fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have := mem_each hk i
    rw [fixed_keygen, PMF.mem_support_map_iff] at this
    obtain ⟨s, -, hs⟩ := this
    exact ⟨s, congrArg Prod.fst hs.symm, hs.symm⟩
  have b {g : X → Node} {α β} (p : Code X α) (f : α → Code X β) : fixed g (p.bind f) = _ := fixed_bind g p f
  have c {g : X → Node} (x) : fixed g (call x : Code X Node) = .pure (g x) := rfl
  have r {g : X → Node} {α} (a : α) : fixed g (.ret a : Code X α) = .pure a := rfl
  refine ⟨sure fun g a ha => ?_, Secrecy.Witness.loses_of Secrecy.Witness.card_node
    (fun k => .ask (.inr (.act (i, t.castSucc))) fun a => .ask (.inl (e (.output (k i) (ix (t + 1)) a.2 m))) fun y => .ret [((i, t, m), y)])
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => Secrecy.Witness.from_start fun y hy => ?_⟩
  · refine of_eq_true ((PMF.mem_support_pure_iff ..).1 ((Secrecy.Witness.from_start (g := g) fun y hy => ?_) ▸ ha))
    obtain ⟨s, a, a'⟩ := start hy
    obtain ⟨l, v⟩ := correct w Msg (g ∘ e) N s.1 s.2.1 s.2.2 [t]
    replace v : checkAt e g (made e g N s).1 (proofs ((made e g N s).2.getD · 0) 0 [t]) =
        some (((made e g N s).2.drop 2).take (t + 1)) := by
      rw [add_comm]; exact v (by simp; omega)
    replace l : (made e g N s).2.length = N + 3 := l
    have p : proofs ((made e g N s).2.getD · 0) 0 [t] = [reach t ((made e g N s).2.getD (t + 1) 0, (made e g N s).2.getD (t + 2) 0)] := by
      rcases t with ⟨_ | t, _⟩ <;> simp [proofs, reach]
    simp only [Prog.serve, System.host, output, oracle, b, c, r, fixed_seq, Bias.fixed_map, fixed_pure, fixed_check, PMF.pure_map,
      PMF.pure_bind, a, a', Fin.val_castSucc, ← p, v]
    refine congrArg PMF.pure (eq_true ⟨⟨_, rfl, by simp; omega, ?_⟩, trivial⟩)
    simp [add_comm 2, List.getElem?_eq_getElem (show t.1 + 2 < (made e g N s).2.length by omega)]
  · obtain ⟨s, a, a'⟩ := start hy
    simp only [Prog.serve, System.host, System.predicts, anyOf, List.take, List.foldr, output, oracle, b, c, r, fixed_seq, Bias.fixed_map,
      fixed_pure, PMF.pure_map, PMF.pure_bind, a, a', Fin.val_castSucc]
    exact Secrecy.Witness.win ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, trivial⟩
end Vrf.Hash.SelfSalt
