import UnconditionalEncryption.Size.Execution

/-!
# The protocol with the parameters (11.2) is small

All its dimensions are powers of two that divide `N`, apart from the length of a solution, which is logarithmic.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity
set_option synthInstance.maxSize 2048

variable {α : Type} {e : α → Tree} {h : α → ℕ}

theorem Protocol.Computed.of_isStandard {P : α → Protocol} (std : ∀ a, (P a).IsStandard (h a)) (h_ptime : PTime e h)
    (cells : PBound e fun a => (P a).N)
    (systems : PTime e fun a => (((P a).outer.pos, (P a).outer.vec), (P a).inner.pos, (P a).inner.vec)) :
    Protocol.Computed e P := by
  have le_N (a) {i : ℕ} (le : i ≤ 15 * h a + 69) : 2 ^ i ≤ (P a).N :=
    (Nat.pow_le_pow_right two_pos le).trans (std a).N_eq.ge
  have power {i : α → ℕ} (hi : PTime e i) (le : ∀ a, i a ≤ 15 * h a + 69) : PTime e fun a => 2 ^ i a :=
    .powNat (.const 2) hi (cells.of_le fun a => le_N a (le a))
  have system (S : ∀ a, PuzzleSystem (P a).H (P a).L) (m : PTime e fun a => (S a).m) (m_le : ∀ a, (S a).m ≤ 8 * h a + 34)
      (blocks : ∀ a, (S a).blocks = 2 ^ (12 + h a + (S a).m)) (data : PTime e fun a => ((S a).pos, (S a).vec)) :
      PuzzleSystem.Computed e S fun a => (P a).N :=
    { H_ptime := (power h_ptime fun a => by omega).congr fun a => (std a).H_eq
      L_ptime := PTime.congr (f := fun a => 13 * h a + 65) (by ptime) fun a => (std a).L_eq
      m
      blocks := (power (i := fun a => 12 + h a + (S a).m) (by ptime) fun a => by have := m_le a; omega).congr blocks
      puzzles := .cube m (cells.of_le fun a => le_N a (by have := m_le a; omega))
      pos := data.fst
      vec := data.snd
      puzzles_le a := le_N a (by have := m_le a; omega)
      blocks_le a := (blocks a).trans_le (le_N a (by have := m_le a; omega))
      places_le a :=
        calc (S a).blocks * (P a).H = 2 ^ (12 + h a + (S a).m + h a) := by rw [pow_add 2 _ (h a), ← blocks, ← (std a).H_eq]
          _ ≤ (P a).N := le_N a (by have := m_le a; omega)
      L_lt a := Nat.lt_two_pow_self.trans_le (le_N a (by have := (std a).L_eq; omega)) }
  exact
    ⟨system (fun a => (P a).outer) (PTime.congr (f := fun a => 3 * h a + 11) (by ptime) fun a => (std a).outer_m)
        (fun a => by have := (std a).outer_m; omega) (fun a => (std a).outer_blocks) systems.fst,
      system (fun a => (P a).inner) (PTime.congr (f := fun a => 8 * h a + 34) (by ptime) fun a => (std a).inner_m)
        (fun a => (std a).inner_m.le) (fun a => (std a).inner_blocks) systems.snd⟩

/-- Bob's step has `O(N⁴)` gates for every pair of systems. To see this, give the systems to the machine as its input. -/
theorem Protocol.exists_hasCirc_bob : ∃ C, ∀ (P : Protocol) (h : ℕ), P.IsStandard h →
    HasCirc (fun x : P.Table × P.AliceMessage × P.BobCoins => (P.bobMessage x.1 x.2.1 x.2.2, P.bobKey x.1 x.2.1 x.2.2))
      (C * P.N ^ 4) := by
  have given : PTime (fun a : {x : Protocol × ℕ // x.1.IsStandard x.2} =>
      enc (a.1.2, a.1.1.N, (a.1.1.outer.pos, a.1.1.outer.vec), a.1.1.inner.pos, a.1.1.inner.vec))
    fun a => (a.1.2, a.1.1.N, (a.1.1.outer.pos, a.1.1.outer.vec), a.1.1.inner.pos, a.1.1.inner.vec) := PTree.self
  obtain ⟨C, bob⟩ := (Protocol.Computed.of_isStandard (fun a : {x : Protocol × ℕ // x.1.IsStandard x.2} => a.2) given.fst
    given.snd.fst.pbound given.snd.snd).bob
  exact ⟨C, fun P h std => bob.hasCirc ⟨(P, h), std⟩⟩

end UnconditionalEncryption
