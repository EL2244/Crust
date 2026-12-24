import NodePrograms.ListLiftSlots
/-! sub alone does not tie the client to the program's words; a test on the hints does. -/
namespace NodeLayerPrograms
open TowerProofs.Q Leaf Finset
open TowerProofs (Q SlotProgramsModel.Prog SlotProgramsModel.wd SlotProgramsModel.ctq)
def idV : Array Q := (Array.range 128).map fun i => of (2 ^ i)
/-- a program with no constraint and no call -/
def U0 : Pg := ⟨1, 0, 0, #[], #[], #[1], #[idV], #[[]], #[], #[], #[], 0⟩
/-- a client program with the one row x x = y -/
def L0 : SlotProgramsModel.Prog := ⟨0, 1, #[], #[idV], #[[], [(20, 0, 1)], [(21, 0, 1)]], #[1], #[1], #[2], #[], #[], []⟩
/-- hints that alias no place and put constants everywhere -/
def h0 : Hs := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun n => if n = 20 then [([], of 2)] else if n = 21 then [([], of 4)] else [], fun _ => []⟩
#guard L0.rows = [[0]]
-- the empty program passes as an implementation of L0
#guard sub U0 L0 h0 0 #[]
/-- the places pl 0, .., pl (4n - 1) of the client's statement are the words nl + 1, .. that lift reads -/
def link (h : Hs) (pl : ℕ → ℕ) (n nl : ℕ) : Bool := (List.range (4 * n)).all fun i => pl i % 4096 < 52 ∧ h.al (pl i) = nl + 1 + i
#guard !link h0 (20 + ·) 1 0
/-- With link, the slot that client_list finds is a slot of a client that meets L's rows with true calls. -/
theorem client_slots {U V : Pg} {L : SlotProgramsModel.Prog} {h h' : Hs} {nt c1 n la lb nl : ℕ} {h0 h1 bv xw fr A A' pl} (F : Fill U V nt) (k : sub U L h nt A = true)
    (k' : lift U h' nt c1 n la lb nl h0 h1 bv xw fr A' = true) (kl : link h pl n nl = true) {Y : Type} [Fintype Y] {W : Y → ℕ → Q} {m} (S : ∀ y, Sat V (W y) RealLg) (hm : m ≤ 128 * nl)
    (par : ∀ j : Fin 128, j.1 < nl → ∑ y, W y (j + 1) = ∑ b : Fin 128 with 128 * j.1 + b.1 < m, of (2 ^ b.1)) :
    ∃ C : Y → _, (∀ y, L.Sat (SlotProgramsModel.wd (C y) 0) ∧ ∀ c d, L.ct[SlotProgramsModel.ctq L.inb c]? = some d →
        (TowerProofs.Rows.gate ((C y).cal c) d).2 = TowerProofs.Rows.E (TowerProofs.Rows.gate ((C y).cal c) d).1) ∧
      ∀ j < m, let l := tbl V (1 + 2 * 2 ^ la) 4 j; ∃ y, ∃ i < n, ∃ a < 128 * 2 ^ la, let s := fun g => SlotProgramsModel.wd (C y) 0 (pl (4 * i + g))
        (∃ z, RealLg 0 0x0a00000040#64 (dg h0 h1) (dg (l 0) (l 1)) (dg (tbl V 1 2 a 0) (tbl V 1 2 a 1)) (dg (s 0) (s 1)) z) ∧ s 2 = l 2 ∧ s 3 = l 3 := by
  choose C c using fun y => sub_ok k F (S y)
  refine ⟨C, fun y => ⟨(c y).1, (c y).2.1⟩, fun j hj => ?_⟩
  obtain ⟨y, i, hi, a, ha, r⟩ := client_list k' F S hm par hj
  have e : ∀ g < 4, SlotProgramsModel.wd (C y) 0 (pl (4 * i + g)) = W y (nl + 1 + 4 * i + g) := fun g u => by
    have := of_decide_eq_true (List.all_eq_true.1 kl (4 * i + g) (List.mem_range.2 (by omega)))
    rw [(c y).2.2 _ this.1 (by omega), this.2, Nat.add_assoc (nl + 1)]
  refine ⟨y, i, hi, a, ha, ?_⟩
  dsimp only
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  exact r
end NodeLayerPrograms
#print axioms NodeLayerPrograms.client_slots
