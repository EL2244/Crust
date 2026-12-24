import NodePrograms.LayoutInstances
import NodePrograms.ClientSlotLink
/-! The program P1 has a layout with two-operand adders and witnesses with a true BLAKE3 call, and it implements a client program. -/
namespace NodeLayerPrograms
open SampledLists SampledLists.TerminalLayers TowerProofs.Q Leaf
open TowerProofs (Q SlotProgramsModel.Prog SlotProgramsModel.wd SlotProgramsModel.ctq)
/-- 19 x 19 places and one block; cells are distinct -/
noncomputable def lay1 : Lay P1 (Fin 128) (Fin 90) where
  ai := [18, 18]; ab := []; sl := 25; hw := 0; N := 62; pt := Q.of; sp := Q.of; pub _ := 1
  hp := of_inj (by norm_num); hs := of_inj (by norm_num); hN := by simp
  cell _ n := (⟨n / 90 % 128, by omega⟩, ⟨n % 90, by omega⟩)
  pos w := (0, w - 1)
  h1 := by decide
  h2 := by decide
  h3 := by decide
  h4 := by decide
  h5 := by decide
  p0 _ := 0; idle _ _ := 0; p1 _ _ := 0; p2 _ _ := 0
theorem view_P1 (x : Q) : view P1 0 x = x :=
  same_eq (f := view P1 0) (g := id) (fun _ _ => apl_add ..) (fun _ _ => rfl) (by decide +kernel) x
theorem fv_P1 (W : ℕ → Q) : fv P1 W 1 = W 1 ∧ fv P1 W 2 = W 2 ∧ fv P1 W 3 = W 3 := by
  have e : ∀ x : Q, (1 : Q) * view P1 0 x + 0 = x := fun x => by rw [view_P1, one_mul, add_zero]
  exact ⟨e _, e _, e _⟩
theorem dg_jn2 (d : Dg) : dg (jn2 d.1 d.2) (jn2 d.3 d.4) = d := by
  have e : ∀ a b : BitVec 64, (b ++ a).extractLsb' 0 64 = a ∧ (b ++ a).extractLsb' 64 64 = b := fun a b => by
    constructor <;> refine BitVec.eq_of_getLsbD_eq fun i h => ?_ <;> rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp [h]
  have l : ∀ a b : TowerField.K, hf 0 (jn2 a b) = a ∧ hf 1 (jn2 a b) = b := e
  simp only [dg, l]
/-- the words of P1 on chaining value (a, b) and block (c, d, e, f) -/
def W1 (a b c d e f : Q) (w : ℕ) : Q := let o := realC (ctr P1 P1.ca[0]!).1 (ctr P1 P1.ca[0]!).2 (dg a b) (dg c d) (dg e f)
  [1, a, b, c, d, e, f, jn2 o.1.1 o.1.2 + (jn2 o.2.1 o.2.2 + a), jn2 o.1.3 o.1.4 + (jn2 o.2.3 o.2.4 + b), jn2 o.2.1 o.2.2 + a, jn2 o.2.3 o.2.4 + b].getD w 0
/-- These words satisfy P1 exactly when its constraint holds. -/
theorem sat_P1 (a b c d e f : Q) : Sat P1 (W1 a b c d e f) RealLg ↔ c = a * b := by
  have r : ∀ W : ℕ → Q, (∀ r ∈ P1.ro, (r.1.map fun p => fv P1 W p.1 * fv P1 W p.2).sum + fv P1 W r.2 = 0) ↔ W 3 = W 1 * W 2 := fun W => by
    have : ∀ r, r ∈ P1.ro ↔ r = ([(1, 2)], 3) := fun r => by simp [P1]
    simp only [this, forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fv_P1 W]
    exact CharTwo.add_eq_zero.trans eq_comm
  refine ⟨fun S => (r _).1 S.rows, fun h => ⟨rfl, (r _).2 h, fun x m => ?_⟩⟩
  obtain rfl : x = P1.ca[0]! := by simpa [P1] using m
  have k : ∀ x y : Q, x + y + y = x := fun x y => by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  show RealLg _ _ (dg a b) (dg c d) (dg e f) (dg (_ + (_ + a) + (_ + a)) (_ + (_ + b) + (_ + b))) (dg (_ + a + a) (_ + b + b))
  rw [k, k, k, k, dg_jn2, dg_jn2]
  exact ⟨rfl, rfl⟩
/-- With the product in the third word they are a witness, and with the product plus 1 they are not. -/
theorem witness_P1 (a b d e f : Q) : Sat P1 (W1 a b (a * b) d e f) RealLg ∧ ¬ Sat P1 (W1 a b (a * b + 1) d e f) RealLg :=
  ⟨(sat_P1 ..).2 rfl, fun h => by simpa using (sat_P1 ..).1 h⟩
/-- a client with one call and the row x y = z on the first three words of that call -/
def L1 : SlotProgramsModel.Prog := ⟨0, 1, #[], #[idV], #[[], [(0, 0, 1)], [(2, 0, 1)], [(4, 0, 1)]], #[1], #[2], #[3], #[],
  #[⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, 0, 0xb00000040#64⟩], []⟩
def h1 : Hs := ⟨fun n => if n < 20 ∧ n % 2 = 0 then n / 2 + 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0, fun c => c, fun _ => [], fun _ => []⟩
theorem sub_P1 : L1.rows = [[0]] ∧ sub P1 L1 h1 0 #[] = true := by
  have r : L1.rows = [[0]] := by decide +kernel
  have k : rowOk P1 L1 (fun u => (#[] : Array (Option Po)).getD u none) h1 [0] = true := by
    simp [rowOk, rest, rowL, rowU, red, fL, fU, phi, xp, psc, pmul, pnf, mrg, P1, L1, h1, List.mergeSort, List.merge, CharTwo.add_self_eq_zero]
  refine ⟨r, ?_⟩
  simp only [sub, r, List.all_cons, List.all_nil, k]
  decide +kernel
/-- All hypotheses of sub_ok hold together. -/
theorem sub_ok_P1 (a b d e f : Q) : type_of% (sub_ok sub_P1.2 (V := P1) (W := W1 a b (a * b) d e f) ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ ((sat_P1 ..).2 rfl)) :=
  sub_ok sub_P1.2 ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ ((sat_P1 ..).2 rfl)
end NodeLayerPrograms
#print axioms NodeLayerPrograms.sat_P1
#print axioms NodeLayerPrograms.witness_P1
#print axioms NodeLayerPrograms.sub_ok_P1
