import TowerProofs.AgreeSound
import TowerProofs.ReferenceRun
/-! Every tree that follows the reference instructions accepts the transcript. -/
namespace TowerProofs.ReferenceVerifier
open TowerProofs.SlotProgramsModel TowerProofs.BlakeCipher
variable {π : BlakeCipher.Par} {n0 : Nat} {B : Rows.In × Rows.Out → Prop} {N : NF π n0} {f : N.X} [Fintype (NF.Cell0 n0)]
theorem pos_eq (j) : ∀ l : List Q, (∀ b ∈ l, b = 0 ∨ b = 1) → Nat.ofBits (fun i : Fin l.length => decide (l.getD i 0 = 1)) + 2 ^ l.length * j = SlotProgramsModel.pos j l
  | [], _ => by simp [SlotProgramsModel.pos]
  | b :: l, h => by
    rw [SlotProgramsModel.pos, ← pos_eq j l fun b m => h b (.tail _ m)]
    show Nat.ofBits (n := l.length + 1) _ + 2 ^ (l.length + 1) * j = _
    rw [Nat.ofBits_succ]; rcases h b (.head _) with rfl | rfl <;> simp [Function.comp_def, pow_succ] <;> ring
/-- the standard reading of messages and cells -/
structure StdCx (C : Cx (List TowerField.K) (NF.Cell0 n0)) : Prop where
  enc : C.enc = fl
  dK : ∀ m i, C.dK m i = (toQ m).getD i 0
  tw : ∀ y, C.c.tw y = cw 0 y 1
  cw : ∀ y i, C.c.wd (C.c.cw y) i = cw 1 y i
theorem run_ex {γ} {C : Cx (List TowerField.K) (NF.Cell0 n0)} (s : StdCx C) {S} {p : IOP _ _ _ γ} {l a} (r : C.Run p l a) (w : ∀ t nw q v, .opn t nw q v ∈ l → nw % 4 = 0) : ∀ st pe rd off rts, Hi B N f C.tv C.ρ (C.x, S) l st pe rd off rts → Ex B N f p st pe rd off rts a := by
  have tl : ∀ {i : Ins} {l}, (∀ t nw q v, Ins.opn t nw q v ∈ i :: l → nw % 4 = 0) → ∀ t nw q v, Ins.opn t nw q v ∈ l → nw % 4 = 0 := fun w _ _ _ _ m => w _ _ _ _ (.tail _ m)
  induction r with
  | ret => exact fun _ _ _ _ _ _ => .ret
  | snd _ ih => exact fun _ _ _ _ _ h => .send _ (by simp [s.enc, fl_len, Cx.vals]) (ih (tl w) _ _ _ _ _ (s.enc ▸ h))
  | snd2 _ ih => exact fun _ _ _ _ _ h => ih (fun _ _ _ _ m => tl (tl w) _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun)) _ _ _ _ _ (by simpa only [Hi, vals, List.append_assoc, ← fl_append, ← List.map_append, List.range'_append_1] using h)
  | nonce _ ih => exact fun _ _ _ _ _ h => .send _ (by rw [s.enc]; rfl) (ih w _ _ _ _ _ (by rw [s.enc]; exact (List.append_nil _).symm ▸ h))
  | coin _ ih => exact fun _ _ _ _ _ ⟨_, _, _, _, a, b, c, d, e, h⟩ => d ▸ .coin a b c fun y g => ih y (s.tw y ▸ (e y g).1) (fun i u => (s.cw y i).trans ((e y g).2 i u)) (tl w) _ _ _ _ _ h
  | com _ ih => exact fun _ _ _ _ _ ⟨r, o, a, h⟩ => .commit r o a (ih (tl w) _ _ _ _ _ h)
  | stm _ ih => exact fun _ _ _ _ _ ⟨r, o, a, ⟨_, b, c, d, _⟩, h⟩ => .commit r o a (.read b c (ih (fun i u => by
      have := congrArg (·.getD i 0) d; rw [s.dK]; simpa [vals, u, List.getElem?_take] using this) (tl w) _ _ _ _ _ h))
  | lag _ ih => exact fun _ _ _ _ _ ⟨m, a, h⟩ => .send m a (ih m (tl w) _ _ _ _ _ h)
  | opn0 _ ih => exact fun _ _ _ _ _ h => ih (tl w) _ _ _ _ _ h.2
  | @opn t nw q qs v _ _ _ _ ih =>
    intro _ _ _ _ _ h
    obtain ⟨b, r, x, u, o, c, d⟩ := h.1 (q, 0) (.head _)
    have n := w _ _ _ _ (.head _); have e := toQ_len nw x (by omega); rw [List.take_of_length_le e.1.le] at c; rw [← e.2, c] at o
    refine .read u (by rw [s.enc, Cx.pos]; simp only [Cx.D_g]; rw [← pos_eq _ _ b, List.length_map] at o; exact o) (ih (fun _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; exact n) (tl w _ _ _ _)) _ _ _ _ _ ⟨fun y m => ?_, h.2⟩)
    rw [Nat.add_assoc, Nat.add_comm nw]; exact h.1 (y.1, y.2 + 1) (.tail _ (by rw [List.zipIdx_succ]; exact List.mem_map.2 ⟨y, m, rfl⟩))
  | chk _ ih => exact fun _ _ _ _ _ h => ih h.1 (tl w) _ _ _ _ _ h.2
  | nz _ ih => exact fun _ _ _ _ _ h => ih h.1 (tl w) _ _ _ _ _ h.2
omit [Fintype (NF.Cell0 n0)] in
theorem hi_stm {tv ρ x S nr v n} : ∀ l st pe rd off rts, Hi B N f tv ρ (x, S) l st pe rd off rts → .stm nr v n ∈ l → (toQ x).take n = S
  | .stm .. :: l, _, _, _, _, _, ⟨_, _, _, ⟨_, _, _, a, b⟩, h⟩, m => (List.mem_cons.1 m).elim (fun e => by cases e; exact a.trans b.symm) (hi_stm l _ _ _ _ _ h)
  | .snd .. :: l, _, _, _, _, _, h, .tail _ m | .lag _ :: l, _, _, _, _, _, ⟨_, _, h⟩, .tail _ m | .com :: l, _, _, _, _, _, ⟨_, _, _, h⟩, .tail _ m | .coin .. :: l, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, h⟩, .tail _ m
  | .opn .. :: l, _, _, _, _, _, ⟨_, h⟩, .tail _ m | .chk _ :: l, _, _, _, _, _, ⟨_, h⟩, .tail _ m | .nz _ :: l, _, _, _, _, _, ⟨_, h⟩, .tail _ m => hi_stm l _ _ _ _ _ h m
omit [Fintype (NF.Cell0 n0)] in
theorem cell_ex (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') (rd z y) : ∃ c, Agree B N f rd z y c := by
  refine ⟨(_, fun j => outp (π.key (N.kx f rd j)) (Classical.epsilon fun y' => B (⟨π.key (N.kx f rd j), { z.ct with c := (π.sqc z.ct.c).getD 0 }, low y, ⟨0, 0, 0, 0⟩⟩, y'))), rfl, fun j t y' a b => ?_⟩
  simp only [a, Option.getD_some]; exact congrArg _ (fn _ _ _ (Classical.epsilon_spec (p := fun y' => B (_, y')) ⟨_, b⟩) b)
/-- the body accepted => every tree that follows ref accepts, on the same statement -/
theorem ref_ex (fn : ∀ z y y', B (z, y) → B (z, y') → y = y') {VT vid th ptr V tv ns body ref nr v n} (Z : Zx tv) {par : List Q} {st a} (h : agree VT vid th ptr V ns n0 par.length body ref = true) (m : .stm nr v n ∈ ref) (w : ∀ t nw q v, .opn t nw q v ∈ ref → nw % 4 = 0)
    (e : Ex B N f (iop VT tv ns body par.toArray 0 []) st [] 0 [] [] a) : ∃ ρ x, vals ρ 0 par.length = par ∧ (toQ x).take n = a.1 ∧
      ∀ {γ} (C : Cx (List TowerField.K) (NF.Cell0 n0)) (p : IOP _ _ _ γ) b, StdCx C → C.tv = tv → C.ρ = ρ → C.x = x → C.Run p ref b → Ex B N f p st [] 0 [] [] b :=
  have ⟨ρ, x, u, y⟩ := agree_sound (cell_ex fn) Z h e; ⟨ρ, x, u, hi_stm _ _ _ _ _ _ y m, fun _ _ _ s a b c r => run_ex s r w _ _ _ _ _ (a ▸ b ▸ c ▸ y)⟩
#print axioms ref_ex
end TowerProofs.ReferenceVerifier
