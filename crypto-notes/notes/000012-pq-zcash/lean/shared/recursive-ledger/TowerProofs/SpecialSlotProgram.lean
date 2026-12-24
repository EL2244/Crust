import TowerProofs.TreeProgramWords
import TowerProofs.TopComputableTerm
/-! The text of the special-slot program: the child is verified on the b-forms of the special slots; the a-forms are bits, equal in a pair; the c-forms are empty. -/
namespace TowerProofs.SlotProgramsModel
open TowerProofs.BlakeCipher Rows
def Prog.sT (P : Prog) (n : ℕ) : List Fm := (List.range n).map (P.fl P.sb)
def txtT {V} [Cst V] (c : Kid) (fd : Q × Q) : PG V := inps c.ns [] fun S => child c (cst fd.1, cst fd.2) [] S fun _ => .ret S
/-- advice of the same form as for the other programs -/
def checkT {σ} (P : Prog) (A : Adv σ) (s : σ) (c : Kid) (fd : Q × Q) : Bool := P.wf && (sym P.tb A (txtT c fd) s).map (·.1) = some (P.sT c.ns) && P.clm.isEmpty &&
  (List.range c.ns).all fun p => isBit P.view (P.fl P.sa p) && P.fl P.sa p = P.fl P.sa (p / 2 * 2) && P.fl P.sc p = []
/-- the slots of a client -/
def Prog.slots (P : Prog) (w : ℕ → Q) (n : ℕ) : List Q := (List.range n).map (P.fv w P.sb)
theorem clientT {σ P} {A : Adv σ} {s c fd tv B π n0} {N : NF π n0} (h : checkT P A s c fd = true) (R : Regd N P.view c) (e : c.fds = [fd]) (W : Client) (pub) (r : P.Sat (wd W pub))
    (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) : Acc B ⟨P.view, tv, pub⟩ N c [] (P.slots (wd W pub) c.ns) := by
  simp only [checkT, Bool.and_eq_true, decide_eq_true_eq, Option.map_eq_some_iff, List.isEmpty_iff] at h
  obtain ⟨⟨⟨wf, a, x, y⟩, z⟩, -⟩ := h
  have hf : ∀ c, ev (atom P.view (wd W pub)) (cst c) = cst c := fun c => by simp [cst, ev, atom]
  have := sym_ok (tb_ok (tv := tv) wf W pub r (by simp [Prog.Tru, z]) hB) (q := txtT c fd)
    (inps_sim (fun S => by have := child_sim hf c (cst fd.1, cst fd.2) [] S (k := fun _ => .ret S) (k' := fun _ => .ret _) fun _ => .ret _; rwa [hf, hf] at this) _ []) s a.1 a.2 x
  rw [y, Prog.sT, List.map_map, show ev (atom P.tb.VT (wd W pub)) ∘ P.fl P.sb = _ from funext (fl_ok wf (fun n e => by simp [wd, e]) _)] at this
  obtain ⟨S, p, l, k⟩ := inps_inv (ϖ := ⟨P.view, tv, pub⟩) _ _ _ this
  obtain ⟨d, p, u, -, k⟩ := child_inv (ϖ := ⟨P.view, tv, pub⟩) R (.inl ⟨e, rfl⟩) l k
  replace k : OP.Runs B (.ret (if p = [] then some S else none)) (some (P.slots (wd W pub) c.ns)) := k
  generalize P.slots .. = b at k ⊢; split at k <;> cases k; exact u
/-- a nonzero pair at a special slot is the pair of the child's statement -/
theorem pairT {σ P} {A : Adv σ} {s c fd} (h : checkT P A s c fd = true) (W : Client) (pub) {i} (l : 2 * i + 1 < c.ns) {u : Q × Q} (n : u ≠ (0, 0)) (e : u = (KL.gv P (wd W pub) (2 * i), KL.gv P (wd W pub) (2 * i + 1))) :
    u = ((P.slots (wd W pub) c.ns).getD (2 * i) 0, (P.slots (wd W pub) c.ns).getD (2 * i + 1) 0) := by
  simp only [checkT, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have f := fl_ok (w := wd W pub) h.1.1.1 fun n e => by simp [wd, e]
  have a := h.2 _ l; have b := h.2 (2 * i) (by omega)
  rw [show (2 * i + 1) / 2 * 2 = 2 * i by omega] at a
  simp only [KL.gv, ← f P.sa, ← f P.sc, a.1.2, a.2, b.2, ev, add_zero] at e
  rcases bit_ok (w := wd W pub) b.1.1 with z | z <;> rw [z] at e
  · exact (n (by simpa using e)).elim
  · simpa [Prog.slots, l, show 2 * i < c.ns by omega] using e
#print axioms clientT
#print axioms pairT
end TowerProofs.SlotProgramsModel
