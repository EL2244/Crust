import TowerProofs.RegistryFormats
import TowerProofs.RegistryReference
/-! The tree of a reference verifier: for formats that are not closed, the soundness hypothesis is about this tree, not about the program. -/
open Classical
namespace TowerProofs.ReferenceVerifier
open TowerProofs.BlakeCipher TowerProofs.SlotProgramsModel
variable {π : BlakeCipher.Par} {n0 : ℕ} (tv : ℕ → List (List Q) → Q) (all : List Ins)
def pad (n : ℕ) (l : List Q) : List Q := (List.range n).map (l.getD · 0)
def rdL2 (t nw : ℕ) (k : List Q → SlotProgramsModel.Tree n0) : List ℕ → List Q → SlotProgramsModel.Tree n0
  | [], e => k e
  | p :: r, e => .read t p fun u => rdL2 t nw k r (e ++ pad nw (toQ u))
/-- e = the values so far; all tests are made at the end -/
noncomputable def treeOf : List Ins → List Q → List Q → SlotProgramsModel.Tree n0
  | [], e, S => if ∃ ρ, vals ρ 0 e.length = e ∧ Holds tv ρ all then .ret (S, e) else .rej
  | .snd _ n :: l, e, S => .send (2 * n) fun m => treeOf l (e ++ pad n (toQ m)) S
  | .lag n :: l, e, S => .send (2 * n) fun _ => treeOf l e S
  | .com :: l, e, S => .commit 0 (treeOf l e S)
  | .stm nr _ n :: l, e, _ => .commit 1 (.read nr 0 fun x => treeOf l (e ++ pad n (toQ x)) (pad n (toQ x)))
  | .coin G _ n :: l, e, S => .coin 0 fun c => if ∀ i < G, (cw 0 c 1).bit i = false then treeOf l (e ++ (List.range n).map (cw 1 c)) S else .rej
  | .opn t nw qs _ :: l, e, S => rdL2 t nw (fun e => treeOf l e S) (qs.map fun q => SlotProgramsModel.pos q.1 (q.2.map (den tv (e.getD · 0)))) e
  | .chk _ :: l, e, S | .nz _ :: l, e, S => treeOf l e S
/-- variables are bound in order; position bits are views of bound variables -/
def wf : ℕ → List Ins → Bool
  | _, [] => true
  | n, .snd v k :: l | n, .stm _ v k :: l | n, .coin _ v k :: l => v = n && wf (n + k) l
  | n, .opn _ nw qs v :: l => v = n && (qs.all fun q => q.2.all fun | .view _ (.var i) => i < n | _ => false) && wf (n + nw * qs.length) l
  | n, _ :: l => wf n l
def tot : ℕ → List Ins → ℕ
  | n, [] => n
  | n, .snd _ k :: l | n, .stm _ _ k :: l | n, .coin _ _ k :: l => tot (n + k) l
  | n, .opn _ nw qs _ :: l => tot (n + nw * qs.length) l
  | n, _ :: l => tot n l
variable {tv all} {ρ : ℕ → Q} {B} {N : NF π n0} {f : N.X} {x : List TowerField.K} {S0 : List Q}
theorem vals_add (n k) : vals ρ 0 n ++ vals ρ n k = vals ρ 0 (n + k) := by simp [vals, ← List.map_append, ← List.range'_append_1]
theorem pad_eq {n v l} (h : List.take n l = vals ρ v n) : pad n l = vals ρ v n := by
  have := congrArg List.length h
  simp only [List.length_take, vals, List.length_map, List.length_range'] at this
  rw [← h]; exact List.ext_getElem (by simp [pad, this]) fun i a _ => by
    have : i < l.length := by simp [pad] at a; omega
    simp [pad, this]
theorem hi_holds : ∀ l st pe rd off rts, Hi B N f tv ρ (x, S0) l st pe rd off rts → Holds tv ρ l
  | [], _, _, _, _, _, _ => ⟨nofun, nofun⟩
  | .chk _ :: l, _, _, _, _, _, ⟨a, h⟩ => have k := hi_holds l _ _ _ _ _ h; ⟨fun t m => by cases m; exacts [a, k.1 t ‹_›], fun t m => by cases m; exact k.2 t ‹_›⟩
  | .nz _ :: l, _, _, _, _, _, ⟨a, h⟩ => have k := hi_holds l _ _ _ _ _ h; ⟨fun t m => by cases m; exact k.1 t ‹_›, fun t m => by cases m; exacts [a, k.2 t ‹_›]⟩
  | .snd .. :: l, _, _, _, _, _, h | .lag _ :: l, _, _, _, _, _, ⟨_, _, h⟩ | .com :: l, _, _, _, _, _, ⟨_, _, _, h⟩ | .coin .. :: l, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, h⟩
  | .opn .. :: l, _, _, _, _, _, ⟨_, h⟩ | .stm .. :: l, _, _, _, _, _, ⟨_, _, _, _, h⟩ => have k := hi_holds l _ _ _ _ _ h; ⟨fun t m => by cases m; exact k.1 t ‹_›, fun t m => by cases m; exact k.2 t ‹_›⟩
theorem rds_ex {t nw k st pe rd off rts a v} {F : ℕ × LV → ℕ} : ∀ (qs : List (ℕ × LV)) j, (∀ q ∈ qs.zipIdx j, ∃ r u, rts[t]? = some r ∧ Opn π B (N.tb f t) (F q.1) r u ∧ (toQ u).take nw = vals ρ (v + nw * q.2) nw) →
    Ex B N f (k (vals ρ 0 (v + nw * (j + qs.length)))) st pe rd off rts a → Ex B N f (rdL2 t nw k (qs.map F) (vals ρ 0 (v + nw * j))) st pe rd off rts a
  | [], _, _, h => h
  | q :: qs, j, c, h => by
    obtain ⟨r, u, a1, a2, a3⟩ := c (q, j) (.head _)
    refine .read a1 a2 ?_
    rw [pad_eq a3, vals_add, add_assoc]
    exact rds_ex qs (j + 1) (fun y m => c y (.tail _ m)) (by rwa [add_assoc, add_comm 1])
theorem hi_tr (H : Holds tv ρ all) : ∀ l n S st pe rd off rts, wf n l = true → (S = S0 ∨ ∃ nr v k, .stm nr v k ∈ l) → Hi B N f tv ρ (x, S0) l st pe rd off rts →
    Ex B N f (treeOf tv all l (vals ρ 0 n) S) st pe rd off rts (S0, vals ρ 0 (tot n l)) := by
  intro l
  induction l with
  | nil => rintro n S _ _ _ _ _ _ (rfl | ⟨_, _, _, ⟨⟩⟩) _; rw [treeOf, if_pos ⟨ρ, by simp [vals], H⟩]; exact .ret
  | cons i l ih =>
    intro n S st pe rd off rts w s h
    have s' : (∀ nr v k, i ≠ .stm nr v k) → S = S0 ∨ ∃ nr v k, .stm nr v k ∈ l := fun z => s.imp_right fun ⟨a, b, c, m⟩ => ⟨a, b, c, (List.mem_cons.mp m).resolve_left (z _ _ _).symm⟩
    cases i <;> simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at w <;> simp only [treeOf, tot]
    · obtain ⟨rfl, w⟩ := w; rename_i v k
      refine .send (fl (vals ρ v k)) (by simp [fl_len, vals]) ?_
      rw [pad_eq (ρ := ρ) (v := v) (by rw [← List.append_nil (fl _), toQ_fl]; simp [toQ, vals]), vals_add]; exact ih _ _ _ _ _ _ _ w (s' nofun) h
    · obtain ⟨rfl, w⟩ := w; rename_i v k; obtain ⟨_, _, _, _, a, b, c, rfl, e, h⟩ := h
      refine .coin a b c fun y g => ?_
      rw [if_pos (e y g).1, show List.map (cw 1 y) (List.range k) = vals ρ v k from List.ext_getElem (by simp [vals]) fun i u _ => by simp [vals, (e y g).2 i (by simpa using u)], vals_add]
      exact ih _ _ _ _ _ _ _ w (s' nofun) h
    · obtain ⟨r, o, a, h⟩ := h; exact .commit r o a (ih _ _ _ _ _ _ _ w (s' nofun) h)
    · obtain ⟨rfl, w⟩ := w; obtain ⟨r, o, a, ⟨_, b, c, d, e⟩, h⟩ := h
      refine .commit r o a (.read b c ?_)
      rw [pad_eq d, vals_add]; exact ih _ _ _ _ _ _ _ w (.inl e.symm) h
    · obtain ⟨m, a, h⟩ := h; exact .send m a (ih _ _ _ _ _ _ _ w (s' nofun) h)
    · obtain ⟨⟨rfl, b⟩, w⟩ := w
      refine rds_ex _ 0 (fun q m => ?_) (by rw [zero_add]; exact ih _ _ _ _ _ _ _ w (s' nofun) h.2)
      obtain ⟨-, r, u, a1, a2, a3, -⟩ := h.1 q m
      refine ⟨r, u, a1, (congrArg (fun z => Opn π B _ (SlotProgramsModel.pos q.1.1 z) r u) (List.map_congr_left fun t k => ?_)).mp a2, a3⟩
      have := List.all_eq_true.mp (List.all_eq_true.mp b _ (List.fst_mem_of_mem_zipIdx m)) t k
      split at this
      · simp [den, ev2, vals, of_decide_eq_true this]
      · cases this
    · exact ih _ _ _ _ _ _ _ w (s' nofun) h.2
    · exact ih _ _ _ _ _ _ _ w (s' nofun) h.2
end TowerProofs.ReferenceVerifier
namespace TowerProofs.SlotProgramsModel.Rgs
open TowerProofs.BlakeCipher TowerProofs.ReferenceVerifier
variable {π : BlakeCipher.Par} {κ : FamilyFormats.Par} {n0 : Nat} {Cert : Type} {b : Build π n0 Cert} (r : Rgs b κ)
/-- the registered tree is that of the reference ref, and the parents' rows agree with ref -/
def FollowsRef (x : b.N.X) (ref : List ReferenceVerifier.Ins) : Prop := (∃ pk : List Q × List Q → b.α, b.p x = (treeOf r.tv ref ref (r.par x) []).bind (fun o => .ret (pk o)) ∧ ∀ o, b.st (pk o) = toD o.1) ∧
  (∃ vid th ptr V, agree r.VT vid th ptr V (r.ns x) n0 (r.par x).length (r.body x) ref = true) ∧ wf (r.par x).length ref = true ∧ ∃ nr v k, .stm nr v k ∈ ref
theorem FollowsRef.br {x ref} (h : r.FollowsRef x ref) (Z : Zx r.tv) : r.BrAt x := fun B a fn e => by
  obtain ⟨⟨pk, t, s⟩, ⟨_, _, _, _, g⟩, w, m⟩ := h
  obtain ⟨ρ, y, u, h⟩ := agree_sound (cell_ex fn) Z g e
  have := hi_tr (hi_holds _ _ _ _ _ _ h) ref _ [] _ _ _ _ _ w (.inr m) h
  rw [u] at this
  have := ex_map pk this
  rw [← t] at this; exact ⟨_, this, s _⟩
#print axioms FollowsRef.br
end TowerProofs.SlotProgramsModel.Rgs
