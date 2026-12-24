import Proof.Program.Words
import NistP.Word.Embed
import NistP.Arith.Net
/-! # The counted loop of runs.c

The reader unrolls it into 512 calls of one turn, which acts while the counter is below the limit. -/
namespace HashToGroup.Program
open Isa NistP.Shell

theorem sat_append {F : Calls} {σ : Nat → W} : ∀ (a b : List Stmt) (i : Nat), Isa.Sat F σ i (a ++ b) →
    Isa.Sat F σ i a ∧ Isa.Sat F σ (i + bodyWidth a) b
  | [], _, _, h => ⟨trivial, h⟩
  | s :: a, b, i, h => by
    have := sat_append a b _ h.2
    exact ⟨⟨h.1, this.1⟩, by simpa only [bodyWidth, Nat.add_assoc] using this.2⟩

theorem eval_of_sat {F : Calls} {σ : Nat → W} {f : Fn} {x : List W} (w : f.wf = true)
    (hi : ∀ i < f.nIn, σ i = x.getD i 0) (hs : Isa.Sat F σ f.nIn f.body) : f.eval F x = f.outs.map (·.eval σ) := by
  simp only [Fn.wf, Bool.and_eq_true, List.all_eq_true] at w
  have := Sat.unique f.body f.nIn w.1 (fun i h => (f.nodes_in F x i h).trans (hi i h).symm) (f.nodes_sat F x w.1) hs
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | c v => rfl
  | n i => exact this i (by simpa [Atom.lt] using w.2 _ ha)

/-- n turns from number k on, on a state of w words that begins at node i; the limit is node m. -/
def turns (t w m : ℕ) : ℕ → ℕ → ℕ → List Stmt
  | 0, _, _ => []
  | n + 1, i, k => .app t (nodes i w ++ [.n m, .c (.ofNat 64 k)]) w :: turns t w m n (i + w) (k + 1)

/-- The statements before the loop; the results are the state and the limit. -/
def start (f : Fn) : Fn :=
  match f.body.drop (f.body.length - 512) with
  | .app _ a _ :: _ => ⟨f.nIn, f.body.take (f.body.length - 512), a.dropLast⟩
  | _ => f

def isLoop (f : Fn) (t w : ℕ) : Bool :=
  let g := start f
  let i := g.nIn + bodyWidth g.body - w
  match g.outs.getLast? with
  | some (.n m) => f == ⟨g.nIn, g.body ++ turns t w m 512 i 0, nodes (i + 512 * w) w⟩ && g.outs == nodes i w ++ [.n m] &&
      i + w == g.nIn + bodyWidth g.body && wfBody f.nIn f.body && g.wf
  | _ => false

variable {F : Calls} {t w : ℕ} {g : List W → List W}
  (turn : ∀ r M j, r.length = w → sub (F.fn t (r ++ [M, j])) 0 w = if j.toNat < M.toNat then g r else r)
include turn

theorem sat_turns {σ : ℕ → W} {m : ℕ} : ∀ n i k, k + n ≤ 512 → Isa.Sat F σ (i + w) (turns t w m n i k) →
    seg σ (i + n * w) w = g^[min n ((σ m).toNat - k)] (seg σ i w)
  | 0, _, _, _, _ => by simp
  | n + 1, i, k, hk, h => by
    obtain ⟨r, h⟩ := sat_app h
    have e := r.part 0 w (by omega)
    rw [List.map_append, nodes_eval] at e
    simp only [List.map_cons, List.map_nil, Atom.eval, turn _ _ _ (length_seg ..),
      BitVec.toNat_ofNat, Nat.add_zero, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at e
    rw [show i + (n + 1) * w = i + w + n * w by ring, sat_turns n _ _ (by omega) h, ← e]
    split
    · rw [show min (n + 1) ((σ m).toNat - k) = min n ((σ m).toNat - (k + 1)) + 1 by omega]; rfl
    · rw [show min (n + 1) ((σ m).toNat - k) = min n ((σ m).toNat - (k + 1)) by omega]

theorem eval_loop {f : Fn} (h : isLoop f t w = true) (x : List W) :
    f.eval F x = g^[min 512 (word ((start f).eval F x) w).toNat] (sub ((start f).eval F x) 0 w) := by
  unfold isLoop at h
  generalize start f = s at *
  dsimp only at h
  split at h
  case h_2 => cases h
  generalize s.nIn + bodyWidth s.body - w = i at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨e, o⟩, top⟩, wf⟩, ws⟩ := h
  have hs := f.nodes_sat F x wf
  have hi := f.nodes_in F x
  rw [Fn.eval]
  generalize f.nodes F.fn x = σ at *
  subst e
  obtain ⟨h1, h2⟩ := sat_append _ _ _ hs
  rw [eval_of_sat ws hi h1, o, List.map_append, nodes_eval, nodes_eval, sub_left (length_seg ..), word_right (length_seg ..)]
  exact sat_turns turn 512 i 0 le_rfl (top ▸ h2)

omit turn

abbrev mux (c : W) : List W → List W → List W := .zipWith (Op.eval .mux c)

theorem mux_eq (c : W) {a b : List W} (h : a.length = b.length) : mux c a b = if c = 0 then b else a := by
  split <;> refine List.ext_getElem (by simp [h]) fun _ _ _ => by simp only [List.getElem_zipWith, Op.eval, *, ↓reduceIte]

/-- One or two steps by the parity of the count, then two steps a turn. -/
theorem run_eq {f : Fn} {one : List W → List W} (len : ∀ r, (one r).length = w) (h : isLoop f t w = true)
    (turn : ∀ x, F.fn t x = mux (Op.eval .ltu (word x (w + 1)) (word x w) 0) (one (one (sub x 0 w))) (sub x 0 w))
    (first : ∀ x, (start f).eval F x =
      mux (word x w &&& 1) (one (sub x 0 w)) (one (one (sub x 0 w))) ++ [(word x w - 1) >>> 1])
    (x) (h0 : 0 < (word x w).toNat) (h1 : (word x w).toNat ≤ 1024) : f.eval F x = one^[(word x w).toNat] (sub x 0 w) := by
  have l : (mux (word x w &&& 1) (one (sub x 0 w)) (one (one (sub x 0 w)))).length = w := by simp [len]
  have m : ((word x w - 1) >>> 1).toNat = ((word x w).toNat - 1) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]; simp; omega
  rw [eval_loop (g := one^[2]) (fun r M j l => ?_) h, first, sub_left l, word_right l, mux_eq _ (by simp [len]),
    ← Function.iterate_mul, show ∀ a, word [a] 0 = a from fun _ => rfl, m]
  · have := and_one (word x w)
    split <;> rename_i c <;> rw [← BitVec.toNat_inj, this] at c
    · exact (Function.iterate_add_apply one _ 2 _).symm.trans (congrArg (one^[·] _) (by simp at c; omega))
    · exact (Function.iterate_add_apply one _ 1 _).symm.trans (congrArg (one^[·] _) (by simp at c; omega))
  · have : word (r ++ [M, j]) (w + 1) = j := by simp [word, ← l]
    rw [turn, sub_left l, word_right l, this, mux_eq _ (by rw [len, l])]
    by_cases c : j.toNat < M.toNat <;> simp [Op.eval, W.ofBool, word, c, sub_self, len, l]

end HashToGroup.Program
