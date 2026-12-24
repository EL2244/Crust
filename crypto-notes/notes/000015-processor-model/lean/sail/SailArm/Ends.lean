import SailArm.Program
import Compose.Core
/-! # Sail as the processor of a contract -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

open Compose

/-! ## Statements (trusted) -/

/-- The code lies from base on, the data anywhere. -/
def Image.sym (I : Image) (base : W) (dat : Nat → W) : Sym → W
  | .code i => base + BitVec.ofNat 64 (4 * I.pos.getD i 0)
  | .data j => dat j

/-- The address is below 2^55 and not in the code. -/
def Away (I : Image) (base a : W) : Prop := a.toNat < 2 ^ 55 ∧ (a.toNat < base.toNat ∨ base.toNat + 4 * I.words.length ≤ a.toNat)

/-- At a lies an instruction of p, for which Sail takes k steps: one, two for adrp and add, more where nop follow and it does not jump. -/
def Image.row (I : Image) (p : Program) (base a : W) (k : Nat) : Prop :=
  ∃ i x, p.code[i]? = some x ∧ a = base + BitVec.ofNat 64 (4 * I.pos.getD i 0) ∧ k = if x.mn = .a .b ∨ x.mn = .a .ret then 1 else I.pos.getD (i + 1) 0 - I.pos.getD i 0

/-- Sail, instruction by instruction.  Each ends at EL0 with the settings, system registers and tables as they were, and changes no byte of physical memory but those of may. -/
inductive Walk (T : Setup) (row : W → Nat → Prop) (may : May) : St → St → Prop
  | done : Walk T row may σ σ
  | more : row (get σ _PC) k → sailSteps k σ = .ok () τ → Sys T τ → Same T σ τ → (∀ a, (∀ x, may true x → a ≠ T.pa x) → τ.mem[a]? = σ.mem[a]?) → Walk T row may τ υ → Walk T row may σ υ

/-- Sail, with the words of I in its memory and the features fs, from any state σ related to s, on any pages that give the bytes of may, walks to a state related to one with Q, outside the code.
Stores are bounded to the byte, loads only to the page: no fault, wherever the pages end, and Q whatever other bytes hold.  What Q says of bits above 128 of vectors and above 16 of predicates is not said of Sail. -/
def Ends (p : Program) (I : Image) (base : W) (dat : Nat → W) (fs : List Need) : Cpu := fun s may Q => (∀ t, Q t → Away I base t.rip) →
  ∀ T σ, I.loaded p T (I.sym base dat) base σ → Rel T s σ → (∀ f ∈ fs, f.holds T σ) → (∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a) →
    ∃ τ s', Walk T (I.row p base) may σ τ ∧ Rel T s' τ ∧ Q s'

/-! ## Proofs -/
variable {base : W}

def Rows (p : Program) (I : Image) : Prop := ∀ i < p.code.length, I.pos.getD i 0 < I.pos.getD (i + 1) 0 ∧ I.pos.getD i 0 < I.words.length ∧ I.pos.getD (i + 1) 0 ≤ I.pos.getD i 0 + 8
theorem rows (h : check I p.code fs I.pos 0 I.words = true) (g : (I.pos.zip I.pos.tail).all (fun x => x.2 ≤ x.1 + 8) = true) : Rows p I := fun i hi => by
  obtain ⟨a, b, pa, pb, _, _, _, hw, m, _⟩ := check_row _ _ _ _ h i _ (List.getElem?_eq_getElem hi)
  simp only [Nat.zero_le, if_true, Nat.sub_zero] at hw
  have := List.all_eq_true.1 g (a, b) (List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨pa, by simpa using pb⟩))
  simpa [pa, pb, m.2, (List.getElem?_eq_some_iff.1 hw).1] using this
theorem Rows.mono (h : Rows p I) (i d) (hi : i + d < p.code.length) : I.pos.getD i 0 + d ≤ I.pos.getD (i + d) 0 := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => have := ih (by omega); have := h (i + d) (by omega); rw [← Nat.add_assoc, ← Nat.add_assoc]; omega
theorem Rows.inj (h : Rows p I) (small : I.words.length < 2 ^ 32) : Inj p (I.sym base dat) := fun i hi j hj e => by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 e); have := h i hi; have := h j hj
  simp only [BitVec.toNat_ofNat] at *
  rcases Nat.le_total i j with l | l <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  · have := h.mono i d hj; omega
  · have := h.mono j d hi; omega

theorem Walk.trans (a : Walk T row may σ τ) (b : Walk T row may τ υ) : Walk T row may σ υ := by
  induction a with
  | done => exact b
  | more a1 a2 a3 a4 a5 _ ih => exact .more a1 a2 a3 a4 a5 (ih b)
theorem walk_run {fs : List Need} (S : Simulates p I) (V : Rows p I) (L : Inj p (I.sym base dat)) {may : May} (M : ∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a)
    (l : I.loaded p T (I.sym base dat) base σ) (R : Rel T s σ) (F : ∀ f ∈ fs, Need.holds T σ f) : ∃ u, ∀ n s' es, run (envOf p (I.sym base dat)) n u s = some (s', es) → s'.rip.toNat < 2 ^ 55 →
      Compose.Inside p (I.sym base dat) (fun i => ∀ f ∈ needs (I.words.getD (I.pos.getD i 0) 0), f ∈ fs) es → Compose.Keeps may es →
      ∃ τ, Walk T (I.row p base) may σ τ ∧ Rel T s' τ ∧ I.loaded p T (I.sym base dat) base τ ∧ Same T σ τ := by
  obtain ⟨u, H⟩ := follow (runs (envOf p (I.sym base dat))) (Inv := fun s ρ => I.loaded p T (I.sym base dat) base ρ ∧ Rel T s ρ ∧ Same T σ ρ)
    (Ok := fun e => Compose.Inside p (I.sym base dat) (fun i => ∀ f ∈ needs (I.words.getD (I.pos.getD i 0) 0), f ∈ fs) [e] ∧ Compose.Keeps may [e]) (G := (·.toNat < 2 ^ 55))
    (R := fun ρ _ τ => Walk T (I.row p base) may ρ τ) (fun e ⟨i, _⟩ => by
      obtain ⟨j, x, c, _, z⟩ := i e (.head _)
      have := V j (List.getElem?_eq_some_iff.1 c).1; have := l.1
      rw [z]; simp [Image.sym]; simp at *; omega)
    (fun s ρ ⟨l, R, S0⟩ => by
      obtain ⟨u, H⟩ := S T base _ s ρ (envOf_loaded L) l R
      refine ⟨u 0, fun s1 e h1 nx ⟨i, k⟩ => ?_⟩
      obtain ⟨j, x, c, y, z⟩ := i e (.head _)
      have hj := (List.getElem?_eq_some_iff.1 c).1
      have al : Allowed T e := fun j hj => M _ _ (k e (.head _) j hj)
      obtain ⟨τ, r1, R1, S1, F1, -⟩ := H 1 s1 [e] (by simp only [run, h1]) nx (List.forall_mem_singleton.2 ⟨al, j, hj, z, fun f hf => Need.of_same S0 (F f (y f hf))⟩)
      replace F1 : Frame T e ρ τ := fun a h => F1 a (List.forall_mem_singleton.2 h)
      have cnt : sailCount (envOf p (I.sym base dat)) [e] = if x.mn = .a .b ∨ x.mn = .a .ret then 1 else I.pos.getD (j + 1) 0 - I.pos.getD j 0 := by
        have := V j hj
        simp only [sailCount, List.map, List.sum_cons, List.sum_nil, z]
        rw [show (envOf p (I.sym base dat)).code (I.sym base dat (.code j)) = _ from envOf_loaded L j x c]
        dsimp only; split; · rfl
        have : ((envOf p (I.sym base dat)).sym (.code (j + 1)) - I.sym base dat (.code j)).toNat = 4 * (I.pos.getD (j + 1) 0 - I.pos.getD j 0) := by
          simp only [envOf, Image.sym, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this, Nat.mul_div_cancel_left _ (show 0 < 4 by decide)]; rfl
      exact ⟨τ, ⟨l.frame al F1, R1, S0.trans S1⟩, .more ⟨j, x, c, R.pc.trans ((step_at h1).symm.trans z), cnt⟩ r1 R1.ok S1 (fun a ha => F1 a fun st j hj => ha _ (st ▸ k e (.head _) j hj)) .done⟩) ⟨l, R, .refl⟩
  refine ⟨u, fun n s' es r b i k => ?_⟩
  obtain ⟨τ, ⟨l', R', S'⟩, c⟩ := H n s' es r b fun e he => ⟨List.forall_mem_singleton.2 (i e he), List.forall_mem_singleton.2 (k e he)⟩
  refine ⟨τ, ?_, R', l', S'⟩
  clear r i k H l R F l' R' S'
  induction c with
  | nil => exact .done
  | cons x _ ih => exact x.trans ih

/-- The general lemma. -/
theorem takes (S : Simulates p I) (V : Rows p I) (L : Inj p (I.sym base dat)) : Takes p (I.sym base dat) (fun i => ∀ f ∈ needs (I.words.getD (I.pos.getD i 0) 0), f ∈ fs) (Ends p I base dat fs) :=
  fun _ _ _ G B _ _ l R F M => let ⟨u, H⟩ := walk_run S V L M l R F; let ⟨n, s', es, r, ⟨q, k⟩, i⟩ := G u; let ⟨τ, a, b, _⟩ := H n s' es r (B _ q).1 i k; ⟨τ, s', a, b, q⟩

def covered (K : Nat → Bool) (fs : List Need) : List Nat → Nat → Nat → List (BitVec 32) → Bool
  | [], _, _, _ => true
  | a :: ps, i, k, ws => k ≤ a && (!K i || (needs ((ws.drop (a - k)).headD 0)).all (· ∈ fs)) && covered K fs ps (i + 1) a (ws.drop (a - k))
theorem covered_ok (V : List (BitVec 32)) (h : covered K fs ps i k (V.drop k) = true) (j : Nat) (a) (e : ps[j]? = some a) (g : K (i + j) = true) : ∀ f ∈ needs (V.getD a 0), f ∈ fs := by
  induction ps generalizing i k j with
  | nil => simp at e
  | cons b ps ih =>
    simp only [covered, Bool.and_eq_true, decide_eq_true_eq, List.drop_drop] at h
    rw [show k + (b - k) = b by omega] at h
    cases j with
    | zero => cases e; simpa [show K i = true from g, List.getD] using h.1.2
    | succ j => exact ih h.2 j e (by rw [← g]; congr 1; omega)

theorem covered_at {k : Nat} (W : Rows p I) (f : covered k.testBit fs I.pos 0 0 I.words = true) (i) (hi : i < p.code.length) (g : k.testBit i = true) : ∀ f ∈ needs (I.words.getD (I.pos.getD i 0) 0), f ∈ fs := by
  have := W i hi
  cases pa : I.pos[i]? with
  | none => have : I.pos[i + 1]? = none := by simp at pa ⊢; omega
            simp_all
  | some a => simpa only [List.getD, pa, Option.getD_some] using covered_ok I.words f i a pa (by simpa using g)
theorem takes' {k : Nat} (S : Simulates p I) (W : Rows p I) (small : I.words.length < 2 ^ 32) (f : covered k.testBit fs I.pos 0 0 I.words = true) : Takes p (I.sym base dat) (k.testBit · = true) (Ends p I base dat fs) :=
  (takes S W (W.inj small)).mono fun i _ hx g => covered_at W f i (List.getElem?_eq_some_iff.1 hx).1 g

/-- For theorems on q, which is p with traps in some places. -/
theorem carries (k : Nat) (S : Simulates p I) (W : Rows p I) (small : I.words.length < 2 ^ 32) (s : subOk k.testBit q p = true) (f : covered k.testBit fs I.pos 0 0 I.words = true) (base dat) :
    Loaded (envOf q (I.sym base dat)) q ∧ Carries1 (envOf q (I.sym base dat)) (Ends p I base dat fs) := by
  have L : Inj p (I.sym base dat) := W.inj small
  exact ⟨envOf_loaded (L.sub s), (takes' S W small f).sub L (sub_of s)⟩

end SailArm
