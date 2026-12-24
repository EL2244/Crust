import Proof.Program.Lang
/-!
# From calls on words to calls on field elements

`lift` groups the words of a function into values, follows their magnitudes and refuses a call whose operands
the callee does not admit.  `lift_table` is its soundness.
-/
namespace HashToGroup.Program
open NistP Isa NistP.Shell NistP.Word

/-- A format of field elements in words. -/
structure Fmt (K : Type) where
  limbs : Nat
  len : Nat
  wideLen : Nat
  cls : Nat → List W → Prop
  fe : List W → K
  mono : ∀ {i j a}, cls i a → i ≤ j → cls j a
  pairLen : Nat
  cls2 : Nat → List W → Prop
  fst : List W → K
  snd : List W → K
  mono2 : ∀ {i j a}, cls2 i a → i ≤ j → cls2 j a

/-- Kinds of operands and results; the magnitudes of the results for admitted magnitudes of the operands. -/
structure Sig where
  ins : List Kind
  outs : List Kind
  mag : List Nat → Option (List Nat)

/-- All operands up to given magnitudes. -/
def upTo (i o : List Nat) (ms : List Nat) : Option (List Nat) :=
  if ms.length = i.length ∧ (ms.zip i).all (fun x => x.1 ≤ x.2) then some o else none

variable {K Key Cst : Type} [Zero K] (M : Fmt K)

def Fmt.width : Kind → Nat
  | .fe => M.limbs | .pair => M.pairLen | .mask => 1 | .num => 1 | .bytes => M.len | .wide => M.wideLen

def Fmt.holds : Kind → Nat → List W → Prop
  | .fe, m, l => M.cls m l
  | .pair, m, l => M.cls2 m l
  | .mask, _, l => word l 0 = 0 ∨ word l 0 = BitVec.allOnes 64
  | .num, m, l => 0 < (word l 0).toNat ∧ (word l 0).toNat ≤ m
  | _, _, l => IsBytes l

def Fmt.view : Kind → List W → Val K
  | .fe, l => .fe (M.fe l)
  | .pair, l => .pair (M.fst l) (M.snd l)
  | .mask, l => .mask (word l 0 == BitVec.allOnes 64)
  | .num, l => .num (word l 0).toNat
  | _, l => .str (l.map (·.setWidth 8))

def Fmt.Holds : List Kind → List Nat → List W → Nat → Prop
  | [], [], _, _ => True
  | k :: ks, m :: ms, x, o => M.holds k m (sub x o (M.width k)) ∧ Fmt.Holds ks ms x (o + M.width k)
  | _, _, _, _ => False

def Fmt.views : List Kind → List W → Nat → List (Val K)
  | [], _, _ => []
  | k :: ks, x, o => M.view k (sub x o (M.width k)) :: Fmt.views ks x (o + M.width k)

/-- The results have the magnitudes that the signature gives. -/
def Bounds (f : List W → List W) (s : Sig) : Prop :=
  ∀ x ms ms', M.Holds s.ins ms x 0 → s.mag ms = some ms' → M.Holds s.outs ms' (f x) 0

/-- What is seen of `f` on admitted operands. -/
def Seen (f : List W → List W) (s : Sig) : Rel K := fun xs ys =>
  ∃ x ms ms', M.Holds s.ins ms x 0 ∧ s.mag ms = some ms' ∧ xs = M.views s.ins x 0 ∧ ys = M.views s.outs (f x) 0

/-- What is seen of the function with a given key. -/
def seen (F : Calls) (info : List (Nat × Key × Sig)) (k : Key) : Rel K := fun xs ys =>
  ∃ i s, info.lookup i = some (k, s) ∧ Seen M (F.fn i) s xs ys

/-! ## The lifting -/

structure Reg where
  atoms : List Atom
  kind : Kind
  mag : Nat

def sameAtom : Atom → Atom → Bool
  | .n i, .n j => i == j
  | .c v, .c w => v.toNat == w.toNat
  | _, _ => false

def same : List Atom → List Atom → Bool
  | [], [] => true
  | a :: r, b :: s => sameAtom a b && same r s
  | _, _ => false

def findReg (k : Kind) (l : List Atom) : List Reg → Nat → Option (Nat × Nat)
  | [], _ => none
  | g :: r, i => if same g.atoms l && g.kind == k then some (i, g.mag) else findReg k l r (i + 1)

def findConst (l : List Atom) : List (Cst × List W) → Option Cst
  | [] => none
  | (c, v) :: r => if same (v.map .c) l then some c else findConst l r

def resolve (cs : List (Cst × List W)) (t : List Reg) (k : Kind) (l : List Atom) : Option (Ref Cst × Nat) :=
  match findReg k l t 0 with
  | some (i, m) => some (.r i, m)
  | none => match k, l with
    | .fe, l => (findConst l cs).map fun c => (.c c, 1)
    | .num, [.c v] => if 0 < v.toNat then some (.n v.toNat, v.toNat) else none
    | .mask, [.c v] => if v.toNat = 0 then some (.b false, 0) else if v.toNat = 2 ^ 64 - 1 then some (.b true, 0) else none
    | _, _ => none

/-- Splits a list of atoms by kinds and finds the value of each part. -/
def resolveAll (wd : Kind → Nat) (cs : List (Cst × List W)) (t : List Reg) :
    List Kind → List Atom → Option (List (Ref Cst) × List Nat)
  | [], [] => some ([], [])
  | [], _ => none
  | k :: ks, l =>
    if wd k ≤ l.length then
      (resolve cs t k (l.take (wd k))).bind fun a =>
        (resolveAll wd cs t ks (l.drop (wd k))).map fun b => (a.1 :: b.1, a.2 :: b.2)
    else none

def nodes : Nat → Nat → List Atom
  | _, 0 => []
  | i, n + 1 => .n i :: nodes (i + 1) n

/-- The registers for values that fill the nodes from `i` on. -/
def fresh (wd : Kind → Nat) : List Kind → List Nat → Nat → List Reg
  | k :: ks, m :: ms, i => ⟨nodes i (wd k), k, m⟩ :: fresh wd ks ms (i + wd k)
  | _, _, _ => []

def total (wd : Kind → Nat) (ks : List Kind) : Nat := (ks.map wd).sum

def liftBody (wd : Kind → Nat) (cs : List (Cst × List W)) (info : List (Nat × Key × Sig)) :
    List Stmt → Nat → List Reg → Option (List (Call Key Cst) × List Reg)
  | [], _, t => some ([], t)
  | .app f args n :: r, i, t =>
    (info.lookup f).bind fun e => (resolveAll wd cs t e.2.ins args).bind fun a => (e.2.mag a.2).bind fun ms =>
      if n = total wd e.2.outs ∧ ms.length = e.2.outs.length then
        (liftBody wd cs info r (i + n) (t ++ fresh wd e.2.outs ms i)).map fun b =>
          (⟨e.1, a.1, e.2.outs.length⟩ :: b.1, b.2)
      else none
  | _, _, _ => none

/-- The program of `f` and the magnitudes of its results, for operands of the kinds `ins` and magnitudes `mi`. -/
def lift (wd : Kind → Nat) (cs : List (Cst × List W)) (info : List (Nat × Key × Sig)) (f : Fn)
    (ins outs : List Kind) (mi : List Nat) : Option (Prog Key Cst × List Nat) :=
  if f.nIn = total wd ins ∧ mi.length = ins.length ∧ wfBody f.nIn f.body then
    (liftBody wd cs info f.body f.nIn (fresh wd ins mi 0)).bind fun b =>
      (resolveAll wd cs b.2 outs f.outs).map fun o => (⟨ins.length, b.1, o.1⟩, o.2)
  else none

/-! ## Soundness -/

theorem sameAtom_eq {a b : Atom} (h : sameAtom a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameAtom, BitVec.toNat_inj]

theorem same_eq : ∀ {a b : List Atom}, same a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [same, Bool.and_eq_true] at h
    rw [sameAtom_eq h.1, same_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [same] at h

variable (σ : Nat → W)

/-- The registers have their magnitudes. -/
def Good (t : List Reg) : Prop := ∀ g ∈ t, M.holds g.kind g.mag (g.atoms.map (·.eval σ))

/-- `ρ` holds the values of the registers. -/
def Agrees (ρ : Nat → Val K) (t : List Reg) : Prop :=
  ∀ i g, t[i]? = some g → ρ i = M.view g.kind (g.atoms.map (·.eval σ))

/-- The constants are tight and have their values. -/
def ConstsOk (κ : Cst → K) (cs : List (Cst × List W)) : Prop := ∀ e ∈ cs, M.cls 1 e.2 ∧ κ e.1 = M.fe e.2

variable {M σ} {κ : Cst → K} {cs : List (Cst × List W)} {ρ : Nat → Val K}

theorem findReg_sound {k l} : ∀ {t : List Reg} {j i m}, findReg k l t j = some (i, m) →
    ∃ g, j ≤ i ∧ t[i - j]? = some g ∧ g.atoms = l ∧ g.kind = k ∧ g.mag = m
  | [], _, _, _, h => by simp [findReg] at h
  | g :: r, j, i, m, h => by
    rw [findReg] at h
    split at h
    · rename_i e
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨rfl, rfl⟩ := by simpa using h
      exact ⟨g, Nat.le_refl _, by simp, same_eq e.1, e.2, rfl⟩
    · obtain ⟨g', a, b, c⟩ := findReg_sound h
      exact ⟨g', by omega, by rw [show i - j = (i - (j + 1)) + 1 by omega]; simpa using b, c⟩

theorem findConst_sound {l c} : ∀ {cs : List (Cst × List W)}, findConst l cs = some c → ∃ v, (c, v) ∈ cs ∧ l = v.map .c
  | [], h => by simp [findConst] at h
  | (c', v) :: r, h => by
    rw [findConst] at h
    split at h
    · rename_i e
      obtain rfl := by simpa using h
      exact ⟨v, by simp, (same_eq e).symm⟩
    · obtain ⟨v', a, b⟩ := findConst_sound h
      exact ⟨v', by simp [a], b⟩

theorem resolve_sound {t t' : List Reg} {k l a} (h : resolve cs t k l = some a) (hc : ConstsOk M κ cs)
    (hg : Good M σ t) (ha : Agrees M σ ρ (t ++ t')) :
    M.holds k a.2 (l.map (·.eval σ)) ∧ a.1.eval κ ρ = M.view k (l.map (·.eval σ)) := by
  unfold resolve at h
  split at h
  · rename_i i m e
    obtain ⟨g, -, b, rfl, rfl, rfl⟩ := findReg_sound e
    obtain rfl := Option.some.inj h
    refine ⟨hg g (List.mem_of_getElem? b), ha i g ?_⟩
    rw [Nat.sub_zero] at b
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1, b]
  · split at h
    · obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨v, hv, rfl⟩ := findConst_sound e
      have : (v.map Atom.c).map (·.eval σ) = v := by simp [Function.comp_def, Atom.eval]
      rw [this]
      exact ⟨(hc _ hv).1, congrArg Val.fe (hc _ hv).2⟩
    · split at h
      · obtain rfl := Option.some.inj h
        exact ⟨⟨‹_›, Nat.le_refl _⟩, rfl⟩
      · cases h
    · rename_i v _
      split at h
      · obtain rfl := Option.some.inj h
        obtain rfl : v = 0 := BitVec.eq_of_toNat_eq ‹_›
        exact ⟨.inl rfl, congrArg Val.mask (by simp [word, Atom.eval])⟩
      · split at h
        · obtain rfl := Option.some.inj h
          obtain rfl : v = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq ‹_›
          exact ⟨.inr rfl, congrArg Val.mask (by simp [word, Atom.eval])⟩
        · cases h
    · cases h

theorem sub_append (p l : List W) (n : Nat) (h : n ≤ l.length) : sub (p ++ l) p.length n = l.take n := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    have := seg_getD (σ := fun j => (p ++ l).getD j 0) (o := p.length) hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)] at this
    simp only [Option.getD_some] at this
    simp only [sub]
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem (show i < l.length by omega)]

theorem resolveAll_sound {t t' : List Reg} (hc : ConstsOk M κ cs) (hg : Good M σ t) (ha : Agrees M σ ρ (t ++ t')) :
    ∀ {ks : List Kind} {l : List Atom} {a} (p : List W), resolveAll M.width cs t ks l = some a →
      M.Holds ks a.2 (p ++ l.map (·.eval σ)) p.length ∧
      a.1.map (Ref.eval κ ρ) = M.views ks (p ++ l.map (·.eval σ)) p.length
  | [], [], _, _, h => by obtain rfl := Option.some.inj h; exact ⟨trivial, rfl⟩
  | [], _ :: _, _, _, h => by simp [resolveAll] at h
  | k :: ks, l, a, p, h => by
    rw [resolveAll] at h
    split at h
    · rename_i hl
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := resolve_sound hx hc hg ha
      have h2 := resolveAll_sound hc hg ha (p ++ (l.take (M.width k)).map (·.eval σ)) hy
      rw [List.append_assoc, ← List.map_append, List.take_append_drop, List.length_append, List.length_map,
        List.length_take, Nat.min_eq_left hl] at h2
      simp only [Fmt.Holds, Fmt.views, List.map_cons]
      rw [sub_append p _ _ (by simpa using hl), ← List.map_take]
      exact ⟨⟨h1.1, h2.1⟩, by rw [h1.2, h2.2]⟩
    · cases h

theorem nodes_eval : ∀ n i, (nodes i n).map (·.eval σ) = seg σ i n
  | 0, _ => rfl
  | n + 1, i => congrArg (σ i :: ·) (nodes_eval n (i + 1))

/-- Values that fill the nodes from `i + o` on. -/
theorem fresh_sound {y : List W} {i n : Nat} (hy : ∀ o k, o + k ≤ n → sub y o k = seg σ (i + o) k) :
    ∀ {ks : List Kind} {ms : List Nat} (o : Nat) (t t' : List Reg), o + total M.width ks ≤ n → ms.length = ks.length →
      (M.Holds ks ms y o → Good M σ (fresh M.width ks ms (i + o))) ∧ (fresh M.width ks ms (i + o)).length = ks.length ∧
      (Agrees M σ ρ (t ++ fresh M.width ks ms (i + o) ++ t') → regs ρ t.length ks.length = M.views ks y o)
  | [], [], _, _, _, _, _ => ⟨fun _ _ h => by simp [fresh] at h, rfl, fun _ => rfl⟩
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | k :: ks, m :: ms, o, t, t', hn, hl => by
    simp only [total, List.map_cons, List.sum_cons] at hn
    have ih := fresh_sound hy (ks := ks) (ms := ms) (o + M.width k) (t ++ [⟨nodes (i + o) (M.width k), k, m⟩]) t'
      (by simp only [total]; omega) (by simpa using hl)
    have e := hy o (M.width k) (by omega)
    rw [← Nat.add_assoc] at ih
    refine ⟨fun h g hg => ?_, by simp [fresh, ih.2.1], fun h => ?_⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · rw [nodes_eval, ← e]; exact h.1
      · exact ih.1 h.2 g hg
    · simp only [List.length_cons, regs, Fmt.views]
      rw [h t.length ⟨nodes (i + o) (M.width k), k, m⟩ (by simp [fresh]), nodes_eval, e]
      have := ih.2.2 (by simpa [fresh] using h)
      rw [List.length_append] at this
      exact congrArg _ this

variable {F : Calls} {info : List (Nat × Key × Sig)}

theorem liftBody_sound (hc : ConstsOk M κ cs) :
    ∀ {l : List Stmt} {i : Nat} {t : List Reg} {b}, liftBody M.width cs info l i t = some b → Isa.Sat F σ i l →
      (∀ f args n, .app f args n ∈ l → ∀ e, info.lookup f = some e → Bounds M (F.fn f) e.2) → Good M σ t →
      Good M σ b.2 ∧ ∃ t', b.2 = t ++ t' ∧ ∀ ρ, Agrees M σ ρ b.2 → Sat (seen M F info) κ ρ t.length b.1
  | [], _, t, _, h, _, _, hg => by
    obtain rfl := Option.some.inj h
    exact ⟨hg, [], by simp, fun _ _ => trivial⟩
  | .app f args n :: r, i, t, b, h, hs, hb, hg => by
    rw [liftBody] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ms, hm, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hn
      obtain ⟨c, hc', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hr, hs⟩ := sat_app hs
      have hin := fun ρ t' (x : Agrees M σ ρ (t ++ t')) => resolveAll_sound hc hg x [] ha
      simp only [List.nil_append, List.length_nil] at hin
      have h0 := (hin (fun j => ((t[j]?).map fun g => M.view g.kind (g.atoms.map (·.eval σ))).getD (.num 0)) []
        (fun j g x => by rw [List.append_nil] at x; simp [x])).1
      have hout := hb f args n (by simp) e he _ _ _ h0 hm
      have hf := fun ρ t' => fresh_sound (M := M) (ρ := ρ) (ks := e.2.outs) (ms := ms) (fun o k x => hr.part o k x) 0 t t'
        (by omega) hn.2
      simp only [Nat.add_zero] at hf
      obtain ⟨g', t', e', s'⟩ := liftBody_sound hc hc' hs (fun f a n x => hb f a n (by simp [x]))
        (fun g x => (List.mem_append.1 x).elim (hg g) ((hf (fun _ => .num 0) []).1 hout g))
      refine ⟨g', fresh M.width e.2.outs ms i ++ t', by simp [e'], fun ρ x => ⟨?_, ?_⟩⟩
      · refine ⟨f, e.2, he, _, _, _, h0, hm, (hin ρ _ (by rwa [e', List.append_assoc] at x)).2, ?_⟩
        exact (hf ρ t').2.2 (by rwa [e'] at x)
      · have := s' ρ x
        rwa [List.length_append, (hf ρ t').2.1] at this
    · cases h
  | .op .. :: _, _, _, _, h, _, _, _ | .cat .. :: _, _, _, _, h, _, _, _ | .sel .. :: _, _, _, _, h, _, _, _
  | .assert .. :: _, _, _, _, h, _, _, _ => by simp [liftBody] at h

theorem holds_mono {x : List W} : ∀ {ks : List Kind} {ms mi : List Nat} {o : Nat}, M.Holds ks ms x o →
    ms.length = mi.length → (ms.zip mi).all (fun x => x.1 ≤ x.2) = true → M.Holds ks mi x o
  | [], [], [], _, _, _, _ => trivial
  | k :: ks, m :: ms, j :: mi, o, h, hl, hm => by
    simp only [List.all_cons, Bool.and_eq_true, List.zip_cons_cons, decide_eq_true_eq] at hm
    refine ⟨?_, holds_mono h.2 (by simpa using hl) hm.2⟩
    cases k with
    | fe => exact M.mono h.1 hm.1
    | pair => exact M.mono2 h.1 hm.1
    | num => exact ⟨h.1.1, Nat.le_trans h.1.2 hm.1⟩
    | _ => exact h.1
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ => by simp at h

theorem lift_sound {f : Fn} {ins outs mi mo P} (hc : ConstsOk M κ cs)
    (h : lift M.width cs info f ins outs mi = some (P, mo))
    (hb : ∀ g args n, .app g args n ∈ f.body → ∀ e, info.lookup g = some e → Bounds M (F.fn g) e.2) :
    Bounds M (f.eval F) ⟨ins, outs, upTo mi mo⟩ ∧
      ∀ xs ys, Seen M (f.eval F) ⟨ins, outs, upTo mi mo⟩ xs ys → P.Does (seen M F info) κ xs ys := by
  rw [lift] at h
  split at h
  case isFalse => cases h
  rename_i hw
  obtain ⟨b, hb', h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have key : ∀ x ms ms', M.Holds ins ms x 0 → upTo mi o.2 ms = some ms' → M.Holds outs ms' (f.eval F x) 0 ∧
      Prog.Does ⟨ins.length, b.1, o.1⟩ (seen M F info) κ (M.views ins x 0) (M.views outs (f.eval F x) 0) := by
    intro x ms ms' hx hm
    rw [upTo] at hm
    split at hm
    case isFalse => cases hm
    rename_i hle
    obtain rfl := Option.some.inj hm
    have hf := fun ρ t' => fresh_sound (M := M) (σ := f.nodes F.fn x) (ρ := ρ) (ks := ins) (ms := mi) (y := x) (i := 0) (n := f.nIn)
      (fun o k h => seg_congr fun j hj => by rw [Nat.zero_add, Fn.nodes_in F f x _ (by omega)]) 0 [] t' (by omega) hw.2.1
    obtain ⟨g', t', e', s'⟩ := liftBody_sound (σ := f.nodes F.fn x) hc hb' (Fn.nodes_sat F f x hw.2.2) hb
      ((hf (fun _ => .num 0) []).1 (holds_mono hx hle.1 hle.2))
    let ρ : Nat → Val K := fun j => ((b.2[j]?).map fun g => M.view g.kind (g.atoms.map (·.eval (f.nodes F.fn x)))).getD (.num 0)
    have ha : Agrees M (f.nodes F.fn x) ρ b.2 := fun j g x => by simp [ρ, x]
    have := resolveAll_sound (t' := []) hc g' (by rwa [List.append_nil]) [] ho
    refine ⟨this.1, ρ, ((hf ρ t').2.2 (by rwa [e'] at ha)).symm, this.2.symm, ?_⟩
    have s := s' ρ ha
    rwa [(hf ρ t').2.1] at s
  exact ⟨fun x ms ms' a b => (key x ms ms' a b).1, fun _ _ ⟨x, ms, ms', a, b, c, d⟩ => c ▸ d ▸ (key x ms ms' a b).2⟩

/-- A function of the table with its kinds, magnitudes and program. -/
structure Entry (Key Cst : Type) where
  id : Nat
  key : Key
  ins : List Kind
  outs : List Kind
  mi : List Nat
  mo : List Nat
  prog : Prog Key Cst

def Entry.sig (e : Entry Key Cst) : Nat × Key × Sig := (e.id, e.key, ⟨e.ins, e.outs, upTo e.mi e.mo⟩)

variable [DecidableEq Key] [DecidableEq Cst]

def Entry.check (wd : Kind → Nat) (cs : List (Cst × List W)) (info : List (Nat × Key × Sig)) (t : Table)
    (e : Entry Key Cst) : Bool :=
  match t[e.id]? with
  | some (some f) => callsBelow e.id f.body && lift wd cs info f e.ins e.outs e.mi == some (e.prog, e.mo)
  | _ => false

theorem mem_of_lookup {β : Type} {i : Nat} {b : β} : ∀ {l : List (Nat × β)}, l.lookup i = some b → (i, b) ∈ l
  | [], h => by simp at h
  | (j, c) :: r, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      rw [eq_of_beq e, Option.some.inj h]; simp
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem eq_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by simp at h
  | c :: r, n, a, b, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at n
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · exact (n.1 b hb (by rw [← e, ha])).elim
    · exact (n.1 a ha (by rw [e, hb])).elim
    · exact eq_of_nodup n.2 ha hb e

/-- If the primitive functions keep their bounds and every entry passes the check, then all keep their bounds, and
the entries do what their programs do. -/
theorem lift_table {t : Table} {prims : List (Nat × Key × Sig)} {es : List (Entry Key Cst)} (I : Implements F t)
    (hc : ConstsOk M κ cs) (hp : ∀ e ∈ prims, Bounds M (F.fn e.1) e.2.2)
    (hn : ((prims ++ es.map (·.sig)).map (·.2.1)).Nodup)
    (h : es.all (·.check M.width cs (prims ++ es.map (·.sig)) t) = true) :
    (∀ e ∈ prims ++ es.map (·.sig), Bounds M (F.fn e.1) e.2.2) ∧
      Unfolds (seen M F (prims ++ es.map (·.sig))) κ (es.map fun e => (e.key, e.prog)) := by
  have step : ∀ e ∈ es, (∀ x ∈ prims ++ es.map (·.sig), x.1 < e.id → Bounds M (F.fn x.1) x.2.2) →
      Bounds M (F.fn e.id) e.sig.2.2 ∧ ∀ xs ys, Seen M (F.fn e.id) e.sig.2.2 xs ys →
        e.prog.Does (seen M F (prims ++ es.map (·.sig))) κ xs ys := by
    intro e he ih
    have c := List.all_eq_true.1 h e he
    unfold Entry.check at c
    split at c
    · rename_i f hf
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      rw [show F.fn e.id = f.eval F from funext fun x => (I _ f hf x).1]
      exact lift_sound hc c.2 fun g a n hg x hx =>
        ih (g, x) (mem_of_lookup hx) (by simpa using List.all_eq_true.1 c.1 _ hg)
    · cases c
  have all : ∀ n, ∀ x ∈ prims ++ es.map (·.sig), x.1 = n → Bounds M (F.fn x.1) x.2.2 := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro x hx e
      rcases List.mem_append.1 hx with hx | hx
      · exact hp x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (step y hy fun z hz l => ih z.1 (e ▸ l) z hz rfl).1
  refine ⟨fun x hx => all _ x hx rfl, fun x hx xs ys ⟨i, s, hi, hs⟩ => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  have := eq_of_nodup hn (mem_of_lookup hi) (List.mem_append_right _ (List.mem_map_of_mem he)) rfl
  obtain ⟨rfl, -, rfl⟩ : i = e.id ∧ e.key = e.key ∧ s = e.sig.2.2 := by simpa [Entry.sig] using this
  exact (step e he fun z hz _ => all _ z hz rfl).2 xs ys hs

end HashToGroup.Program
