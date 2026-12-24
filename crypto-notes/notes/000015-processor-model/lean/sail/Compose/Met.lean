import Compose.Core
import Isa.RealizableSound
/-! # Premises can be met in the first 4 MB: code and data below 2^21, the other regions above -/
namespace Compose
open Isa Isa.Core Isa.Sym Isa.Witness

def place (p : Program) (c : Contract) (dat : List Nat) (b : Nat) : Nat := if b < p.data.length then dat.getD b 0 else 2 ^ 21 + 2 ^ 18 * (b - p.data.length) + residue p.data.length c.aligns b
def small (p : Program) (c : Contract) (dat : List Nat) (top : Nat) : Bool :=
  p.data.zipIdx.all (fun x => dat.getD x.2 0 % x.1.align == 0 && top ≤ dat.getD x.2 0 && dat.getD x.2 0 + x.1.size ≤ 2 ^ 21 &&
    p.data.zipIdx.all fun y => x.2 == y.2 || dat.getD x.2 0 + x.1.size ≤ dat.getD y.2 0 || dat.getD y.2 0 + y.1.size ≤ dat.getD x.2 0) && top ≤ 2 ^ 21 &&
  c.regions.all (fun r => p.data.length ≤ r.base && r.base < p.data.length + 8 && residue p.data.length c.aligns r.base + r.hi ≤ 2 ^ 18) &&
  c.aligns.all (fun a => p.data.length ≤ a.1 && a.1 < p.data.length + 8 && 2 ^ 18 % a.2.1 == 0 && residue p.data.length c.aligns a.1 % a.2.1 == a.2.2) &&
  (c.pre.map (·.1)).all (fun | .cell b _ => p.data.length ≤ b | .reg _ => true) && distinct ((c.pre.map (·.1)).map (·.key)) .empty
def Low (may : May) : Prop := ∀ st a, may st a → a.toNat < 2 ^ 22 ∧ (st = true → 2 ^ 21 ≤ a.toNat)

theorem small_met {p : Program} {c : Contract} (h : small p c dat top = true) (S : ∀ j, sym (.data j) = .ofNat 64 (dat.getD j 0)) :
    let β b := BitVec.ofNat 64 (place p c dat b)
    Layout (bare sym) p c β ∧ Low (bytes (Event.Safe β (c.all p))) ∧ ∀ x (code : Mem), ∃ s, c.Pre (bare sym) p β x s ∧ (∀ a : W, a.toNat < top → s.mem a = code a) ∧
      ∀ l, s.reg l = wordOf (bare sym) β x ((c.pre.lookup (.reg l)).getD .any) := by
  intro β
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hD, ht⟩, hr⟩, ha⟩, hp⟩, hn⟩ := h
  have data j d (e : p.data[j]? = some d) := hD (d, j) (List.mem_zipIdx_iff_getElem?.2 e)
  have lt j d (e : p.data[j]? = some d) : j < p.data.length := (List.getElem?_eq_some_iff.1 e).1
  have low j d (e : p.data[j]? = some d) : (β j).toNat = dat.getD j 0 := by have := data j d e; simp only [β, place, if_pos (lt j d e), BitVec.toNat_ofNat] at *; omega
  have high b (h1 : p.data.length ≤ b) (h2 : b < p.data.length + 8) : (β b).toNat = 2 ^ 21 + 2 ^ 18 * (b - p.data.length) + residue p.data.length c.aligns b := by
    have := residue_lt p.data.length c.aligns b; simp only [β, place, if_neg (Nat.not_lt.2 h1), BitVec.toNat_ofNat]; omega
  have all r (m : r ∈ c.all p) : (r.w = false ∧ (β r.base).toNat + r.hi ≤ 2 ^ 21 ∧ r.base < p.data.length) ∨ r ∈ c.regions := (List.mem_append.1 m).imp_left fun m => by
    obtain ⟨i, d, e, rfl⟩ := Sym.dataRegions_mem m
    have := data i d e; have := low i d e; have := lt i d e
    simp only [Nat.zero_add] at *; exact ⟨trivial, by omega, by omega⟩
  refine ⟨⟨fun j d e => ⟨by show _ = sym _; simp only [S, β, place, if_pos (lt j d e)], by rw [low j d e]; exact (data j d e).1.1.1⟩, fun r m => ?_, fun a m => ?_, fun r m r' m' w ne => ?_⟩, fun st a h => ?_, fun x code => ?_⟩
  · rcases all r m with h | h
    · omega
    · have := hr r h; have := high r.base this.1.1 this.1.2; omega
  · obtain ⟨⟨⟨a1, a0⟩, a2⟩, a3⟩ := ha a m
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero a2
    rw [high _ a1 a0, show 2 ^ 21 + 2 ^ 18 * (a.1 - p.data.length) = 2 ^ 18 * (8 + (a.1 - p.data.length)) by omega, ht, Nat.mul_assoc, Nat.mul_add_mod, a3]
  · have h := (all r m).resolve_left fun h => by simp [h.1] at w
    have := hr r h; have := high r.base this.1.1 this.1.2
    rcases all r' m' with h | h
    · omega
    · have := hr r' h; have := high r'.base this.1.1 this.1.2; omega
  · obtain z | ⟨r, m, o, a1, a2, a3, w⟩ := h
    · cases z
    have a3 := congrArg BitVec.toNat a3
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at a2 a3 w
    rcases all r m with h | h
    · exact ⟨by omega, fun e => by simp [w e] at h⟩
    · have := hr r h; have := high r.base this.1.1 this.1.2; omega
  let val (pl : Place) : W := wordOf (bare sym) β x ((c.pre.lookup pl).getD .any)
  let mem : Mem := fun a => if 2 ^ 21 ≤ a.toNat then
      let b := p.data.length + (a.toNat - 2 ^ 21) / 2 ^ 18; let o := a.toNat - (β b).toNat; byteOf [val (.cell b (o / 8))] (o % 8)
    else match p.data.zipIdx.find? fun y => dat.getD y.2 0 ≤ a.toNat && a.toNat < dat.getD y.2 0 + y.1.size with
      | some y => byteOf y.1.words (a.toNat - dat.getD y.2 0) | none => code a
  refine ⟨⟨fun l => val (.reg l), mem, sym (.code c.entry)⟩, ⟨rfl, fun j d e o ho => ?_, fun e m => ?_⟩, fun a l => ?_, fun _ => rfl⟩
  · have k := data j d e; have := low j d e
    have t : (addr β j o).toNat = dat.getD j 0 + o := by simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp only at k; omega
    simp only [mem, t]; rw [if_neg (by dsimp only at k; omega)]
    split <;> rename_i q
    · rename_i y
      have q1 := List.find?_some q; have q2 := k.2 y (List.mem_of_find?_eq_some q); have q3 := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some q)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at q1 q2
      have : j = y.2 := by omega
      subst this; rw [e] at q3; cases q3; congr 1; omega
    · have := List.find?_eq_none.1 q (d, j) (List.mem_zipIdx_iff_getElem?.2 e); simp at this; omega
  · have look := lookup_of_distinct (distinct_spec hn).2 m
    obtain ⟨pl, v⟩ := e
    cases pl with
    | reg l => show v.Is _ _ x [] (val (.reg l)); simp only [val, look]; exact wordOf_is ..
    | cell b k =>
      refine ⟨_, wordOf_is _ _ x v, fun r mr j hj has => ?_⟩
      have nb : p.data.length ≤ b := by simpa using hp _ (List.mem_map_of_mem m)
      obtain ⟨rfl, -, lt⟩ := has
      have s := hr r ((all r mr).resolve_left (by omega)); have := high r.base s.1.1 s.1.2
      have t : (addr β r.base (8 * k + j)).toNat = (β r.base).toNat + (8 * k + j) := by simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [mem, t]; rw [if_pos (by omega), show p.data.length + ((β r.base).toNat + (8 * k + j) - 2 ^ 21) / 2 ^ 18 = r.base by omega, Nat.add_sub_cancel_left,
        show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]; simp only [val, look]; rfl
  · simp only [mem]; rw [if_neg (by omega)]
    split <;> rename_i q
    · rename_i y
      have q1 := List.find?_some q; have := hD y (List.mem_of_find?_eq_some q)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at q1; omega
    · rfl
/-- The premises of ValidOn and of the processor can hold together, for all inputs that return to an address with Away; input k (MXCSR, where the contract has it) is below 2^16. -/
def Met (Ready : State → May → Prop) (Away : W → Prop) (sym : Sym → W) (p : Program) (c : Contract) (k : Nat) : Prop :=
  ∃ β, Layout (bare sym) p c β ∧ ∃ i, c.exit = .inp i ∧ ∀ x : List W, Away (x.getD i 0) → (x.getD k 0).toNat < 2 ^ 16 →
    ∃ s, c.Pre (bare sym) p β x s ∧ Ready s (bytes (Event.Safe β (c.all p))) ∧ ∀ y t, c.Post (bare sym) p β x y s t → Away t.rip

def bounded (k : Nat) (l : List (Loc × Nat)) (c : Contract) : Bool := l.all fun e => match c.pre.lookup (.reg e.1) with
  | none => 0 < e.2 | some (.c v) => v.toNat < e.2 | some (.inp i) => i == k && 2 ^ 16 ≤ e.2 | _ => false
/-- What a processor asks of a first state in the first 4 MB -/
def Admits (Ready : State → May → Prop) (top : Nat) (code : Mem) (l : List (Loc × Nat)) : Prop :=
  ∀ s may, Low may → (∀ a : W, a.toNat < top → s.mem a = code a) → (∀ e ∈ l, (s.reg e.1).toNat < e.2) → Ready s may
theorem met {c c' : Contract} (R : Admits Ready top code l) (h : (small p c' dat top && bounded k l c') = true) (S : ∀ j, sym (.data j) = .ofNat 64 (dat.getD j 0))
    (e : c.regions = c'.regions ∧ c.aligns = c'.aligns ∧ c.pre = c'.pre) (x : c.exit = .inp i) : Met Ready Away sym p c k := by
  rw [Bool.and_eq_true] at h
  have h1 : small p c dat top = true := by simpa only [small, e.1, e.2.1, e.2.2] using h.1
  have h2 : bounded k l c = true := by simpa only [bounded, e.2.2] using h.2
  obtain ⟨a, b, d⟩ := small_met h1 S
  refine ⟨_, a, i, x, fun z w m => ?_⟩
  obtain ⟨s, P, M, G⟩ := d z code
  refine ⟨s, P, R s _ b M fun e he => ?_, fun y t q => by have := q.1; rw [x] at this; exact (show t.rip = _ from this) ▸ w⟩
  have := List.all_eq_true.1 h2 e he
  rw [G]; split at this <;> rename_i q
  · rw [q]; exact of_decide_eq_true this
  · rw [q]; exact of_decide_eq_true this
  · rw [q]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this; exact this.1 ▸ Nat.lt_of_lt_of_le m this.2
  · cases this
theorem met_all {cs : List Contract} (R : Admits Ready top code l) (S : ∀ j, sym (.data j) = .ofNat 64 (dat.getD j 0))
    (h : cs.all (fun c => small p c dat top && bounded k l c && (c.exit matches .inp _)) = true) : ∀ c ∈ cs, ∀ e, Met Ready Away sym p { c with entry := e } k := fun c m e => by
  have := List.all_eq_true.1 h c m
  rw [Bool.and_eq_true] at this
  obtain ⟨a, b⟩ := this
  cases x : c.exit <;> rw [x] at b <;> first | exact met R a S ⟨rfl, rfl, rfl⟩ rfl | cases b

end Compose
