import Isa.A64.AbiCheck
import Isa.AbiLemmas
import Isa.Sym.Bytes
/-! # Soundness of `A64.abiCheck` (the x86 proof, `AbiLayout.lean` and `AbiSound.lean`, for this standard) -/
namespace Isa.A64
open Isa Core X86 Abi

/-! ## The layout of a call -/

def beta (env : Env) (nD S : Nat) (ad : List W) (j : Nat) : W :=
  if j < nD then env.sym (.data j) else if j = nD then ad.getD 0 0 - BitVec.ofNat 64 S else ad.getD (j - nD) 0

theorem lt_of_getElem? {α} {l : List α} {i a} (h : l[i]? = some a) : i < l.length := by
  rcases Nat.lt_or_ge i l.length with h' | h'
  · exact h'
  · simp [List.getElem?_eq_none h'] at h

theorem beta_data {env nD S ad j} (h : j < nD) : beta env nD S ad j = env.sym (.data j) := by simp [beta, h]

theorem mem_dataRegions {l : List Data} {k : Nat} {r : Region} (h : r ∈ dataRegions k l) :
    ∃ j d, l[j]? = some d ∧ r = ⟨k + j, 0, d.size, false⟩ := by
  induction l generalizing k with
  | nil => simp [dataRegions] at h
  | cons d t ih =>
    simp only [dataRegions, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, d, rfl, rfl⟩
    · obtain ⟨j, d', h1, rfl⟩ := ih h
      exact ⟨j + 1, d', by simpa using h1, by simp; omega⟩

theorem dataRegions_mem {l : List Data} {k j : Nat} {d : Data} (h : l[j]? = some d) :
    (⟨k + j, 0, d.size, false⟩ : Region) ∈ dataRegions k l := by
  induction l generalizing k j with
  | nil => simp at h
  | cons e t ih =>
    cases j with
    | zero => simp at h; subst h; simp [dataRegions]
    | succ j =>
      simp at h
      have := ih (k := k + 1) h
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simp [dataRegions, this]

theorem mem_argRegions {g : Sig} {nD keep r} : r ∈ g.argRegions nD keep ↔
    ∃ i a, g.args[i]? = some a ∧ keep a = true ∧ r = ⟨nD + 1 + i, 0, a.size, a.out⟩ := by
  simp only [Sig.argRegions, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨a, i⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨i, a, h1, h2, rfl⟩
  · rintro ⟨i, a, h1, h2, rfl⟩; exact ⟨(a, i), ⟨h1, h2⟩, rfl⟩

theorem addr_toNat {β : Nat → W} {b o n : Nat} (h : (β b).toNat + n ≤ 2 ^ 64) (ho : o < n) :
    (addr β b o).toNat = (β b).toNat + o := by
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A byte of a region whose cell is not among the results keeps its value. -/
theorem frame {env p c β x y s s'} (hl : Layout env p c β) (hp : Contract.Post env p c β x y s s')
    {r : Region} (hr : r ∈ c.all p) {b o : Nat} (hh : r.Has b o) (hn : ∀ v, (Place.cell b (o / 8), v) ∉ c.post) :
    s'.mem (addr β b o) = s.mem (addr β b o) := by
  rcases hp.mem (addr β b o) with h | ⟨r', hr', hw, o', hh', he, v, hv⟩
  · exact h
  · exfalso
    have hr'' : r' ∈ c.all p := List.mem_append_right _ hr'
    obtain ⟨rfl, h2, h3⟩ := hh
    obtain ⟨_, h5, h6⟩ := hh'
    have e := congrArg BitVec.toNat he
    rw [addr_toNat (hl.nowrap r hr) h3, addr_toNat (hl.nowrap r' hr'') h6] at e
    by_cases hb : r'.base = r.base
    · rw [hb] at e hv
      have : o = o' := by omega
      subst this; exact hn v hv
    · have := hl.sep r' hr'' r hr hw hb; omega

/-! ## The places of this standard -/

def sz (g : Sig) (nD b : Nat) : Nat := if b = nD then g.stack else ((g.args[b - (nD + 1)]?).getD default).size

def read (g : Sig) (nD : Nat) (β : Nat → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => s.mem.word (β b) (sz g nD b) k

theorem beta_stack {env nD} (g : Sig) (reg) : beta env nD g.stack (addrs g reg) nD = floor g reg := by
  simp [beta, addrs, floor]

theorem beta_arg {env nD} (g : Sig) (reg) {i} (h : i < g.args.length) :
    beta env nD g.stack (addrs g reg) (nD + 1 + i) = reg (argReg i) := by
  have h1 : ¬ (nD + 1 + i < nD) := by omega
  have h2 : ¬ (nD + 1 + i = nD) := by omega
  have h3 : nD + 1 + i - nD = i + 1 := by omega
  simp [beta, addrs, h1, h2, h3, h]

def Canon (g : Sig) (p : Program) (keep : Arg → Bool) (c : Contract) : Prop :=
  c.regions = stackRegions g p.data.length ++ g.argRegions p.data.length keep

theorem Canon.cases {g p keep c} (h : Canon g p keep c) {r : Region} (hr : r ∈ c.regions) :
    r = ⟨p.data.length, 0, g.stack, true⟩ ∨
    ∃ i a, g.args[i]? = some a ∧ keep a = true ∧ r = ⟨p.data.length + 1 + i, 0, a.size, a.out⟩ := by
  rw [h, List.mem_append, mem_argRegions] at hr
  simp only [stackRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h <;> simp [h]

theorem Canon.casesAll {g p keep c} (h : Canon g p keep c) {r : Region} (hr : r ∈ c.all p) :
    (∃ j d, p.data[j]? = some d ∧ r = ⟨j, 0, d.size, false⟩) ∨ r = ⟨p.data.length, 0, g.stack, true⟩ ∨
    ∃ i a, g.args[i]? = some a ∧ keep a = true ∧ r = ⟨p.data.length + 1 + i, 0, a.size, a.out⟩ := by
  rw [Contract.all, List.mem_append] at hr
  rcases hr with hr | hr
  · obtain ⟨j, d, h1, h2⟩ := mem_dataRegions hr
    exact .inl ⟨j, d, h1, by simpa using h2⟩
  · exact .inr (h.cases hr)

theorem floor_toNat {env p} {g : Sig} {s} (h : Pre env p g s) : (floor g s.reg).toNat = (s.reg spLoc).toNat - g.stack := by
  have := h.stackRoom
  have : g.stack < 2 ^ 64 := by have := (s.reg spLoc).isLt; omega
  simp only [floor, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem mod_cancel {f a S M : Nat} (hM : 0 < M) (h : (f + S) % M = (a + S) % M) : f % M = a % M := by
  rw [Nat.add_mod f, Nat.add_mod a] at h
  have hf := Nat.mod_lt f hM
  have ha := Nat.mod_lt a hM
  have hs := Nat.mod_lt S hM
  have e : ∀ x, x < M → (x + S % M) % M = if x + S % M < M then x + S % M else x + S % M - M := by
    intro x hx
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e _ hf, e _ ha] at h
  split at h <;> split at h <;> omega

theorem layout {env p} {g : Sig} {s keep c m r} (h : Pre env p g s) (hc : Canon g p keep c)
    (hk : ∀ a b, keep a = true → a.out = true → keep b = true → b.out = true ∨ g.alias = false)
    (hr : (s.reg spLoc).toNat % m = r)
    (ha : ∀ a ∈ c.aligns, a.1 = p.data.length ∧ m % a.2.1 = 0 ∧ a.2.2 < a.2.1 ∧ (a.2.2 + g.stack) % a.2.1 = r % a.2.1) :
    Layout env p c (beta env p.data.length g.stack (addrs g s.reg)) := by
  have hf := floor_toNat h
  have hs := h.stackRoom
  constructor
  · intro j d hd
    rw [beta_data (lt_of_getElem? hd)]
    exact ⟨rfl, (h.data j d hd).1⟩
  · intro r hr
    rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | ⟨i, a, ha, _, rfl⟩
    · rw [beta_data (lt_of_getElem? hd)]; exact (h.data j d hd).2.1
    · simp only [beta_stack]; have := (s.reg spLoc).isLt; omega
    · simp only [beta_arg g _ (lt_of_getElem? ha)]; exact (h.args i a ha).1
  · intro a hm
    obtain ⟨h1, h2, h3, h4⟩ := ha a hm
    rw [h1, beta_stack]
    have hpos : 0 < a.2.1 := by omega
    have e1 : (s.reg spLoc).toNat % a.2.1 = r % a.2.1 := by
      rw [← hr, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h2)]
    have e2 : ((floor g s.reg).toNat + g.stack) % a.2.1 = (a.2.2 + g.stack) % a.2.1 := by
      rw [h4, ← e1]; congr 1; omega
    rw [mod_cancel hpos e2, Nat.mod_eq_of_lt h3]
  · intro r hr r' hr' hw hne
    rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | ⟨i, a, ha, hka, rfl⟩
    · simp at hw
    · rcases hc.casesAll hr' with ⟨j, d, hd, rfl⟩ | rfl | ⟨i, a, ha, _, rfl⟩
      · have := (h.data j d hd).2.2.2.1
        simp only [beta_stack, beta_data (lt_of_getElem? hd), Apart] at *; omega
      · simp at hne
      · have := (h.args i a ha).2.1
        simp only [beta_stack, beta_arg g _ (lt_of_getElem? ha), Apart] at *; omega
    · simp only at hw
      rcases hc.casesAll hr' with ⟨j, d, hd, rfl⟩ | rfl | ⟨i', a', ha', hka', rfl⟩
      · have := (h.data j d hd).2.2.2.2 i a ha hw
        simp only [beta_arg g _ (lt_of_getElem? ha), beta_data (lt_of_getElem? hd), Apart] at *; omega
      · have := (h.args i a ha).2.1
        simp only [beta_stack, beta_arg g _ (lt_of_getElem? ha), Apart] at *; omega
      · have := (h.args i a ha).2.2 i' a' ha' (by intro e; subst e; simp at hne) hw (hk a a' hka hw hka')
        simp only [beta_arg g _ (lt_of_getElem? ha), beta_arg g _ (lt_of_getElem? ha'), Apart] at *; omega

theorem sz_arg {g : Sig} {nD i a} (h : g.args[i]? = some a) : sz g nD (nD + 1 + i) = a.size := by
  have h2 : ¬ (nD + 1 + i = nD) := by omega
  simp [sz, h2, h]

theorem ok_cases {g : Sig} {nD keep b k} (h : placeOk g nD keep (.cell b k) = true) :
    (b = nD ∧ 8 * k < g.stack) ∨ ∃ i a, g.args[i]? = some a ∧ keep a = true ∧ b = nD + 1 + i ∧ 8 * k < a.size := by
  simp only [placeOk] at h
  split at h
  · left; simp_all
  · right
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i a ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨_, a, ha, h2.1, by omega, h2.2⟩
    · simp at h2

theorem cellIs_read {g : Sig} {p keep keep' c β b k} (s : State) (hc : Canon g p keep c)
    (h : placeOk g p.data.length keep' (.cell b k) = true) :
    CellIs β (c.all p) s.mem b k (read g p.data.length β s (.cell b k)) := by
  intro r hr j hj ⟨h1, h2, h3⟩
  apply word_byte _ _ _ _ _ hj
  have hb : p.data.length ≤ b := by rcases ok_cases h with ⟨h, _⟩ | ⟨i, a, _, _, h, _⟩ <;> omega
  rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | ⟨i, a, ha, hka, rfl⟩
  · have := lt_of_getElem? hd; simp only at h1; omega
  · simp only at h1 h3; simp [sz, ← h1]; omega
  · simp only at h1 h3; rw [← h1, sz_arg ha]; exact h3

theorem region_of_ok {g : Sig} {p keep c b k} (hc : Canon g p keep c)
    (h : placeOk g p.data.length keep (.cell b k) = true) {o : Nat} (ho : o < sz g p.data.length b) :
    ∃ r ∈ c.all p, r.Has b o := by
  have hm : ∀ r, r ∈ c.regions → r ∈ c.all p := fun r h => List.mem_append_right _ h
  rcases ok_cases h with ⟨rfl, _⟩ | ⟨i, a, ha, hk, rfl, _⟩
  · simp only [sz, ite_true] at ho
    exact ⟨⟨_, 0, g.stack, true⟩, hm _ (by rw [hc]; simp [stackRegions]), rfl, by simp, ho⟩
  · rw [sz_arg ha] at ho
    exact ⟨⟨_, 0, a.size, a.out⟩, hm _ (by rw [hc]; exact List.mem_append_right _ (mem_argRegions.2 ⟨i, a, ha, hk, rfl⟩)), rfl, by simp, ho⟩

theorem cellAt {g : Sig} {p keep c β b k m w} (hc : Canon g p keep c)
    (h : placeOk g p.data.length keep (.cell b k) = true) (hw : CellIs β (c.all p) m b k w)
    (j : Nat) (hj : j < 8) (ho : 8 * k + j < sz g p.data.length b) : m (addr β b (8 * k + j)) = byteOf [w] j := by
  obtain ⟨r, hr, hh⟩ := region_of_ok hc h ho
  exact hw r hr j hj hh

/-! ## The proof, as for x86 -/

def evalK (env : Env) (β : Nat → W) (rd : Place → W) : Known → W
  | .c v => v
  | .ptr b o => β b + o
  | .code i => env.sym (.code i)
  | .init P => rd P
  | .low P hi => lowWith (rd P) hi
  | .unknown => 0

def OwnOk (g : Sig) (nD : Nat) (P : Place) : Prop := P.own nD = true ∧ placeOk g nD (fun _ => false) P = true

theorem OwnOk.ok {g nD P} (h : OwnOk g nD P) (keep) : placeOk g nD keep P = true := by
  obtain ⟨h1, h2⟩ := h
  cases P with
  | reg l => rfl
  | cell b k => simp only [Place.own, beq_iff_eq] at h1; simpa [placeOk, h1] using h2

theorem ownOk_of {g nD P keep} (h1 : Place.own nD P = true) (h2 : placeOk g nD keep P = true) : OwnOk g nD P := by
  refine ⟨h1, ?_⟩
  cases P with
  | reg l => rfl
  | cell b k => simp only [Place.own, beq_iff_eq] at h1; simpa [placeOk, h1] using h2

theorem ownOk_of_false {g nD P} (h2 : placeOk g nD (fun _ => false) P = true) : OwnOk g nD P := by
  refine ⟨?_, h2⟩
  cases P with
  | reg l => rfl
  | cell b k => rcases ok_cases h2 with ⟨h, _⟩ | ⟨i, a, _, h, _⟩ <;> simp_all [Place.own]

/-- A register or a cell of the stack holds one value. -/
theorem own_is {env p g keep c β x y s P v} (hc : Canon g p keep c) (h8 : g.stack % 8 = 0)
    (ho : OwnOk g p.data.length P) (h : Place.Is env β (c.all p) x y s (P, v)) :
    Val.Is env β x y v (read g p.data.length β s P) := by
  cases P with
  | reg l => exact h
  | cell b k =>
    obtain ⟨w, hv, hw⟩ := h
    have hb : b = p.data.length := by simpa [Place.own] using ho.1
    have hk : 8 * k < g.stack := by simpa [placeOk, hb] using ho.2
    have : read g p.data.length β s (.cell b k) = w := by
      apply eq_of_bytes
      intro j hj
      have hs : 8 * k + j < sz g p.data.length b := by simp [sz, hb]; omega
      rw [← cellAt hc (ho.ok keep) hw j hj hs]
      exact (word_byte _ _ _ _ _ hj hs).symm
    rw [this]; exact hv

theorem is_of_read {env p g keep keep' c β x y s P v} (hc : Canon g p keep c)
    (ho : placeOk g p.data.length keep' P = true) (h : Val.Is env β x y v (read g p.data.length β s P)) :
    Place.Is env β (c.all p) x y s (P, v) := by
  cases P with
  | reg l => exact h
  | cell b k => exact ⟨_, h, cellIs_read s hc ho⟩

theorem read_frame {env p g keep c β x y s s' P} (hc : Canon g p keep c) (hl : Layout env p c β)
    (hp : Contract.Post env p c β x y s s') (ho : placeOk g p.data.length keep P = true)
    (hn : ∀ v, (P, v) ∉ c.post) : read g p.data.length β s' P = read g p.data.length β s P := by
  cases P with
  | reg l => exact hp.regs l hn
  | cell b k =>
    apply word_congr
    intro j hj hs
    obtain ⟨r, hr, hh⟩ := region_of_ok hc ho hs
    exact frame hl hp hr hh (by rw [show (8 * k + j) / 8 = k by omega]; exact hn)

theorem exists_inputs (c : Contract) (hd : inpsDistinct c.pre = true) (rd : Place → W) :
    ∃ x : List W, ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = rd P := by
  have hN : ∀ l : List (Place × Val), ∃ N, ∀ P i, (P, Val.inp i) ∈ l → i < N := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons e r ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + (e.2.inp?.getD 0) + 1, fun P i hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [Val.inp?]; omega
      · have := hN P i hm; omega
  obtain ⟨N, hN⟩ := hN c.pre
  refine ⟨(List.range N).map fun i => ((c.placeOf i).map rd).getD 0, fun P i hm => ?_⟩
  have := hN P i hm
  simp [List.getD_eq_getElem?_getD, this, placeOf_eq hd hm]

def Agrees (env : Env) (g : Sig) (nD : Nat) (β : Nat → W) (rd : Place → W) (s : State) (k : Place → Known) : Prop :=
  ∀ P, OwnOk g nD P → (k P).clean nD = true → read g nD β s P = evalK env β rd (k P)

theorem lowWith_bit (w hi : W) (k : Nat) (hk : k < 64) :
    (lowWith w hi).getLsbD k = if k < 16 then w.getLsbD k else hi.getLsbD (k - 16) := by
  simp only [lowWith, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, W.ext_bit]
  by_cases h : k < 16 <;> simp [h, hk]

theorem lowWith_lowWith (w a b : W) : lowWith (lowWith w a) b = lowWith w b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lowWith_bit _ _ _ hk]
  split <;> rfl

theorem known_low {env} {p : Program} {g keep} {c : Contract} {β} {x : List W} {s rd k i hi}
    (hA : Agrees env g p.data.length β rd s k) (hown : ∀ Q, (k Q).clean p.data.length = true → Q.own p.data.length = true)
    (hok : ∀ e ∈ c.pre, placeOk g p.data.length keep e.1 = true)
    (hx : ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = read g p.data.length β s P)
    (hcl : (Contract.known c k (.low i hi)).clean p.data.length = true) :
    lowWith (x.getD i 0) hi = evalK env β rd (c.known k (.low i hi)) := by
  simp only [Contract.known] at hcl ⊢
  cases hQ : c.placeOf i with
  | none => simp [hQ, Known.clean] at hcl
  | some Q =>
    have hm := placeOf_mem hQ
    simp only [hQ, Option.map_some] at hcl ⊢
    have key := fun h => hA Q (ownOk_of (hown Q h) (hok _ hm)) h
    rw [hx Q i hm]
    cases hk : k Q with
    | init P => rw [hk] at hcl key; rw [key hcl]; rfl
    | low P h0 => rw [hk] at hcl key; rw [key hcl]; exact lowWith_lowWith ..
    | _ => simp [hk, Known.clean] at hcl

theorem known_is {env} {p : Program} {g keep} {c : Contract} {β x y s rd k v w}
    (hA : Agrees env g p.data.length β rd s k) (hown : ∀ Q, (k Q).clean p.data.length = true → Q.own p.data.length = true)
    (hok : ∀ e ∈ c.pre, placeOk g p.data.length keep e.1 = true)
    (hx : ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = read g p.data.length β s P)
    (hcl : (Contract.known c k v).clean p.data.length = true) (hv : Val.Is env β x y v w) :
    w = evalK env β rd (c.known k v) := by
  cases v with
  | c v => exact hv
  | ptr b o => exact hv
  | code i => exact hv
  | inp i =>
    simp only [Contract.known] at hcl ⊢
    split at hcl
    · rename_i Q hQ
      have hm := placeOf_mem hQ
      rw [show w = x.getD i 0 from hv, hx Q i hm]
      exact hA Q (ownOk_of (hown Q hcl) (hok _ hm)) hcl
    · simp [Known.clean] at hcl
  | out j => simp [Contract.known, Known.clean] at hcl
  | any => simp [Contract.known, Known.clean] at hcl
  | low i hi => exact (show w = _ from hv).trans (known_low hA hown hok hx hcl)

theorem agrees_after {env p g keep c β x y s s' rd k} (hc : Canon g p keep c) (h8 : g.stack % 8 = 0)
    (hl : Layout env p c β) (hp : Contract.Post env p c β x y s s')
    (hA : Agrees env g p.data.length β rd s k) (hown : ∀ Q, (k Q).clean p.data.length = true → Q.own p.data.length = true)
    (hok : ∀ e ∈ c.pre, placeOk g p.data.length keep e.1 = true)
    (hx : ∀ P i, (P, Val.inp i) ∈ c.pre → x.getD i 0 = read g p.data.length β s P) :
    Agrees env g p.data.length β rd s' (c.after k) := by
  intro P ho hcl
  unfold Contract.after at hcl ⊢
  split at hcl
  · rename_i v hv
    exact known_is hA hown hok hx hcl (own_is hc h8 ho (hp.places _ (lookup_mem hv)))
  · rename_i hv
    rw [read_frame hc hl hp (ho.ok keep) (lookup_none hv)]
    exact hA P ho hcl

theorem pre1_is {env : Env} {p : Program} {g : Sig} {s : State} {e} (hs : Pre env p g s) (he : e ∈ pre1 g p.data.length) :
    ∃ l v, e = (Place.reg l, v) ∧ v.inp? = none ∧
      ∀ x y, Val.Is env (beta env p.data.length g.stack (addrs g s.reg)) x y v (s.reg l) := by
  simp only [pre1, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    Option.mem_toList] at he
  rcases he with rfl | ⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩
  · exact ⟨_, _, rfl, rfl, fun _ _ => by simp only [Val.Is]; rw [beta_stack, floor, BitVec.sub_add_cancel]⟩
  · exact ⟨_, _, rfl, rfl, fun _ _ => by simp only [Val.Is]; rw [beta_arg g _ hi]; simp⟩
  · exact ⟨_, _, rfl, rfl, fun _ _ => hs.fpcr v hv⟩

theorem atCall_cases (g : Sig) (nD : Nat) (P : Place) :
    atCall g nD P = .init P ∨ ∃ v, (P, v) ∈ pre1 g nD ∧ (atCall g nD P).clean nD = true ∧
      ∀ env β rd x y w, Val.Is env β x y v w → w = evalK env β rd (atCall g nD P) := by
  unfold atCall
  split
  · rename_i b o h; exact .inr ⟨_, lookup_mem h, rfl, fun _ _ _ _ _ _ h => h⟩
  · rename_i v h; exact .inr ⟨_, lookup_mem h, rfl, fun _ _ _ _ _ _ h => h⟩
  · exact .inl rfl

theorem safe_of {env p} {g : Sig} {s keep c e} (h : Pre env p g s) (hc : Canon g p keep c)
    (hl : Layout env p c (beta env p.data.length g.stack (addrs g s.reg)))
    (he : Event.Safe (beta env p.data.length g.stack (addrs g s.reg)) (c.all p) e) : Safe env p g s.reg e := by
  by_cases h0 : e.size = 0
  · exact .inl h0
  rcases he with he | ⟨r, hr, o, h1, h2, h3, h4⟩
  · exact .inl he
  have ha := addr_toNat (hl.nowrap r hr) (show o < r.hi by omega)
  rw [← h3] at ha
  have hf := floor_toNat h
  have hs := h.stackRoom
  right
  rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | ⟨i, a, hi, hka, rfl⟩
  · simp only [beta_data (lt_of_getElem? hd)] at *
    refine .inr (.inr ⟨by simpa using h4, j, d, hd, ?_⟩); omega
  · simp only [beta_stack] at *; left; omega
  · simp only [beta_arg g _ (lt_of_getElem? hi)] at *
    refine .inr (.inl ⟨i, a, hi, ?_, h4⟩); omega

theorem mem_post {env p} {g : Sig} {s : State} {keep c x y s1 s2} (hc : Canon g p keep c)
    (hl : Layout env p c (beta env p.data.length g.stack (addrs g s.reg)))
    (hp : Contract.Post env p c (beta env p.data.length g.stack (addrs g s.reg)) x y s1 s2) (a : W) :
    s2.mem a = s1.mem a ∨ Within a (floor g s.reg) g.stack ∨
      ∃ i b, g.args[i]? = some b ∧ b.out = true ∧ Within a (s.reg (argReg i)) b.size := by
  rcases hp.mem a with h | ⟨r, hr, hw, o, ⟨_, h1, h2⟩, rfl, _⟩
  · exact .inl h
  have ha := addr_toNat (hl.nowrap r (List.mem_append_right _ hr)) h2
  right
  rcases hc.cases hr with rfl | ⟨i, b, hi, hka, rfl⟩
  · left; simp only [Within, ha, beta_stack] at *; omega
  · right; refine ⟨i, b, hi, hw, ?_⟩
    simp only [Within, ha, beta_arg g _ (lt_of_getElem? hi)] at *; omega

/-- The bytes of the buffers, from words that their cells hold. -/
theorem bufs_eq {env : Env} {p : Program} {g : Sig} {reg : Loc → W} {m : Mem} {out : Bool} {l x y}
    (h : ∀ i a, g.args[i]? = some a → a.out = out → ∀ k j, j < 8 → 8 * k + j < a.size →
      m (addr (beta env p.data.length g.stack (addrs g reg)) (p.data.length + 1 + i) (8 * k + j)) =
        byteOf [((l.lookup (.cell (p.data.length + 1 + i) k)).getD .any).word x y] j) :
    bufs g out reg m = cellBytes x y (g.cells p.data.length out l) := by
  simp only [bufs, cellBytes, Sig.cells, List.map_map]
  apply List.map_congr_left
  rintro ⟨a, i⟩ hm
  simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?, beq_iff_eq] at hm
  simp only [Mem.bytes, bytesOf, Function.comp]
  apply List.map_congr_left
  intro o ho
  simp only [List.mem_range] at ho
  have := h i a hm.1 hm.2 (o / 8) (o % 8) (by omega) (by omega)
  rw [show 8 * (o / 8) + o % 8 = o by omega, addr, beta_arg g _ (lt_of_getElem? hm.1)] at this
  rw [this, byteOf_cell _ o]
  have : o / 8 < (a.size + 7) / 8 := by omega
  simp [List.getD_eq_getElem?_getD, this]

theorem cells_all {g : Sig} {nD out l} {q : Val → Bool} (h : (g.cells nD out l).all (·.1.all q) = true)
    {i a k} (ha : g.args[i]? = some a) (ho : a.out = out) (hk : 8 * k < a.size) :
    q ((l.lookup (.cell (nD + 1 + i) k)).getD .any) = true := by
  simp only [Sig.cells, List.all_eq_true, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?] at h
  exact h _ ⟨(a, i), ⟨ha, by simpa using ho⟩, rfl⟩ _ (List.mem_map.2 ⟨k, by simp; omega, rfl⟩)

/-- The registers and the stack at the call, as a way to read places. -/
def rd0 (g : Sig) (reg : Loc → W) (stk : List Byte) : Place → W
  | .reg l => reg l
  | .cell _ k => Mem.word (fun a => stk.getD a.toNat 0) 0 g.stack k

theorem rd0_eq {env p} {g : Sig} {s P} (h : Pre env p g s) (ho : Place.own p.data.length P = true) :
    read g p.data.length (beta env p.data.length g.stack (addrs g s.reg)) s P =
      rd0 g s.reg (s.mem.bytes (floor g s.reg) g.stack) P := by
  cases P with
  | reg l => rfl
  | cell b k =>
    have hb : b = p.data.length := by simpa [Place.own] using ho
    subst hb
    simp only [read, rd0, sz, ite_true, beta_stack]
    apply word_congr
    intro j hj hs
    have := h.stackRoom
    have := (s.reg spLoc).isLt
    have : (8 * k + j) % 18446744073709551616 = 8 * k + j := by omega
    simp [Mem.bytes, List.getD_eq_getElem?_getD, this, hs]

theorem evalK_clean {env β nD rd rd' K} (h : ∀ P, Place.own nD P = true → rd P = rd' P) (hc : Known.clean nD K = true) :
    evalK env β rd K = evalK env β rd' K := by
  cases K <;> simp_all [evalK, Known.clean]

/-- What `Aapcs` says, for the calls whose stack pointer is `r` modulo `m`, with given functions. -/
def AapcsBody (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) (m r : Nat)
    (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W) (stack : (Loc → W) → List Byte → List Byte) : Prop :=
  ∀ s u, Pre env p g s → (s.reg spLoc).toNat % m = r →
    ∃ n s', run env n u s = some (s', trace (addrs g s.reg)) ∧
      Post g s s' ∧
      spec (bufs g false s.reg s.mem) (s'.reg ret) (bufs g true s.reg s'.mem) ∧
      (∀ e ∈ trace (addrs g s.reg), Safe env p g s.reg e) ∧
      (g.clears = true →
        (∀ l, l ≠ ret → s'.reg l = regs s.reg (s.mem.bytes (floor g s.reg) g.stack) l) ∧
        s'.mem.bytes (floor g s.reg) g.stack = stack s.reg (s.mem.bytes (floor g s.reg) g.stack))

/-- `Aapcs` for the calls whose stack pointer is `r` modulo `m`. -/
def AapcsAt (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) (m r : Nat) : Prop :=
  ∃ trace regs stack, AapcsBody env p g spec m r trace regs stack

theorem word_of_is {env β x y v w} (h : Val.Is env β x y v w) : Val.Word x y v w := by
  cases v <;> simp_all [Val.Is, Val.Word]

theorem word_of_pure {env β x y v w} (h : Val.Is env β x y v w) (hp : v.pure = true) : w = v.word x y := by
  cases v <;> simp_all [Val.Is, Val.word, Val.pure]

theorem word_data {x y v w} (h : Val.Word x y v w) : Val.Word x y v.data w := by
  unfold Val.data; split
  · exact h
  · trivial

theorem aapcsAt_of_check {env p g spec m r c1 c2 f1 f2 P1 P2 n}
    (h1 : Valid env p c1 f1 P1) (h2 : Valid env p c2 f2 P2)
    (hc : abiCheck g p.data.length m r c1 c2 = true)
    (hw : WordSpec (wiring g p.data.length c1 c2 n) f1 f2 P1 P2 spec) : AapcsAt env p g spec m r := by
  simp only [abiCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h8⟩, hen⟩, hex⟩, hr1⟩, hr2⟩, hp1⟩, hp2⟩, hal⟩, hd1⟩, hd2⟩, hpre1⟩, hpost1⟩, hpre2⟩, hpost2⟩, hret⟩, hrsp⟩, hsaved⟩, hclean⟩, hin⟩, hout⟩, hcount⟩ := hc
  obtain ⟨T1, h1⟩ := h1
  obtain ⟨T2, h2⟩ := h2
  let B := fun ad => beta env p.data.length g.stack ad
  let k2 := c2.after (c1.after (atCall g p.data.length))
  refine ⟨fun ad => T1 (B ad) [] ++ T2 (B ad) [],
    fun reg stk l => evalK env (B (addrs g reg)) (rd0 g reg stk) (k2 (.reg l)),
    fun reg stk => (List.range g.stack).map fun o =>
      byteOf [evalK env (B (addrs g reg)) (rd0 g reg stk) (k2 (.cell p.data.length (o / 8)))] (o % 8), ?_⟩
  intro s u hs hr
  have hc1 : Canon g p (fun a => !a.out) c1 := hr1
  have hc2 : Canon g p (fun a => a.out || !g.alias) c2 := hr2
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_append] at hal hpre1 hpost1 hpre2 hpost2 hsaved hclean
  have hl1 := layout hs hc1 (by simp_all) hr (fun a ha => by
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hal a (.inl ha); exact ⟨h1, h2, h3, h4⟩)
  have hl2 := layout hs hc2 (by intro a b _ _ h; simpa using h) hr (fun a ha => by
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hal a (.inr ha); exact ⟨h1, h2, h3, h4⟩)
  let β := beta env p.data.length g.stack (addrs g s.reg)
  have hβ : β = beta env p.data.length g.stack (addrs g s.reg) := rfl
  have hdata : DataIn p β s.mem := by
    intro j d hd o ho
    rw [addr, hβ, beta_data (lt_of_getElem? hd)]
    exact (hs.data j d hd).2.2.1 o ho
  -- the first part
  obtain ⟨x1, hx1⟩ := exists_inputs c1 hd1 (read g p.data.length β s)
  have hPre1 : c1.Pre env p β x1 s := by
    refine ⟨by rw [hen]; exact hs.rip, hdata, ?_⟩
    rintro ⟨P, v⟩ he
    obtain ⟨hok, hv | hv⟩ := hpre1 _ he
    · cases v <;> simp [Val.inp?] at hv
      exact is_of_read hc1 hok (hx1 _ _ he).symm
    · obtain ⟨l, v', h, -, h'⟩ := pre1_is hs (List.mem_of_elem_eq_true hv)
      cases h; exact h' _ _
  obtain ⟨hP1, hw⟩ := hw x1
  obtain ⟨n1, s1, hrun1, hPost1, hsafe1⟩ := h1 β x1 s u hl1 hPre1 hP1
  have hA0 : Agrees env g p.data.length β (read g p.data.length β s) s (atCall g p.data.length) := by
    intro P _ _
    rcases atCall_cases g p.data.length P with h | ⟨v, hm, -, h⟩
    · rw [h]; rfl
    · obtain ⟨l, v', h1, -, h2⟩ := pre1_is hs hm
      cases h1; exact h _ _ _ [] [] _ (h2 _ _)
  have hown0 : ∀ Q, (atCall g p.data.length Q).clean p.data.length = true → Q.own p.data.length = true := by
    intro Q hQ
    rcases atCall_cases g p.data.length Q with h | ⟨v, hm, -⟩
    · rw [h] at hQ; exact hQ
    · obtain ⟨l, v', h1, _⟩ := pre1_is hs hm
      cases h1; rfl
  have hA1 := agrees_after hc1 h8 hl1 hPost1 hA0 hown0 (fun e he => (hpre1 e he).1) hx1
  have hown1 : ∀ Q, (c1.after (atCall g p.data.length) Q).clean p.data.length = true → Q.own p.data.length = true := by
    intro Q hQ
    unfold Contract.after at hQ
    split at hQ
    · rename_i v hv; exact (ownOk_of_false (hpost1 _ (lookup_mem hv))).1
    · exact hown0 Q hQ
  -- the second part
  obtain ⟨x2, hx2⟩ := exists_inputs c2 hd2 (read g p.data.length β s1)
  have hdata1 : DataIn p β s1.mem := by
    intro j d hd o ho
    have hm : (⟨j, 0, d.size, false⟩ : Region) ∈ c1.all p := by
      have := dataRegions_mem (k := 0) hd
      rw [Nat.zero_add] at this
      exact List.mem_append_left _ this
    rw [frame hl1 hPost1 hm ⟨rfl, by simp, ho⟩]
    · exact hdata j d hd o ho
    · intro v hv
      have := (ownOk_of_false (hpost1 _ hv)).1
      have := lt_of_getElem? hd
      simp [Place.own] at *; omega
  have hPre2 : c2.Pre env p β x2 s1 := by
    refine ⟨by have := hPost1.rip; rw [hex] at this; exact this, hdata1, ?_⟩
    rintro ⟨P, v⟩ he
    obtain ⟨hok, hv | ⟨⟨ho, hcl⟩, hv⟩⟩ := hpre2 _ he
    · cases v <;> simp [Val.inp?] at hv
      exact is_of_read hc2 hok (hx2 _ _ he).symm
    · apply is_of_read hc2 hok
      simp only at hv hcl
      cases v with
      | inp i => exact (hx2 _ _ he).symm
      | out j => simp [Contract.known, Known.clean] at hcl
      | any => trivial
      | low i hi =>
        have := hA1 P (ownOk_of ho hok) (by rw [← hv]; exact hcl)
        rw [← hv, ← known_low hA1 hown1 (fun e he => (hpre2 e he).1) hx2 hcl] at this; exact this
      | _ =>
        have := hA1 P (ownOk_of ho hok) (by rw [← hv]; exact hcl)
        rw [← hv] at this; exact this
  have hwire : ∀ i, (Isa.wire g p.data.length c1 c2 i).Word x1 (f1 x1) (x2.getD i 0) := by
    intro i
    unfold Isa.wire
    split
    · trivial
    · rename_i P hP
      have hm := placeOf_mem hP
      rw [hx2 P i hm]
      split
      · rename_i hcond
        split
        · rename_i v hv
          have hv := lookup_mem hv
          exact word_of_is (own_is hc1 h8 (ownOk_of_false (hpost1 _ hv)) (hPost1.places _ hv))
        · rename_i hn
          cases hv : c1.pre.lookup P with
          | none => trivial
          | some v =>
            have hv := lookup_mem hv
            rw [read_frame hc1 hl1 hPost1 (hpre1 _ hv).1 (lookup_none hn)]
            rcases (hpre1 _ hv).2 with h | h
            · cases v <;> simp [Val.inp?] at h
              exact (hx1 _ _ hv).symm
            · obtain ⟨l, v', h, -, h'⟩ := pre1_is hs (List.mem_of_elem_eq_true h)
              cases h; exact word_of_is (h' _ _)
      · trivial
  obtain ⟨hP2, hw⟩ := hw x2 fun i => by
    by_cases hi : i < n
    · simpa [wiring, List.getD_eq_getElem?_getD, hi] using word_data (hwire i)
    · simp [wiring, List.getD_eq_getElem?_getD, hi, Val.Word]
  obtain ⟨n2, s2, hrun2, hPost2, hsafe2⟩ := h2 β x2 s1 (fun t => u (t + n1)) hl2 hPre2 hP2
  have hA2 := agrees_after hc2 h8 hl2 hPost2 hA1 hown1 (fun e he => (hpre2 e he).1) hx2
  rw [hp1] at hrun1 hsafe1
  rw [hp2] at hrun2 hsafe2
  have hcl2 : g.clears = true → ∀ P, OwnOk g p.data.length P → P ≠ .reg ret → (k2 P).clean p.data.length = true := by
    intro hg P ho hne
    have hclean := hclean.resolve_left (by simp [hg])
    cases e2 : c2.post.lookup P with
    | some v =>
      rcases hclean.2 _ (lookup_mem e2) with (h | h) | h
      · simp [ho.1] at h
      · exact absurd h hne
      · simpa only [k2, Contract.after, e2] using h
    | none =>
      cases e1 : c1.post.lookup P with
      | some v =>
        rcases hclean.1 _ (lookup_mem e1) with (h | h) | h
        · simp [ho.1] at h
        · exact absurd h hne
        · exact h
      | none =>
        simp only [k2, Contract.after, e1, e2]
        rcases atCall_cases g p.data.length P with h | ⟨v, _, h, _⟩
        · rw [h]; exact ho.1
        · exact h
  have hreg : ∀ l, OwnOk g p.data.length (.reg l) := fun l => ⟨rfl, rfl⟩
  have hfin : g.clears = true → ∀ P, OwnOk g p.data.length P → P ≠ .reg ret → read g p.data.length β s2 P =
      evalK env β (rd0 g s.reg (s.mem.bytes (floor g s.reg) g.stack)) (k2 P) := by
    intro hg P ho hne
    rw [hA2 P ho (hcl2 hg P ho hne)]
    exact evalK_clean (fun Q hQ => rd0_eq hs hQ) (hcl2 hg P ho hne)
  have hf := floor_toNat hs
  have hroom := hs.stackRoom
  have hfl : floor g s.reg + BitVec.ofNat 64 g.stack = s.reg spLoc := by rw [floor, BitVec.sub_add_cancel]
  refine ⟨n1 + n2, s2, run_append env n1 n2 u s s1 s2 _ _ hrun1 hrun2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun hg => ⟨?_, ?_⟩⟩
  · rw [known_is hA1 hown1 (fun e he => (hpre2 e he).1) hx2 (by rw [hret]; rfl) hPost2.rip, hret]
    rfl
  · have := hA2 (.reg spLoc) (hreg _) (by rw [hrsp]; rfl)
    rw [hrsp] at this
    simp only [read, evalK, hβ, beta_stack] at this
    rw [this, hfl]
  · intro l hl
    rcases hl with hl | hl
    rotate_left
    · have no : ∀ v, (Place.reg l, v) ∉ c1.post ++ c2.post := fun v hv => by
        have := List.all_eq_true.1 hcount _ hv
        exact absurd (of_decide_eq_true this) (Nat.not_lt.2 hl)
      rw [hPost2.regs l fun v hv => no v (List.mem_append_right _ hv),
        hPost1.regs l fun v hv => no v (List.mem_append_left _ hv)]
    have e := hsaved l (List.mem_append.1 hl)
    have cl : (atCall g p.data.length (.reg l)).clean p.data.length = true := by
      rcases atCall_cases g p.data.length (.reg l) with h | ⟨v, _, h, _⟩
      · rw [h]; rfl
      · exact h
    have := hA2 (.reg l) (hreg _) (by rw [e]; exact cl)
    rw [e] at this; exact this.trans (hA0 (.reg l) (hreg _) cl).symm
  · intro a
    rcases mem_post hc2 hl2 hPost2 a with e2 | e2
    · rw [e2]; exact mem_post hc1 hl1 hPost1 a
    · exact .inr e2
  · rw [bufs_eq (env := env) (p := p) (l := c1.pre) (x := x1) (y := []), bufs_eq (env := env) (p := p) (l := c2.post) (x := x2) (y := f2 x2)]
    · apply hw
      apply word_data
      cases e : c2.post.lookup (.reg ret) with
      | none => trivial
      | some v => exact word_of_is (hPost2.places _ (lookup_mem e))
    · intro i a ha ho k j hj hk
      have hq := cells_all hout ha ho (show 8 * k < a.size by omega)
      cases e : c2.post.lookup (.cell (p.data.length + 1 + i) k) with
      | none => simp [e, Val.pure] at hq
      | some v =>
        rw [e] at hq
        obtain ⟨w, hv, hw⟩ := hPost2.places _ (lookup_mem e)
        have hok : placeOk g p.data.length (fun a => a.out || !g.alias) (.cell (p.data.length + 1 + i) k) = true := by
          have : ¬ (p.data.length + 1 + i = p.data.length) := by omega
          simp [placeOk, this, ha, ho]; omega
        rw [cellAt hc2 hok hw j hj (by rw [sz_arg ha]; exact hk), word_of_pure hv hq]; rfl
    · intro i a ha ho k j hj hk
      have hq := cells_all hin ha ho (show 8 * k < a.size by omega)
      cases e : c1.pre.lookup (.cell (p.data.length + 1 + i) k) with
      | none => simp [e, Val.inp?] at hq
      | some v =>
        rw [e] at hq
        cases v <;> simp [Val.inp?] at hq
        simp only [Option.getD_some, Val.word]
        rw [hx1 _ _ (lookup_mem e)]
        exact word_byte _ _ _ _ _ hj (by rw [sz_arg ha]; exact hk)
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact safe_of hs hc1 hl1 (hsafe1 e he)
    · exact safe_of hs hc2 hl2 (hsafe2 e he)
  · intro l hl
    exact hfin hg (.reg l) (hreg l) (by simpa using hl)
  · simp only [Mem.bytes]
    apply List.map_congr_left
    intro o ho
    simp only [List.mem_range] at ho
    have hok : OwnOk g p.data.length (.cell p.data.length (o / 8)) := ⟨by simp [Place.own], by simp [placeOk]; omega⟩
    have := hfin hg _ hok (by simp)
    simp only [Mem.bytes] at this
    rw [← this]
    have := word_byte s2.mem (β p.data.length) (sz g p.data.length p.data.length) (o / 8) (o % 8) (by omega) (by simp [sz]; omega)
    rw [show 8 * (o / 8) + o % 8 = o by omega] at this
    rw [← beta_stack (env := env) (nD := p.data.length)]
    exact this

/-- The cases of the stack pointer modulo `m` together give the statement. -/
theorem aapcs_of_cases {env p g spec} (m : Nat) (hm : m % 16 = 0) (h0 : 0 < m)
    (h : ∀ r, r < m → r % 16 = 0 → AapcsAt env p g spec m r) : Aapcs env p g spec := by
  have h' : ∀ r, ∃ (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W)
      (stack : (Loc → W) → List Byte → List Byte), r < m → r % 16 = 0 → AapcsBody env p g spec m r trace regs stack := fun r => by
    by_cases hr : r < m ∧ r % 16 = 0
    · obtain ⟨a, b, c, H⟩ := h r hr.1 hr.2
      exact ⟨a, b, c, fun _ _ => H⟩
    · exact ⟨fun _ => [], fun _ _ _ => 0, fun _ _ => [], fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
  let T := fun r => Classical.choose (h' r)
  let R := fun r => Classical.choose (Classical.choose_spec (h' r))
  let K := fun r => Classical.choose (Classical.choose_spec (Classical.choose_spec (h' r)))
  have H : ∀ r, r < m → r % 16 = 0 → AapcsBody env p g spec m r (T r) (R r) (K r) :=
    fun r => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h' r)))
  refine ⟨fun ad => T ((ad.getD 0 0).toNat % m) ad, fun reg => R ((reg spLoc).toNat % m) reg,
    fun reg => K ((reg spLoc).toNat % m) reg, fun s u hs => ?_⟩
  have := H ((s.reg spLoc).toNat % m) (Nat.mod_lt _ h0) (by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hm)]; exact hs.align) s u hs rfl
  exact this

theorem run_length {env n u s s' t} (h : run env n u s = some (s', t)) : t.length = n := by
  induction n generalizing u s t with
  | zero => simp [run] at h; simp [← h.2]
  | succ n ih =>
    simp only [run] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hr; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [ih hr]

/-- Constant time as a statement on two runs: calls of an `Aapcs` function with the same stack pointer and
pointer arguments run the same number of steps with the same instruction addresses, memory addresses and leaked
operands, whatever the buffers, the other registers and the rest of memory hold. -/
theorem Aapcs.two_runs {env p g spec} (h : Aapcs env p g spec) {s t : State} (u v) (hs : Pre env p g s) (ht : Pre env p g t)
    (ha : addrs g s.reg = addrs g t.reg) :
    ∃ n s' t' tr, run env n u s = some (s', tr) ∧ run env n v t = some (t', tr) ∧ Post g s s' ∧ Post g t t' := by
  obtain ⟨T, R, K, h⟩ := h
  obtain ⟨n, s', h1, h2, -⟩ := h s u hs
  obtain ⟨k, t', h3, h4, -⟩ := h t v ht
  have : n = k := by rw [← run_length h1, ← run_length h3, ha]
  subst this
  exact ⟨n, s', t', _, h1, ha ▸ h3, h2, h4⟩

/-- Nothing is left behind: two calls of an `Aapcs` function that clears, if they begin with the same registers and
stack, end with the same registers (but for the status in x0) and the same stack, whatever their buffers hold. -/
theorem Aapcs.nothing_left {env p g spec} (h : Aapcs env p g spec) (hg : g.clears = true) {s t : State} (u v)
    (hs : Pre env p g s) (ht : Pre env p g t)
    (hr : s.reg = t.reg) (hm : s.mem.bytes (floor g s.reg) g.stack = t.mem.bytes (floor g s.reg) g.stack) :
    ∃ n s' t' tr, run env n u s = some (s', tr) ∧ run env n v t = some (t', tr) ∧ Post g s s' ∧ Post g t t' ∧
      (∀ l, l ≠ ret → s'.reg l = t'.reg l) ∧
      s'.mem.bytes (floor g s.reg) g.stack = t'.mem.bytes (floor g s.reg) g.stack := by
  obtain ⟨T, R, K, h⟩ := h
  obtain ⟨n, s', h1, h2, -, -, h5⟩ := h s u hs
  obtain ⟨k, t', h3, h4, -, -, h7⟩ := h t v ht
  obtain ⟨h5, h6⟩ := h5 hg
  obtain ⟨h7, h8⟩ := h7 hg
  have : n = k := by rw [← run_length h1, ← run_length h3, hr]
  subst this
  rw [← hr] at h3 h7 h8
  exact ⟨n, s', t', _, h1, h3, h2, h4, fun l hl => by rw [h5 l hl, h7 l hl, hm], by rw [h6, h8, hm]⟩

theorem Aapcs.mono {env p g} {a b : List (List Byte) → W → List (List Byte) → Prop} (h : Aapcs env p g a)
    (hab : ∀ i st o, a i st o → b i st o) : Aapcs env p g b := by
  obtain ⟨T, R, K, h⟩ := h
  refine ⟨T, R, K, fun s u hs => ?_⟩
  obtain ⟨n, s', h1, h2, h3, h4⟩ := h s u hs
  exact ⟨n, s', h1, h2, hab _ _ _ h3, h4⟩

end Isa.A64
