import Isa.AbiLemmas
/-! # Addresses and regions of a System V call -/
namespace Isa.Abi
open Isa Core X86

def beta (env : Env) (nD S : Nat) (ad : List W) (j : Nat) : W :=
  if j < nD then env.sym (.data j) else if j = nD then ad.getD 0 0 - BitVec.ofNat 64 S else ad.getD (j - nD) 0

def sz (g : Sig) (nD b : Nat) : Nat := if b = nD then g.stack + 8 else ((g.args[b - (nD + 1)]?).getD default).size

def read (g : Sig) (nD : Nat) (β : Nat → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => s.mem.word (β b) (sz g nD b) k

theorem beta_data {env nD S ad j} (h : j < nD) : beta env nD S ad j = env.sym (.data j) := by simp [beta, h]

theorem beta_stack {env nD} (g : Sig) (reg) : beta env nD g.stack (g.addrs reg) nD = g.floor reg := by
  simp [beta, Sig.addrs, Sig.floor]

theorem beta_arg {env nD} (g : Sig) (reg) {i} (h : i < g.args.length) :
    beta env nD g.stack (g.addrs reg) (nD + 1 + i) = reg (argReg i) := by
  have h1 : ¬ (nD + 1 + i < nD) := by omega
  have h2 : ¬ (nD + 1 + i = nD) := by omega
  have h3 : nD + 1 + i - nD = i + 1 := by omega
  simp [beta, Sig.addrs, h1, h2, h3, h]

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

/-- The regions of the contract are the stack and the arguments that `keep` selects. -/
def Canon (g : Sig) (p : Program) (keep : Arg → Bool) (c : Contract) : Prop :=
  c.regions = g.stackRegions p.data.length ++ g.argRegions p.data.length keep

theorem Canon.cases {g p keep c} (h : Canon g p keep c) {r : Region} (hr : r ∈ c.regions) :
    r = ⟨p.data.length, 0, g.stack, true⟩ ∨ r = ⟨p.data.length, g.stack, g.stack + 8, false⟩ ∨
    ∃ i a, g.args[i]? = some a ∧ keep a = true ∧ r = ⟨p.data.length + 1 + i, 0, a.size, a.out⟩ := by
  rw [h, List.mem_append, mem_argRegions] at hr
  simp only [Sig.stackRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (h | h) | h <;> simp [h]

theorem Canon.casesAll {g p keep c} (h : Canon g p keep c) {r : Region} (hr : r ∈ c.all p) :
    (∃ j d, p.data[j]? = some d ∧ r = ⟨j, 0, d.size, false⟩) ∨
    r = ⟨p.data.length, 0, g.stack, true⟩ ∨ r = ⟨p.data.length, g.stack, g.stack + 8, false⟩ ∨
    ∃ i a, g.args[i]? = some a ∧ keep a = true ∧ r = ⟨p.data.length + 1 + i, 0, a.size, a.out⟩ := by
  rw [Contract.all, List.mem_append] at hr
  rcases hr with hr | hr
  · obtain ⟨j, d, h1, h2⟩ := mem_dataRegions hr
    exact .inl ⟨j, d, h1, by simpa using h2⟩
  · exact .inr (h.cases hr)

theorem lt_of_getElem? {α} {l : List α} {i a} (h : l[i]? = some a) : i < l.length := by
  rcases Nat.lt_or_ge i l.length with h' | h'
  · exact h'
  · simp [List.getElem?_eq_none h'] at h

theorem floor_toNat {env p} {g : Sig} {s} (h : g.Pre env p s) : (g.floor s.reg).toNat = (s.reg rsp).toNat - g.stack := by
  have := h.stackRoom
  have : g.stack < 2 ^ 64 := by omega
  simp only [Sig.floor, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem layout {env p} {g : Sig} {s keep c m r} (h : g.Pre env p s) (hc : Canon g p keep c)
    (hk : ∀ a b, keep a = true → a.out = true → keep b = true → b.out = true ∨ g.alias = false)
    (hr : (s.reg rsp).toNat % m = r)
    (ha : ∀ a ∈ c.aligns, a.1 = p.data.length ∧ m % a.2.1 = 0 ∧ a.2.2 < a.2.1 ∧ (a.2.2 + g.stack) % a.2.1 = r % a.2.1) :
    Layout env p c (beta env p.data.length g.stack (g.addrs s.reg)) := by
  have hf := floor_toNat h
  have hs := h.stackRoom
  constructor
  · intro j d hd
    rw [beta_data (lt_of_getElem? hd)]
    exact ⟨rfl, (h.data j d hd).1⟩
  · intro r hr
    rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | rfl | ⟨i, a, ha, _, rfl⟩
    · rw [beta_data (lt_of_getElem? hd)]; exact (h.data j d hd).2.1
    · simp only [beta_stack]; omega
    · simp only [beta_stack]; omega
    · simp only [beta_arg g _ (lt_of_getElem? ha)]; exact (h.args i a ha).1
  · intro a hm
    obtain ⟨h1, h2, h3, h4⟩ := ha a hm
    rw [h1, beta_stack]
    have e1 : (s.reg rsp).toNat % a.2.1 = r % a.2.1 := by
      rw [← hr, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h2)]
    have e2 : ((g.floor s.reg).toNat + g.stack) % a.2.1 = (a.2.2 + g.stack) % a.2.1 := by
      rw [h4, ← e1]; congr 1; omega
    have e3 : (g.floor s.reg).toNat % a.2.1 = a.2.2 % a.2.1 := by
      have := (Int.emod_add_cancel_right (m := (g.floor s.reg).toNat) (k := a.2.2) (n := a.2.1) g.stack).1 (by exact_mod_cast e2)
      exact_mod_cast this
    rw [e3, Nat.mod_eq_of_lt h3]
  · intro r hr r' hr' hw hne
    rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | rfl | ⟨i, a, ha, hka, rfl⟩
    · simp at hw
    · rcases hc.casesAll hr' with ⟨j, d, hd, rfl⟩ | rfl | rfl | ⟨i, a, ha, _, rfl⟩
      · have := (h.data j d hd).2.2.2.1
        simp only [beta_stack, beta_data (lt_of_getElem? hd), Apart] at *; omega
      · simp at hne
      · simp at hne
      · have := (h.args i a ha).2.1
        simp only [beta_stack, beta_arg g _ (lt_of_getElem? ha), Apart] at *; omega
    · simp at hw
    · simp only at hw
      rcases hc.casesAll hr' with ⟨j, d, hd, rfl⟩ | rfl | rfl | ⟨i', a', ha', hka', rfl⟩
      · have := (h.data j d hd).2.2.2.2 i a ha hw
        simp only [beta_arg g _ (lt_of_getElem? ha), beta_data (lt_of_getElem? hd), Apart] at *; omega
      · have := (h.args i a ha).2.1
        simp only [beta_stack, beta_arg g _ (lt_of_getElem? ha), Apart] at *; omega
      · have := (h.args i a ha).2.1
        rw [if_pos hw] at this
        simp only [beta_stack, beta_arg g _ (lt_of_getElem? ha), Apart] at *; omega
      · have := (h.args i a ha).2.2 i' a' ha' (by intro e; subst e; simp at hne) hw (hk a a' hka hw hka')
        simp only [beta_arg g _ (lt_of_getElem? ha), beta_arg g _ (lt_of_getElem? ha'), Apart] at *; omega

theorem sz_arg {g : Sig} {nD i a} (h : g.args[i]? = some a) : sz g nD (nD + 1 + i) = a.size := by
  have h2 : ¬ (nD + 1 + i = nD) := by omega
  simp [sz, h2, h]

theorem ok_cases {g : Sig} {nD keep b k} (h : Place.ok g nD keep (.cell b k) = true) :
    (b = nD ∧ 8 * k < g.stack + 8) ∨ ∃ i a, g.args[i]? = some a ∧ keep a = true ∧ b = nD + 1 + i ∧ 8 * k < a.size := by
  simp only [Place.ok] at h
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
    (h : Place.ok g p.data.length keep' (.cell b k) = true) :
    CellIs β (c.all p) s.mem b k (read g p.data.length β s (.cell b k)) := by
  intro r hr j hj ⟨h1, h2, h3⟩
  apply word_byte _ _ _ _ _ hj
  have hb : p.data.length ≤ b := by rcases ok_cases h with ⟨h, _⟩ | ⟨i, a, _, _, h, _⟩ <;> omega
  rcases hc.casesAll hr with ⟨j, d, hd, rfl⟩ | rfl | rfl | ⟨i, a, ha, hka, rfl⟩
  · have := lt_of_getElem? hd; simp only at h1; omega
  · simp only at h1 h3; simp [sz, ← h1]; omega
  · simp only at h1 h3; simp [sz, ← h1]; omega
  · simp only at h1 h3; rw [← h1, sz_arg ha]; exact h3

theorem region_of_ok {g : Sig} {p keep c b k} (hc : Canon g p keep c)
    (h : Place.ok g p.data.length keep (.cell b k) = true) {o : Nat} (ho : o < sz g p.data.length b) :
    ∃ r ∈ c.all p, r.Has b o := by
  have hm : ∀ r, r ∈ c.regions → r ∈ c.all p := fun r h => List.mem_append_right _ h
  rcases ok_cases h with ⟨rfl, _⟩ | ⟨i, a, ha, hk, rfl, _⟩
  · simp only [sz, ite_true] at ho
    by_cases h' : o < g.stack
    · exact ⟨⟨_, 0, g.stack, true⟩, hm _ (by rw [hc]; simp [Sig.stackRegions]), rfl, by simp, h'⟩
    · exact ⟨⟨_, g.stack, g.stack + 8, false⟩, hm _ (by rw [hc]; simp [Sig.stackRegions]), rfl, by simp; omega, ho⟩
  · rw [sz_arg ha] at ho
    exact ⟨⟨_, 0, a.size, a.out⟩, hm _ (by rw [hc]; exact List.mem_append_right _ (mem_argRegions.2 ⟨i, a, ha, hk, rfl⟩)), rfl, by simp, ho⟩

theorem cellAt {g : Sig} {p keep c β b k m w} (hc : Canon g p keep c)
    (h : Place.ok g p.data.length keep (.cell b k) = true) (hw : CellIs β (c.all p) m b k w)
    (j : Nat) (hj : j < 8) (ho : 8 * k + j < sz g p.data.length b) : m (addr β b (8 * k + j)) = byteOf [w] j := by
  obtain ⟨r, hr, hh⟩ := region_of_ok hc h ho
  exact hw r hr j hj hh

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

end Isa.Abi
