import SeedRecovery.ScenePremises
/-! Non-vacuity: all premises of the two main theorems hold on one run, under the floor rule and under the pin rule, and the theorems are applied. Kernel-checked. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem noErr {off} (h : off.contains 40 = false) {a b j l} : ¬ Errs o (XD off) a b j l := fun ⟨_, _, f⟩ => f (by simp only [XD, h]; simp [Nat.xor_assoc])
variable {off : List Nat} {s : Sc} {β} {B : Bs Nat β (Cl Nat)} {bc : BC Nat β (Cl Nat)} {ev : Pr → Evd Nat β (Cl Nat)} {ins}
variable (off s B bc ev) in
abbrev Mined (y : Pr × Body Nat × Nat) (i ls) := Mn o P HD (XD off) B (s.D off) bc nfD s.bods (au y.1.sd) (vr y.1.sd) y.1.q (ev y.1) ls y.2.2 i y.2.1
theorem Pre.mined (h : Pre off s B bc ev ins) {y} (m : y ∈ s.mined) : ∃ i ls, Mined off s B bc ev y i ls := by
  simp only [Sc.mined, mem_flatMap, mem_map, mem_filter, beq_iff_eq] at m
  obtain ⟨l, a, b, c, p, ⟨d, e⟩, rfl⟩ := m; obtain ⟨i, c⟩ := getElem?_of_mem c; obtain ⟨ls, u⟩ := h.press p d
  exact ⟨i, ls, u, ⟨_, mem_zipIdx_iff_getElem?.1 a, c⟩, congrArg _ e⟩
variable (s B bc ev ins) in
/-- what the theorems give on a scene -/
structure Gives : Prop where
  each : ∀ y ∈ s.mined, y.1.sd ∈ [1, 2] → ∃ i ls, Mined [] s B bc ev y i ls ∧ let R sd := (XD []).Rec o P HD (au sd) (vr sd) (s.bods.take (y.2.2 + 1))
    (∀ a ∈ ls, ∀ d ∈ adrs, (XD []).shw o P (au d.1) (vr d.1) d.2 = some (lfp o (XD []) a) → .cr (lcr o (XD []) a d.2 y.2.2) ∈ R d.1) ∧
    (∃ n c, y.1.q.chg o P = some n ∧ .cr c ∈ R y.1.sd ∧ c.nt = atFee n y.2.1.fee.toNat) ∧
    (∀ x, .cr x ∈ s.log' [] y.1.sd → x.nt ∈ y.1.q.acts true → .sp y.2.2 i x.nt ∈ R y.1.sd) ∧
    (∃ a b, .hist y.2.2 i a b ∈ R y.1.sd) ∧ ∀ a ∈ ls, .out ⟨a.nt, a.hr, a.ch, a.text, y.2.2, i⟩ ∈ R y.1.sd
  distinct : ∀ sd ∈ [1, 2], ((Ver.crs (s.log' [] sd)).map (·.nt.cm o)).Nodup
theorem Pre.gives {rt} (h : Pre [] s B bc ev ins) (A : Base o B (s.D []) bc s.bods rt) : Gives s B bc ev := by
  refine ⟨fun y m k => ?_, fun sd m => Rec_distinct h.cx law h.facts (subD.2.2.2.2.2 sd m)⟩
  obtain ⟨i, ls, u⟩ := h.mined m; have G := h.h1 _ k
  obtain ⟨n, a, b, _⟩ := found_fee h.cx law h.facts u; obtain ⟨_, c, d, _⟩ := found_hist h.cx law h.facts G A u
  exact ⟨i, ls, u, fun a ma d md e => (found h.cx law h.facts G A u ma e (subD.2.2.2.2.1 d md)).resolve_right (noErr rfl), ⟨n, _, a, b, rfl⟩,
    fun x mx v => seen h.cx law h.facts G mx (subD.2.2.2.2.2 _ k x mx) u.at'
      (h.facts.inp u.at' u.pr.run (u.hd h.cx law h.facts) (u.chk h.cx law h.facts).lo (u.len h.cx law h.facts) ▸ v), ⟨_, _, c⟩, d⟩
/-- by mined press: height, payer, cells, inputs, and for each line: fat, value, on a shown address -/
def shape (s : Sc) := s.mined.map fun y => ([y.2.2, y.1.sd, y.1.q.cells.length, (y.1.q.acts true).length], ((y.1.lines []).getD []).map fun l =>
  (l.fat, l.nt.v.toNat, adrs.any fun d => (XD []).shw o P (au d.1) (vr d.1) d.2 == some (lfp o (XD []) l)))
def want : List (List Nat × List (Bool × Nat × Bool)) := [([2, 1, 1, 0], [(true, 40, true)]), ([4, 1, 1, 1], [(true, 10, true)]), ([6, 1, 1, 1], [(false, 7, true)]),
  ([8, 1, 2, 2], [(false, 6, true), (true, 20, true)]), ([14, 2, 1, 1], [(true, 5, true)]), ([14, 1, 1, 1], [(false, 5, true)])]
def sF : Sc := eval% (story false).getD {}
def sP : Sc := eval% { (story true).getD {} with fl := [] }
theorem run_F : shape sF = want ∧ ∃ ins, Pre [] sF (bsF o P no 2) (bcF o) (·.ev) ins ∧ Base o (bsF o P no 2) (sF.D []) (bcF o) sF.bods (rtOf o P sF.lx) ∧
    Gives sF (bsF o P no 2) (bcF o) (·.ev) :=
  let ⟨i, a, b⟩ := preF (off := []) (s := sF) (t := eval% BT.of kD (sF.D [])) (by decide +kernel) (by decide +kernel); ⟨by decide +kernel, i, a, b, a.gives b⟩
theorem run_P : shape sP = want ∧ ∃ ins, Pre [] sP (bsP o P no 2) (bcP o P) (·.evP) ins ∧ Base o (bsP o P no 2) (sP.D []) (bcP o P) sP.bods (rtOf o P sP.lx) ∧
    Gives sP (bsP o P no 2) (bcP o P) (·.evP) :=
  let ⟨i, a, b⟩ := preP (s := sP) (t := eval% BT.of kD (sP.D [])) (by decide +kernel); ⟨by decide +kernel, i, a, b, a.gives b⟩
/-- the records, computed: values credited, spends, history marks, parents -/
theorem run_rec : [1, 2].map (fun sd => let r := sF.log' [] sd; ((Ver.crs r).map (·.nt.v.toNat), ((r.map evS).filter (·.1 == 1)).map (·.2.2.2),
      ((r.map evS).filter (·.1 == 5)).map (·.2.2.1), (Ver.parents r).map (·.nt.v.toNat))) =
    [([40, 59, 48, 40, 53, 5, 47], [59, 48, 40, 40, 53], [1, 0, 0, 0, 0], [10, 7, 6, 20, 5]), ([10, 7, 6, 20, 4, 5], [10], [0], [5])] := by decide +kernel
/-- a strand: the conclusion of the first main theorem fails -/
def Strand (off : List Nat) (s : Sc) : Prop := ∃ y i ls, Mined off s (BD off) (bcF o) (·.ev) y i ls ∧ ∃ a ∈ ls, ∃ d ∈ adrs,
  (XD off).shw o P (au d.1) (vr d.1) d.2 = some (lfp o (XD off) a) ∧ .cr (lcr o (XD off) a d.2 y.2.2) ∉ s.log' off d.1
theorem Pre.strand (h : Pre off s (BD off) (bcF o) (·.ev) ins) (g : s.strand off = true) : Strand off s := by
  simp only [Sc.strand, any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at g
  obtain ⟨y, m, a, ma, d, md, e⟩ := g; obtain ⟨i, ls, u⟩ := h.mined m
  rw [Pr.lines, u.pr.chk] at ma; exact ⟨y, i, ls, u, a, ma, d, md, e⟩
/-- some bad outcome under the off list: strand, lost, unseen, fake or unread. In wins: with test k deleted (scene a): clean calls, an accepted chain, every signature of 1 and 2 a press, and bad. With it (scene b, same script): the chain is as valid, and exactly one press is refused (dev) or nothing bad happens. -/
def anyBad (off : List Nat) (s : Sc) : Bool := s.strand off || s.lost off || s.unseen off || s.fake off || s.unread off
def wins (k : Nat) (bad : List Nat → Sc → Bool) (dev : Bool) (x : Sc × BT Nat × Sc) : Bool := x.1.good [k] x.2.1 && x.1.h1 [k] && bad [k] x.1 &&
  x.2.2.node && x.2.2.floor && x.2.2.signed && (x.2.2.prs.filter (!·.ok [])).length == dev.toNat && (dev || !anyBad [] x.2.2)
def scn (k : Nat) : Sc × BT Nat × Sc := let a := (script k [k]).getD {}; (a, BT.of kD (a.D [k]), (script k []).getD {})
/-- all premises of the first main theorem but 'no test is off' hold, Decaps never errs, and a line is stranded -/
def Falls (k : Nat) : Prop := ∃ s ins rt, Pre [k] s (BD [k]) (bcF o) (·.ev) ins ∧ Base o (bsF o P no 2) (s.D [k]) (bcF o) s.bods rt ∧ Strand [k] s
theorem falls {k d x} (h : wins k Sc.strand d x = true) : Falls k := by
  simp only [wins, Bool.and_eq_true] at h
  obtain ⟨i, a, b⟩ := preF h.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2; exact ⟨_, i, _, a, b, a.strand h.1.1.1.1.1.2⟩
end LedgerRules.Safe.Ex
#print axioms LedgerRules.Safe.Ex.run_F
#print axioms LedgerRules.Safe.Ex.run_P
#print axioms LedgerRules.Safe.Ex.run_rec
